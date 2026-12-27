import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s42044 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440925) (lf 1044943975268007958) (lf 90117)) (node (lf 120409073868947) (lf 128652189450304) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276699) (lf 8486322023603420708908) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967038103) (lf 6493884492663606050824) (lf 14967038103) (lf 14967038103))) (node (node (lf 79791760605864921497911300) (lf 3457353) (lf 1044928583044513828) (lf 79791760605864921497911300)) (node (lf 88521290481808) (lf 126452897874022) (lf 88521290481808) (lf 88521290481808)) (node (lf 112713432342661) (lf 837769590544482358) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504023779) (lf 7231889363602151653384) (lf 15504023779) (lf 15504023779))) (node (node (lf 5435957261) (lf 100064618266635) (lf 1044943977012838448) (lf 5435957261)) (node (lf 90068884532267570048622602) (lf 7527046286976412385308) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 128107132035209) (lf 109958679560256) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407411765419) (lf 7010456379322219577356) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 30238650343447) (lf 126453166161960) (lf 30238650343447) (lf 30238650343447)) (node (lf 97318457409680) (lf 94566053412904) (lf 97318457409680) (lf 97318457409680)) (node (lf 1712209) (lf 981896876469731404) (lf 1712209) (lf 1712209)) (node (lf 25233924214) (lf 7674593213570546450452) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 1204359) (lf 3309863) (lf 855785094605422618) (lf 1204359)) (node (lf 86322065875085) (lf 1035937872303685643) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732412989545260630046) (lf 94564442964012) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14363033752) (lf 7305577260705321746440) (lf 14363033752) (lf 14363033752))) (node (node (lf 1663115) (lf 3490135) (lf 7305703377987562766374) (lf 1663115)) (node (lf 15235113123) (lf 1053925882802274328) (lf 15235113123) (lf 15235113123)) (node (lf 56629748359235) (lf 8412679167994082541622) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108474179749) (lf 999900281473581064) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14027202705) (lf 900803497418096664) (lf 909835988728627270) (lf 14027202705)) (node (lf 26941055131661) (lf 7896044218846057807900) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410416439491) (lf 119853210615872) (lf 120410416439491) (lf 120410416439491)) (node (lf 630829) (lf 7305676342096147333132) (lf 630829) (lf 630829))) (node (node (lf 100615985488019) (lf 94567060471852) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824099) (lf 116553870213160) (lf 12550824099) (lf 12550824099)) (node (lf 114912791199944) (lf 1053958868151566420) (lf 114912791199944) (lf 114912791199944)) (node (lf 3227907) (lf 7674737328758622568468) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3309873) (lf 7231871362397781671968) (lf 4630618117)) (node (lf 6375858207) (lf 116557293027412) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 8486421102795223040044) (lf 5033730115) (lf 5033730115)) (node (lf 122060489244826) (lf 6125012661583527231496) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 7527046280383705464964) (lf 3457381) (lf 7674737338654227218470) (lf 7527046280383705464964)) (node (lf 30239321546787) (lf 900803495874592792) (lf 30239321546787) (lf 30239321546787)) (node (lf 127008023109831) (lf 1035927977907241014) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777095) (lf 7674755336560062316552) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161207443) (lf 85770967187484) (lf 8191246189211708604484) (lf 14161207443)) (node (lf 1433647) (lf 8634031075386093895708) (lf 1433647) (lf 1433647)) (node (lf 5436448781) (lf 128650914381888) (lf 5436448781) (lf 5436448781)) (node (lf 1076488969238724782) (lf 1044942875085275148) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 84122774184073) (lf 100064618610742) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512784544503578662) (lf 1053954470104891432) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916739) (lf 1035945570093285462) (lf 14295916739) (lf 14295916739)) (node (lf 3178765) (lf 7305631311597431685142) (lf 3178765) (lf 3178765)))) (node (node (node (lf 188423) (lf 3440961) (lf 127555698163744) (lf 188423)) (node (lf 53328528777241) (lf 126450683084811) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613893) (lf 981879284283686956) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 8781370829800298774536) (lf 14967070935) (lf 14967070935))) (node (node (lf 1433745) (lf 3539315) (lf 1071984266072408106) (lf 1433745)) (node (lf 819750800901554310) (lf 1035911485232824344) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128106595147973) (lf 8412679170193105797178) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 7231790286609372577804) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108257235091) (lf 85770967646236) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 1035913683719208988) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 8486529204579442917448) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 7010456383720266088468) (lf 1728691) (lf 1728691))) (node (node (lf 12416393353) (lf 102262098051079) (lf 12416393353) (lf 12416393353)) (node (lf 7010591510958326464662) (lf 126450683084840) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295802005) (lf 125352379449440) (lf 14295802005) (lf 14295802005)) (node (lf 3293461) (lf 8781442895090918227990) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 155659) (lf 3211553) (lf 8781587010278994346006) (lf 155659)) (node (lf 8043618171440365453450) (lf 918844284206678088) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 104466155389082) (lf 837764092986343468) (lf 104466155389082) (lf 104466155389082)) (node (lf 122609976631495) (lf 7453115184498247565320) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 7379382255801213173892) (lf 3244363) (lf 1044931881579446308) (lf 7379382255801213173892)) (node (lf 2885984291) (lf 128651921129578) (lf 2885984291) (lf 2885984291)) (node (lf 125908377247941) (lf 1053942375476887606) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772475619) (lf 828759097586614280) (lf 15772475619) (lf 15772475619))) (node (node (lf 3288604689) (lf 116557292929035) (lf 1044949474571059248) (lf 3288604689)) (node (lf 102815948431523) (lf 774704904257503260) (lf 102815948431523) (lf 102815948431523)) (node (lf 50033081294923) (lf 963886874261880896) (lf 50033081294923) (lf 50033081294923)) (node (lf 130857655943338) (lf 6125039685380314759180) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 47832446984211) (lf 819749699241558060) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879678096) (lf 1053942375476805672) (lf 11879678096) (lf 11879678096)) (node (lf 53331750395977) (lf 8634103159368411021388) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023615) (lf 7674638249566820237332) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335435) (lf 3457321) (lf 7305793443383040573466) (lf 1335435)) (node (lf 86321998758028) (lf 109960223391816) (lf 86321998758028) (lf 86321998758028)) (node (lf 12819325087) (lf 94565516705836) (lf 12819325087) (lf 12819325087)) (node (lf 1794139) (lf 1044916486537379848) (lf 1794139) (lf 1794139))) (node (node (lf 81000833945388945089052676) (lf 3490139) (lf 8781442903887011250214) (lf 81000833945388945089052676)) (node (lf 10773096719422698307588) (lf 8633850929201975492632) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 56630687883331) (lf 8412697182392592056374) (lf 56630687883331) (lf 56630687883331)) (node (lf 127558718357668) (lf 7305766411889671651336) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 1812111379) (lf 981868290710913048) (lf 936859785516154954) (lf 1812111379)) (node (lf 26941055082509) (lf 8633913981795782049820) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043708269824413548682) (lf 125351037239360) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856897103) (lf 7305703363693911605260) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7895918115861830975622) (lf 1053936877918584839) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12013838485) (lf 125351036977192) (lf 12013838485) (lf 12013838485)) (node (lf 114912791167120) (lf 1026937271326900308) (lf 114912791167120) (lf 114912791167120)) (node (lf 3350935) (lf 7674755343157132083220) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3522871) (lf 7305676353091263610912) (lf 10000343173)) (node (lf 14966595743) (lf 116557293158484) (lf 14966595743) (lf 14966595743)) (node (lf 6644392003) (lf 7896161321232462676012) (lf 6644392003) (lf 6644392003)) (node (lf 1826911) (lf 1044919785072312328) (lf 1826911) (lf 1826911))) (node (node (lf 385041) (lf 3244399) (lf 8191291208715307974694) (lf 385041)) (node (lf 56628540153895) (lf 918817894920978456) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489772093574) (lf 1026922976333267002) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108608413863) (lf 8781587002582412951560) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1220629) (lf 918820094950866972) (lf 1071984267817238596) (lf 1220629)) (node (lf 7449485359) (lf 963856090218020892) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 8633995070778330677320) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 8191291194421656813580) (lf 974947) (lf 974947))) (node (node (lf 101715631349911) (lf 100063074762763) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717107957927) (lf 116555749425192) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134419) (lf 1035947767908532314) (lf 14430134419) (lf 14430134419)) (node (lf 3293453) (lf 8781370837496880168982) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1237127) (lf 3547567) (lf 7674728328156437577760) (lf 1237127)) (node (lf 53330676293649) (lf 7516979211) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042054213) (lf 1053936877919010860) (lf 55531042054213) (lf 55531042054213)) (node (lf 1004422578034032798) (lf 1044925282630533128) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1695883) (lf 3424633) (lf 936849889374634032) (lf 1695883)) (node (lf 8486322024707295297670) (lf 837755296490520604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614601) (lf 981886980865081402) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638249700) (lf 8191020978444014092300) (lf 15638249700) (lf 15638249700))) (node (node (lf 10537345173) (lf 100064618266664) (lf 10537345173) (lf 10537345173)) (node (lf 16040583343) (lf 819749693805658152) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 1035937872975020104) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 6493974571253223391252) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738724379) (lf 112159246352448) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651826838) (lf 125351842578472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 47834326425623) (lf 1035953266137808996) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277079) (lf 936849887629803542) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548883) (lf 3195173) (lf 7010483408616565243930) (lf 548883)) (node (lf 18143888236557) (lf 981894678989979720) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244535) (lf 8412553061706957799468) (lf 35738356244535) (lf 35738356244535)) (node (lf 135804653068439) (lf 5534689829625983565832) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 1138699) (lf 3244369) (lf 7305766427282834440228) (lf 1138699)) (node (lf 11208532131) (lf 8412417942723020161048) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167502018) (lf 900819988549009462) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772442787) (lf 8191147077034557440008) (lf 15772442787) (lf 15772442787))) (node (node (lf 10805715085) (lf 9060614155) (lf 891817192172601406) (lf 10805715085)) (node (lf 129205167022243) (lf 774704905868115996) (lf 129205167022243) (lf 129205167022243)) (node (lf 99740291179273090748661770) (lf 1053958868151468096) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 876645) (lf 7305631306099873546252) (lf 876645) (lf 876645))) (node (node (lf 84023517546408279848181766) (lf 900814492534374444) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959840787) (lf 918836583665713192) (lf 3959840787) (lf 3959840787)) (node (lf 53331750363153) (lf 1053954470507790412) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577847519) (lf 127555698065428) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 1597603) (lf 3260715) (lf 6125057710773940551712) (lf 1597603)) (node (lf 2214846487) (lf 963882479503720524) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 8486403088396713525292) (lf 35738356162593) (lf 35738356162593)) (node (lf 1558297154224209946) (lf 828744803935240200) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 112710479126669) (lf 3318163) (lf 999900283486847014) (lf 112710479126669)) (node (lf 125905692565667) (lf 8633895965198249279512) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848774) (lf 1053942375477149750) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 65427854647335) (lf 7674728314962298044424) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 5570224147) (lf 1053925882802143239) (lf 1071971072872398928) (lf 5570224147)) (node (lf 97318390292621) (lf 1053928081825726492) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 8053850176) (lf 1679437) (lf 1679437)) (node (lf 13503521126143398363182) (lf 891813890684928012) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1253401) (lf 94567329038380) (lf 1253401) (lf 1253401)) (node (lf 11946721428) (lf 963880277192015912) (lf 11946721428) (lf 11946721428)) (node (lf 6107603027) (lf 116556286525524) (lf 6107603027) (lf 6107603027)) (node (lf 3547567) (lf 7010456384819777716246) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3506491) (lf 7674638256163890004000) (lf 11074117765)) (node (lf 12819095703) (lf 117656804786262) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 954857686519414828) (lf 14161584323) (lf 14161584323)) (node (lf 53332690001999) (lf 828750301493461000) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 385031) (lf 3342703) (lf 8781442906086034505770) (lf 385031)) (node (lf 88858040197222780681601030) (lf 8634058094784834912280) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 40136939708425) (lf 900822187572265018) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941383) (lf 5682263784414951669772) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10182728842672787832836) (lf 981870490002604060) (lf 1071984267951456326) (lf 10182728842672787832836)) (node (lf 4228243495) (lf 1035913683048071196) (lf 4228243495) (lf 4228243495)) (node (lf 114362968260748) (lf 954873079682203720) (lf 114362968260748) (lf 114362968260748)) (node (lf 811059) (lf 6493929535256949604372) (lf 811059) (lf 811059))) (node (node (lf 12416393367) (lf 900822189115768890) (lf 12416393367) (lf 12416393367)) (node (lf 101717107859607) (lf 117655261069352) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 1026940569861783642) (lf 1744981) (lf 1744981)) (node (lf 3244303) (lf 828753600967917590) (lf 3244303) (lf 3244303)))) (node (node (node (lf 22541666164741) (lf 3227973) (lf 1044943975939096608) (lf 22541666164741)) (node (lf 87046201075363972919787536) (lf 1053967666459263076) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 112713432342723) (lf 1026915280557473836) (lf 112713432342723) (lf 112713432342723)) (node (lf 193520556703776) (lf 7010510420318724866056) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1433759) (lf 3539321) (lf 1044939578966261808) (lf 1433759)) (node (lf 26940786647049) (lf 85768349745180) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027399365) (lf 102262635233338) (lf 14027399365) (lf 14027399365)) (node (lf 15638233288) (lf 7231799293808627335180) (lf 15638233288) (lf 15638233288))) (node (node (lf 14295441557) (lf 9060220968) (lf 14295441557) (lf 14295441557)) (node (lf 35737416605737) (lf 918828887084204072) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966989007) (lf 8412670172889455689804) (lf 14966989007) (lf 14966989007)) (node (lf 7986667575) (lf 7305631310497920057364) (lf 7986667575) (lf 7986667575))) (node (node (lf 85232590957989897410068490) (lf 119855827861568) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 128650914381864) (lf 1531963) (lf 1531963)) (node (lf 65426780905495) (lf 125352379547748) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162395) (lf 1044939577221431318) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 1044923084815204378) (lf 1138821)) (node (lf 1279039888305635340) (lf 1026930675263766600) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356211743) (lf 918828887084367916) (lf 35738356211743) (lf 35738356211743)) (node (lf 14430150809) (lf 6493920521460625080328) (lf 14430150809) (lf 14430150809))) (node (node (lf 614411) (lf 3490133) (lf 7674737337554715590692) (lf 614411)) (node (lf 11476983971) (lf 83567179005976) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 8412670160794827784246) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603336999258325028) (lf 882806691161735176) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 11879456905) (lf 774702707851493400) (lf 891820490707484740) (lf 11879456905)) (node (lf 8633913990596238000266) (lf 8633895967397272535068) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129206509478091) (lf 1026938369496236096) (lf 129206509478091) (lf 129206509478091)) (node (lf 925773) (lf 1044925282898968588) (lf 925773) (lf 925773))) (node (node (lf 118207768879251) (lf 918828891312324652) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466515) (lf 1026922976333217832) (lf 1466515) (lf 1466515)) (node (lf 101553901350691461298487312) (lf 963886876543598676) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 135255903944894) (lf 7453367392674450538516) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1409359877) (lf 3457325) (lf 7674584212968361459744) (lf 1409359877)) (node (lf 4228112411) (lf 1053954472319729740) (lf 4228112411) (lf 4228112411)) (node (lf 1441187619047604256) (lf 7896125292435443646508) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122610245066907) (lf 8191029983444245594120) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 112711552835717) (lf 3440993) (lf 7305793449980110340134) (lf 112711552835717)) (node (lf 125905692565637) (lf 1053925882802470936) (lf 125905692565637) (lf 125905692565637)) (node (lf 118211393167559) (lf 8634103147273783115830) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407277777123) (lf 7674737322161552801800) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 12013707411) (lf 85770966990876) (lf 1044943977952362558) (lf 12013707411)) (node (lf 96768634470564) (lf 900805694897848348) (lf 96768634470564) (lf 96768634470564)) (node (lf 5167996997) (lf 125352379449408) (lf 5167996997) (lf 5167996997)) (node (lf 16040943823) (lf 7674701295563557027852) (lf 16040943823) (lf 16040943823))) (node (node (lf 18143619751945) (lf 918834388602028086) (lf 18143619751945) (lf 18143619751945)) (node (lf 30239992635415) (lf 109958679560232) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151171) (lf 117655798022230) (lf 5839151171) (lf 5839151171)) (node (lf 3227913) (lf 6493974572352735019030) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221798021) (lf 3309887) (lf 882806692772347936) (lf 13221798021)) (node (lf 1318945) (lf 119855828107354) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 963864886311043116) (lf 15235342531) (lf 15235342531)) (node (lf 12913153249393756454942) (lf 7453205256490795139080) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 81605370723245044590002182) (lf 3391859) (lf 1044942877098541098) (lf 81605370723245044590002182)) (node (lf 88859811120685952352403462) (lf 83570400690200) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1477220814650114056) (lf 918836586081779770) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 9076870068535266394310) (lf 6272559594774731063308) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10182981046450943836164) (lf 1053928083772227612) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11879702695) (lf 8486529180390187106332) (lf 11879702695) (lf 11879702695)) (node (lf 5436465227) (lf 8412697192288196706376) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 8191029990041315360788) (lf 2023635) (lf 2023635))) (node (node (lf 12416393365) (lf 102263641866298) (lf 12416393365) (lf 12416393365)) (node (lf 100617327796375) (lf 1053962166686400552) (lf 100617327796375) (lf 100617327796375)) (node (lf 186922681532436) (lf 119854821408858) (lf 186922681532436) (lf 186922681532436)) (node (lf 3178773) (lf 7231916392896497319958) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40134926016521) (lf 3227975) (lf 828753601907441700) (lf 40134926016521)) (node (lf 725166411895472272) (lf 125353386246244) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 125907840311491) (lf 1035922480349102124) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181492323) (lf 7674593206973476683784) (lf 7181492323) (lf 7181492323))) (node (node (lf 1187857) (lf 3383707) (lf 8781532981377116962864) (lf 1187857)) (node (lf 1400875) (lf 85769960357916) (lf 1400875) (lf 1400875)) (node (lf 13490495625) (lf 1035930176393625658) (lf 13490495625) (lf 13490495625)) (node (lf 61030076604459) (lf 1044917586317459468) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14295408773) (lf 117656804573224) (lf 14295408773) (lf 14295408773)) (node (lf 62126769446953) (lf 94564442800168) (lf 62126769446953) (lf 62126769446953)) (node (lf 16040714443) (lf 963882477960216652) (lf 16040714443) (lf 16040714443)) (node (lf 16577781975) (lf 7305649324896429572116) (lf 16577781975) (lf 16577781975))) (node (node (lf 102814874558611) (lf 125351036977163) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814629402) (lf 7527091331768779194412) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14430134471) (lf 5460866824533992112136) (lf 14430134471) (lf 14430134471)) (node (lf 3293467) (lf 1044942875756363798) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 7674755344256643710998) (lf 155653)) (node (lf 6862900449933387776138) (lf 9060614208) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911211163) (lf 8633895976193365557292) (lf 105015911211163) (lf 105015911211163)) (node (lf 16577650887) (lf 828739306377019400) (lf 16577650887) (lf 16577650887))) (node (node (lf 79791760605869320014209030) (lf 3490121) (lf 828759099465662500) (lf 79791760605869320014209030)) (node (lf 88521156264080) (lf 126451891093515) (lf 88521156264080) (lf 88521156264080)) (node (lf 125908377215173) (lf 837769593765707830) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772459235) (lf 7305676339897124077576) (lf 15772459235) (lf 15772459235))) (node (node (lf 2214731785) (lf 9060220939) (lf 8781541988576371720240) (lf 2214731785)) (node (lf 90068884532267569981440010) (lf 7822194192156302082076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15638012041) (lf 1026932871938015296) (lf 15638012041) (lf 15638012041)) (node (lf 129207851638955) (lf 7231817308207136849932) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 47830836387863) (lf 128652189450280) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879694508) (lf 918834384642424872) (lf 11879694508) (lf 11879694508)) (node (lf 53331750412361) (lf 1053954470105055308) (lf 53331750412361) (lf 53331750412361)) (node (lf 3080313) (lf 1044926382947483668) (lf 3080313) (lf 3080313)))) (node (node (node (lf 1335431) (lf 3326247) (lf 891813891624452122) (lf 1335431)) (node (lf 720662262378037388) (lf 1053952273028038728) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911309471) (lf 1026915279751872556) (lf 105015911309471) (lf 105015911309471)) (node (lf 117661972889752) (lf 7453151213295266594824) (lf 117661972889752) (lf 117661972889752))) (node (node (lf 1155085) (lf 3359067) (lf 7674638259462424887334) (lf 1155085)) (node (lf 8338730055520019054755) (lf 7527046284777389129752) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834058006599) (lf 8486466144289054965814) (lf 47834058006599) (lf 47834058006599)) (node (lf 127558718603460) (lf 127555697967112) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 7674638256168252833928) (lf 918817895927611416) (lf 936857586492899398) (lf 7674638256168252833928)) (node (lf 3288703019) (lf 8043618171436002656284) (lf 3288703019) (lf 3288703019)) (node (lf 129206509461699) (lf 1026940568519524416) (lf 129206509461699) (lf 129206509461699)) (node (lf 1957999) (lf 7453250294686092181516) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145171) (lf 1026915282369413164) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824083) (lf 117653516058664) (lf 12550824083) (lf 12550824083)) (node (lf 941365585509941392) (lf 116555749523540) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3260675) (lf 8191246162823429537812) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 7305658338692754096160) (lf 2483200005)) (node (lf 10805829787) (lf 1026937272333533268) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 8633995055385167888428) (lf 5033746499) (lf 5033746499)) (node (lf 122060489179290) (lf 7231817306008113594376) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 7527046286980775231620) (lf 3408231) (lf 8191246172719034187814) (lf 7527046286980775231620)) (node (lf 56627600613411) (lf 8412634115505134338072) (lf 56627600613411) (lf 56627600613411)) (node (lf 7896134315035445444742) (lf 1053942375879884854) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777063) (lf 1044946173351772168) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 12013756563) (lf 85771235622940) (lf 1044943978355015748) (lf 12013756563)) (node (lf 3288719403) (lf 954848890426392604) (lf 3288719403) (lf 3288719403)) (node (lf 5167947789) (lf 8053981248) (lf 5167947789) (lf 5167947789)) (node (lf 62129856716849) (lf 7674737324360576057356) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 101715094462613) (lf 1035927976698888203) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437512784544503578646) (lf 112157702848552) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916691) (lf 1053959968065929302) (lf 14295916691) (lf 14295916691)) (node (lf 3195149) (lf 7674566193072293806102) (lf 3195149) (lf 3195149)))) (node (node (node (lf 319495) (lf 3473729) (lf 7305766425083811184672) (lf 319495)) (node (lf 53328528777233) (lf 128651921014880) (lf 53328528777233) (lf 53328528777233)) (node (lf 42336097181763) (lf 981879284820557868) (lf 42336097181763) (lf 42336097181763)) (node (lf 122610245099679) (lf 828752500516749320) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1695889) (lf 3252619) (lf 855785096081817648) (lf 1695889)) (node (lf 1035923583015338118) (lf 1053925883205468184) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 8634040099078023069754) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870067985174806694) (lf 7305577262904345001996) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10537312403) (lf 85771236081692) (lf 10537312403) (lf 10537312403)) (node (lf 16040452267) (lf 1035913684256079900) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 8634103157169387765832) (lf 6375989323) (lf 6375989323)) (node (lf 135255098540210) (lf 7231817312605183361044) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 6789122479188201341064) (lf 102263641997370) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653869361651925158) (lf 7516979240) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117112082825364) (lf 126451891093600) (lf 117112082825364) (lf 117112082825364)) (node (lf 3162391) (lf 855785094336987158) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 286731) (lf 3244321) (lf 1071984264730230806) (lf 286731)) (node (lf 8043618172539877081226) (lf 918844284475113544) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816283967642) (lf 7527109346167288709164) (lf 102816283967642) (lf 102816283967642)) (node (lf 118211661586583) (lf 7674476113383164837896) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 900799099506311300) (lf 3260747) (lf 891813892295540772) (lf 900799099506311300)) (node (lf 2886000675) (lf 9060679792) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289221) (lf 100063074844726) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 7231916385199915925512) (lf 15504007363) (lf 15504007363))) (node (node (lf 5436088337) (lf 117656804573195) (lf 1044957171152568368) (lf 5436088337)) (node (lf 129204227498147) (lf 8412490002516081475612) (lf 129204227498147) (lf 129204227498147)) (node (lf 58829979623499) (lf 981901273039798336) (lf 58829979623499) (lf 58829979623499)) (node (lf 129207784521898) (lf 828750301761896460) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 47832447049751) (lf 94567060209708) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466419) (lf 100063074762792) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 1026932872743518284) (lf 62127843418185) (lf 62127843418185)) (node (lf 1958111) (lf 1044931880505704468) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597579) (lf 3162411) (lf 7453376403172240179226) (lf 1597579)) (node (lf 87971467526284) (lf 109958679560203) (lf 87971467526284) (lf 87971467526284)) (node (lf 12819292335) (lf 94566053576748) (lf 12819292335) (lf 12819292335)) (node (lf 52232909840411) (lf 8781316786604770230280) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 81000834017446539126980612) (lf 3539291) (lf 882806693175001126) (lf 81000834017446539126980612)) (node (lf 88255274378863047984037892) (lf 774702706307989528) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 981884781841825846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 7674701293364533772296) (lf 1892455) (lf 1892455))) (node (node (lf 3422724115) (lf 83571944194072) (lf 127556906319946) (lf 3422724115)) (node (lf 3288702989) (lf 837755300114546716) (lf 3288702989) (lf 3288702989)) (node (lf 8634004080183119200394) (lf 126450683084864) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856897071) (lf 7674638245168773726220) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7896026202252887867526) (lf 1053936879865249836) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416491669) (lf 7516717096) (lf 12416491669) (lf 12416491669)) (node (lf 114912656949392) (lf 1035944470044786772) (lf 114912656949392) (lf 114912656949392)) (node (lf 3449251) (lf 1044949472692011028) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 1044928582776078368) (lf 11074084997)) (node (lf 10671579287) (lf 116557293224020) (lf 10671579287) (lf 10671579287)) (node (lf 97322144410151951708749891) (lf 954857685445673004) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 53332690034775) (lf 6051252706886319079432) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 647185) (lf 3260783) (lf 1044949473899970598) (lf 647185)) (node (lf 30239724199971) (lf 8634031073187070640152) (lf 30239724199971) (lf 30239724199971)) (node (lf 8486466157489704943750) (lf 102262098100282) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143526599) (lf 1044957168468213768) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 46731190509587) (lf 954848891969896476) (lf 1044946177512521798) (lf 46731190509587)) (node (lf 3154468903) (lf 8412697168098940895260) (lf 3154468903) (lf 3154468903)) (node (lf 114912724033677) (lf 918844282663174216) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 1044949472155140108) (lf 974931) (lf 974931))) (node (node (lf 10805780631) (lf 100064618807350) (lf 10805780631) (lf 10805780631)) (node (lf 101717107957911) (lf 116556286296104) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569923) (lf 119854821277786) (lf 14698569923) (lf 14698569923)) (node (lf 3326221) (lf 7305649325995941199894) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1368199) (lf 3457347) (lf 1044942876427452448) (lf 1368199)) (node (lf 87045020344130017658339344) (lf 9060679776) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042086981) (lf 94565516967980) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332689952801) (lf 6272640657369000624136) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1302663) (lf 3449251) (lf 999900284157935664) (lf 1302663)) (node (lf 26940786663461) (lf 85766202261532) (lf 26940786663461) (lf 26940786663461)) (node (lf 15638012103) (lf 1026922976333529146) (lf 15638012103) (lf 15638012103)) (node (lf 128108541542600) (lf 1044916486805815308) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117108525703317) (lf 100059182333963) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 837764092583575592) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449862223) (lf 1053952271484534856) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 828750302298767380) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738740763) (lf 116557292929088) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653868811560468630) (lf 125352379449384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65427317907527) (lf 1035953266674679908) (lf 65427317907527) (lf 65427317907527)) (node (lf 3293463) (lf 999900282413105174) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548899) (lf 3227941) (lf 7231844337501482516506) (lf 548899)) (node (lf 15944730714125) (lf 981894679258415176) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244527) (lf 8633913990591875072044) (lf 35738356244527) (lf 35738356244527)) (node (lf 135804116066455) (lf 5682263782215928414216) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 106507) (lf 3342673) (lf 7305793448880598712356) (lf 106507)) (node (lf 11476967587) (lf 8486204919017992585240) (lf 11476967587) (lf 11476967587)) (node (lf 7822338331541218279556) (lf 8412634131997808754742) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8634112179769926238370) (lf 1044931879700398088) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 11879456909) (lf 9060679691) (lf 936853188446388286) (lf 11879456909)) (node (lf 6862972516324592599178) (lf 6863008536317934354460) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99740291233317385855918090) (lf 116555749425216) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 876621) (lf 7674566187574735667212) (lf 876621) (lf 876621))) (node (node (lf 84023517546408279781031942) (lf 900814492802809900) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499315) (lf 963872580610506792) (lf 1499315) (lf 1499315)) (node (lf 62127843385361) (lf 1053954471044661324) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577847487) (lf 7305766418486741418004) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 7158066364012550996100) (lf 3309867) (lf 6493992592248802672672) (lf 7158066364012550996100)) (node (lf 4228128799) (lf 112159246516300) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 8633977040986658373676) (lf 175926223028272) (lf 175926223028272)) (node (lf 1558295504352788506) (lf 7231799291609604079624) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 112711552868493) (lf 3342687) (lf 127555698212902) (lf 112711552868493)) (node (lf 15369281699) (lf 8486340027006813945880) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768159698950) (lf 100063075106870) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219142) (lf 8191237149027105013768) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 5570256915) (lf 1053925885017407512) (lf 127558248497246) (lf 5570256915)) (node (lf 95119232770189) (lf 85769423683612) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 1035953265466703936) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503516619794991923246) (lf 936849886958714892) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 18143619768341) (lf 94567060668460) (lf 18143619768341) (lf 18143619768341)) (node (lf 12349374612) (lf 981894675969933352) (lf 12349374612) (lf 12349374612)) (node (lf 5704933443) (lf 981902374027870294) (lf 5704933443) (lf 5704933443)) (node (lf 3383707) (lf 7305604289999667413014) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 3162431) (lf 8191147090228696973344) (lf 13221601413)) (node (lf 14966579351) (lf 117656804851798) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 963864884700430380) (lf 15235326147) (lf 15235326147)) (node (lf 53332690001951) (lf 7010483398720960593928) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 385055) (lf 3457393) (lf 891813892698193962) (lf 385055)) (node (lf 88859811084653856798556166) (lf 1026904284635856920) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453641) (lf 918836585008037946) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941351) (lf 5903624713299868942348) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 83418980732527781374738436) (lf 85770967449628) (lf 1044957173300052048) (lf 83418980732527781374738436)) (node (lf 7449468967) (lf 1053928081825988636) (lf 7449468967) (lf 7449468967)) (node (lf 112713499443340) (lf 954873080219074632) (lf 112713499443340) (lf 112713499443340)) (node (lf 679987) (lf 828744804740546580) (lf 679987) (lf 679987))) (node (node (lf 10805780629) (lf 900822189384204346) (lf 10805780629) (lf 10805780629)) (node (lf 135802102669479) (lf 117655797940264) (lf 135802102669479) (lf 135802102669479)) (node (lf 186922681647172) (lf 1035947768579670106) (lf 186922681647172) (lf 186922681647172)) (node (lf 3260687) (lf 7305658333195195957270) (lf 3260687) (lf 3260687)))) (node (node (node (lf 40133852209157) (lf 3293509) (lf 7674755349754201849888) (lf 40133852209157)) (node (lf 87046201075363972785569808) (lf 125351842578439) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 117111478853827) (lf 1026915281094344748) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859683) (lf 7231871349203642138632) (lf 1859683) (lf 1859683))) (node (node (lf 1695903) (lf 3187075) (lf 7305793455477668479024) (lf 1695903)) (node (lf 1333091880732508196) (lf 1026906483658653724) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 128107132035269) (lf 8634103149472806371386) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 7305586270103599759372) (lf 1925227) (lf 1925227))) (node (node (lf 10537312389) (lf 109960223064104) (lf 10537312389) (lf 10537312389)) (node (lf 62125695672361) (lf 954857684640038952) (lf 62125695672361) (lf 62125695672361)) (node (lf 16040730831) (lf 8634031101774372962380) (lf 16040730831) (lf 16040730831)) (node (lf 2023655) (lf 7674566191972782178324) (lf 2023655) (lf 2023655))) (node (node (lf 87421711769747) (lf 119856096297024) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576115755) (lf 8053981224) (lf 34638576115755) (lf 34638576115755)) (node (lf 12618104422856248672326) (lf 1053968764158951526) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195163) (lf 7305793441184017317910) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 7305658335394219212826) (lf 1204357)) (node (lf 1279039888305586188) (lf 1026930672914726923) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 34638576148527) (lf 954857684640202796) (lf 34638576148527) (lf 34638576148527)) (node (lf 14430052505) (lf 828743704423596040) (lf 14430052505) (lf 14430052505))) (node (node (lf 1155211) (lf 3539285) (lf 8191246171619522560036) (lf 1155211)) (node (lf 12013854883) (lf 900803493189976088) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167501956) (lf 8634031089679745056822) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108474425541) (lf 891813890416492552) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 14026940553) (lf 819738704125280280) (lf 936856486981271620) (lf 14026940553)) (node (lf 8633913991695749628042) (lf 819740901605031964) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410282221763) (lf 1035945568885194816) (lf 120410282221763) (lf 120410282221763)) (node (lf 925741) (lf 7305658327697637818380) (lf 925741) (lf 925741))) (node (node (lf 100615985504407) (lf 954857688062918700) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550856883) (lf 1053944574500093992) (lf 12550856883) (lf 12550856883)) (node (lf 101553901350691461298454544) (lf 981901274516242516) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3162371) (lf 7674728321559367811092) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3178801) (lf 1044925284241145888) (lf 2483101701)) (node (lf 6375596059) (lf 112159246647372) (lf 6375596059) (lf 6375596059)) (node (lf 175926222913568) (lf 8043699245025388494892) (lf 175926222913568) (lf 175926222913568)) (node (lf 122610245001371) (lf 1044917586049024008) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 112711552966797) (lf 3490145) (lf 7674728331454972461094) (lf 112711552966797)) (node (lf 15369281669) (lf 83570400428056) (lf 15369281669) (lf 15369281669)) (node (lf 127007486189767) (lf 1026920778115612726) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608643271) (lf 8191246156226359771144) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14161191059) (lf 819740903148535836) (lf 1044949475510583358) (lf 14161191059)) (node (lf 96768634470540) (lf 7822338307344378200092) (lf 96768634470540) (lf 96768634470540)) (node (lf 42336231399437) (lf 126451354222656) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 1044939576550342668) (lf 16040943791) (lf 16040943791))) (node (node (lf 1261025489527685140) (lf 954863185621057590) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 34638307581975) (lf 109959216431144) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151123) (lf 1026938370301657174) (lf 5839151123) (lf 5839151123)) (node (lf 3260681) (lf 828750302432985110) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 891813892027105312) (lf 7231862348606289805445)) (node (lf 35736342749213) (lf 119856096542810) (lf 35736342749213) (lf 35736342749213)) (node (lf 14161633475) (lf 8412697176895033917484) (lf 14161633475) (lf 14161633475)) (node (lf 12913153249393488019486) (lf 7674566185375712411656) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1187979) (lf 3424627) (lf 7453376411968333201450) (lf 1187979)) (node (lf 127005338427555) (lf 8634103130781108699160) (lf 127005338427555) (lf 127005338427555)) (node (lf 1477224663142137864) (lf 8412670162993851039802) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 9076870068535266394278) (lf 6493920523659648335884) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10182981046451145187332) (lf 1053928084040663068) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12819243183) (lf 8634103132980131954716) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 981894677446475848) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 1044917586854330388) (lf 2023603) (lf 2023603))) (node (node (lf 101715631349897) (lf 102263910301754) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015642742935) (lf 119854284357672) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916741) (lf 1035953265466703968) (lf 14295916741) (lf 14295916741)) (node (lf 3195157) (lf 7305703369191469744150) (lf 3195157) (lf 3195157)))) (node (node (node (lf 40134926082057) (lf 3260743) (lf 7305658340891777351716) (lf 40134926082057)) (node (lf 725166411895472272) (lf 1053968763756265483) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 125908377182403) (lf 1053936878321745964) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913024067) (lf 8191102041038283653128) (lf 6913024067) (lf 6913024067))) (node (node (lf 1140957193) (lf 83571943604235) (lf 7453376415266868084784) (lf 1140957193)) (node (lf 58827831877675) (lf 6715389547731715719196) (lf 58827831877675) (lf 58827831877675)) (node (lf 128106595131529) (lf 1053944574903140410) (lf 128106595131529) (lf 128106595131529)) (node (lf 58830516477995) (lf 6125012663782550487052) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7822122132367603810436) (lf 9060483112) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91880723694654925561987088) (lf 1026915279751708712) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14966972615) (lf 963882478497087564) (lf 14966972615) (lf 14966972615)) (node (lf 16577781943) (lf 7674584206371291693076) (lf 16577781943) (lf 16577781943))) (node (node (lf 120407060603027) (lf 126452897726528) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814563866) (lf 8043600165833586163756) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14430134423) (lf 5682227753418909384712) (lf 14430134423) (lf 14430134423)) (node (lf 3326235) (lf 7453376400973216923670) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 286725) (lf 3522845) (lf 8191291199919214952470) (lf 286725)) (node (lf 8043492070650799079562) (lf 9060679744) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466155454634) (lf 819749697698054188) (lf 104466155454634) (lf 104466155454634)) (node (lf 14430036119) (lf 7231754255613330292744) (lf 14430036119) (lf 14430036119))) (node (node (lf 110511187435657) (lf 3162443) (lf 7305703376888051138596) (lf 110511187435657)) (node (lf 1335331) (lf 128651921064042) (lf 1335331) (lf 1335331)) (node (lf 117111478853765) (lf 963870381587300406) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789635) (lf 7674611221371986198536) (lf 15369789635) (lf 15369789635))) (node (node (lf 3288473609) (lf 109960223064075) (lf 7674755358550294872112) (lf 3288473609)) (node (lf 102816082665643) (lf 7895981168451274506268) (lf 102816082665643) (lf 102816082665643)) (node (lf 8560226109437932765320) (lf 1053954470104891456) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130857656139978) (lf 7305604284502109274124) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 47832447000599) (lf 9060614184) (lf 47832447000599) (lf 47832447000599)) (node (lf 97318457409680) (lf 100062001020968) (lf 97318457409680) (lf 97318457409680)) (node (lf 62127843434569) (lf 112157703012428) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023663) (lf 7305676346494193844244) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597575) (lf 3375401) (lf 936849887898239002) (lf 1597575)) (node (lf 87971467575444) (lf 1053952273296474184) (lf 87971467575444) (lf 87971467575444)) (node (lf 12819325111) (lf 1035922479140831276) (lf 12819325111) (lf 12819325111)) (node (lf 14362935448) (lf 7674512142180183867400) (lf 14362935448) (lf 14362935448))) (node (node (lf 42334217805837) (lf 3391835) (lf 8191147093527231856678) (lf 42334217805837)) (node (lf 1351717) (lf 774702705234247704) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 963870383332311094) (lf 56630151028807) (lf 56630151028807)) (node (lf 127558718603428) (lf 1071957875511640072) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 1204243) (lf 954846692946640920) (lf 999907981276201030) (lf 1204243)) (node (lf 24741897609229) (lf 8412553052910864777244) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314800843) (lf 119854284357696) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929895) (lf 1044928581433901068) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 118209782210711) (lf 1035922481355735084) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416606373) (lf 119852807749672) (lf 12416606373) (lf 12416606373)) (node (lf 941365585509941392) (lf 116556286394452) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3318163) (lf 1044943975133790228) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 7674593220167616217120) (lf 4630683653)) (node (lf 10805829783) (lf 1035944471588290644) (lf 10805829783) (lf 10805829783)) (node (lf 5570617411) (lf 918828889500385324) (lf 5570617411) (lf 5570617411)) (node (lf 120410617757850) (lf 7305604282303086018568) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 139275) (lf 3457383) (lf 1044943976341749798) (lf 139275)) (node (lf 30239724216359) (lf 8633995044390051610648) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 100063612108854) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805324288199) (lf 8191291192222633558024) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14161240211) (lf 900805696441352220) (lf 1044946177378304068) (lf 14161240211)) (node (lf 3288719399) (lf 954848890963263516) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082885) (lf 8043699260418551283784) (lf 114912724082885) (lf 114912724082885)) (node (lf 7583965233) (lf 8191246158425383026700) (lf 7583965233) (lf 7583965233))) (node (node (lf 10268893333) (lf 100063074762759) (lf 10268893333) (lf 10268893333)) (node (lf 11437512780695877238806) (lf 1026937269984591912) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698602707) (lf 117655798153302) (lf 14698602707) (lf 14698602707)) (node (lf 3244301) (lf 8191075027137100775446) (lf 3244301) (lf 3244301)))) (node (node (node (lf 581639) (lf 3506497) (lf 1044939577892519968) (lf 581639)) (node (lf 53330676293661) (lf 128652189450336) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412161093) (lf 1026915279752134700) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038159) (lf 7305649318299359805448) (lf 14967038159) (lf 14967038159))) (node (node (lf 1302667) (lf 3375481) (lf 882806693846089776) (lf 1302667)) (node (lf 1035927981061849222) (lf 83570937692184) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399367) (lf 963872582355566650) (lf 14027399367) (lf 14027399367)) (node (lf 128108608659657) (lf 7453151215494289850380) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 117108525670547) (lf 94567060045864) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 1053928082228723740) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 1026930673720262728) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 7305604288900155785236) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 102263642062906) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 8053850152) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 128650377511008) (lf 1761367) (lf 1761367)) (node (lf 3211543) (lf 882806692101259286) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548875) (lf 3277089) (lf 6125039693076896153626) (lf 548875)) (node (lf 1286173) (lf 954873081225707592) (lf 1286173) (lf 1286173)) (node (lf 855786745484361882) (lf 7822257251347178405932) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 135804653068487) (lf 8190984947447971807240) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 900803497552822404) (lf 3342667) (lf 936849888569327652) (lf 900803497552822404)) (node (lf 3422871587) (lf 702645107438092312) (lf 3422871587) (lf 3422871587)) (node (lf 125907840311429) (lf 100063611715638) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 7305703361494888349704) (lf 15504007331) (lf 15504007331))) (node (node (lf 5436219409) (lf 9060483083) (lf 1071984266475061296) (lf 5436219409)) (node (lf 129205167038635) (lf 8633850931400998748188) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829174300739) (lf 1026937269984591936) (lf 58829174300739) (lf 58829174300739)) (node (lf 1071985919098699946) (lf 7010483400919983849484) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 84022336846697872777953286) (lf 94562295316491) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 102258876825640) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192781) (lf 1026932873280389196) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958079) (lf 891813891221798932) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335443) (lf 3195179) (lf 7674737332057157451802) (lf 1335443)) (node (lf 1302559) (lf 109960491827272) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 7527172396562072010796) (lf 12819292319) (lf 12819292319)) (node (lf 1558297154224275530) (lf 5903633718300100444168) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 112709673787525) (lf 3162463) (lf 891813892429758502) (lf 112709673787525)) (node (lf 10773348921001831055364) (lf 774702706844860440) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98531217785703672605851654) (lf 981884782378696758) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 56631493189671) (lf 1044939576281907208) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1812127763) (lf 1026904286984699928) (lf 999913478834339920) (lf 1812127763)) (node (lf 11068262641749675245580) (lf 1026906483658850332) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8634058124478226456714) (lf 128649974775872) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 110620845065368920025317422) (lf 1044931879968833548) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7896026205551489900678) (lf 1053936880133685292) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12349489316) (lf 8053588008) (lf 12349489316) (lf 12349489316)) (node (lf 1728595) (lf 1035944470581657684) (lf 1728595) (lf 1728595)) (node (lf 3482023) (lf 5903651740395191353366) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 828759099197227040) (lf 13221568645)) (node (lf 12819095707) (lf 117656804655190) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 8412670155297269645356) (lf 13356277955) (lf 13356277955)) (node (lf 53332690034767) (lf 6125039683181291503624) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 253963) (lf 3285391) (lf 7305703380186586021930) (lf 253963)) (node (lf 56628540137507) (lf 8412679151501408124952) (lf 56628540137507) (lf 56628540137507)) (node (lf 1646665) (lf 7527172404258653405242) (lf 1646665) (lf 1646665)) (node (lf 131407143526567) (lf 1071984263790706696) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 46731190542357) (lf 954848892238331932) (lf 1044949476047454278) (lf 46731190542357)) (node (lf 4228243499) (lf 981870488727535644) (lf 4228243499) (lf 4228243499)) (node (lf 114362968260804) (lf 918844283200045128) (lf 114362968260804) (lf 114362968260804)) (node (lf 974899) (lf 8781587004781436207116) (lf 974899) (lf 974899))) (node (node (lf 101715094462601) (lf 100064887242806) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091751) (lf 117654187327528) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569875) (lf 8486529214475047567450) (lf 14698569875) (lf 14698569875)) (node (lf 3162383) (lf 7674584207470803320854) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1630343) (lf 3178821) (lf 7674737335355692335136) (lf 1630343)) (node (lf 87046200935750735069642768) (lf 1035953265466703883) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 97926681079912863791333380) (lf 94566053838892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556818512) (lf 6494001586253917896712) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1433735) (lf 3473785) (lf 127555698294832) (lf 1433735)) (node (lf 22542605918217) (lf 918820090991149084) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512009) (lf 1053944574500405306) (lf 13490512009) (lf 13490512009)) (node (lf 128108541542600) (lf 8781316788803793485836) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10268876933) (lf 102263641554984) (lf 10268876933) (lf 10268876933)) (node (lf 1450033) (lf 94562295316520) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 109959216758856) (lf 14027448523) (lf 14027448523)) (node (lf 7986798679) (lf 7010483405318030360596) (lf 7986798679) (lf 7986798679))) (node (node (lf 85231410240267290920763402) (lf 116557561364544) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416639129) (lf 126451891093544) (lf 12416639129) (lf 12416639129)) (node (lf 52232641372183) (lf 1053967664647323748) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326231) (lf 127555698081814) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 7305631313796454940698) (lf 77978150488493595035746308)) (node (lf 18143888187405) (lf 109960223260744) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244511) (lf 837764096207568940) (lf 35738356244511) (lf 35738356244511)) (node (lf 9076798001593970114710) (lf 5903624711100845686792) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 221195) (lf 3391829) (lf 7674728330355460833316) (lf 221195)) (node (lf 12013838499) (lf 8633778871607937433624) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 8633995060882726027318) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 8781442887394336833544) (lf 1876069) (lf 1876069))) (node (node (lf 14026940557) (lf 702645113813434392) (lf 999903583229689918) (lf 14026940557)) (node (lf 8633859947400709554314) (lf 7527091322972686172188) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291233317385788735498) (lf 981902372551442496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 876589) (lf 7305649320498383061004) (lf 876589) (lf 876589))) (node (node (lf 87421443301523) (lf 918828887084204039) (lf 87421443301523) (lf 87421443301523)) (node (lf 1532083) (lf 981886979388424232) (lf 1532083) (lf 1532083)) (node (lf 101553310987325458780586000) (lf 112158240014412) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577716415) (lf 1044939577087213588) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 1089541) (lf 3375405) (lf 7231862355198526914592) (lf 1089541)) (node (lf 6375612447) (lf 1026932874555457612) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 900814490990870572) (lf 175926223028256) (lf 175926223028256)) (node (lf 12765570287405265141786) (lf 7305586267904576503816) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 95118293049477) (lf 3375457) (lf 7305766428382346068006) (lf 95118293049477)) (node (lf 11611185285) (lf 8633913979596758794264) (lf 11611185285) (lf 11611185285)) (node (lf 118210990497987) (lf 100063611977782) (lf 118210990497987) (lf 118210990497987)) (node (lf 13208400242012121219110) (lf 1044942874816839688) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 10134659219) (lf 83571944325144) (lf 7453376422963449479230) (lf 10134659219)) (node (lf 97318390243469) (lf 85769960554524) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448843) (lf 1053967664244621376) (lf 5436448843) (lf 5436448843)) (node (lf 16040943847) (lf 127555697999884) (lf 16040943847) (lf 16040943847))) (node (node (lf 13745439023113) (lf 837769595577647158) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 109957605818408) (lf 1499191) (lf 1499191)) (node (lf 5704933395) (lf 981902374564741206) (lf 5704933395) (lf 5704933395)) (node (lf 3178761) (lf 1044919786011836438) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3244351) (lf 1044931881311010848) (lf 11074183301)) (node (lf 14966841503) (lf 1035947767908483083) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 8634040091381441675308) (lf 13624729795) (lf 13624729795)) (node (lf 52232909938767) (lf 7231844327605877866504) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 647199) (lf 3482023) (lf 936849888971980842) (lf 647199)) (node (lf 88859811120682653817520134) (lf 1035911484024815640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120437257) (lf 8412634134196832010298) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143297191) (lf 6051198665889813790732) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10182981046451145187346) (lf 1026906486007955484) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7449600047) (lf 85769423945756) (lf 7449600047) (lf 7449600047)) (node (lf 114362968211596) (lf 8412679177889687191624) (lf 114362968211596) (lf 114362968211596)) (node (lf 1666396739890462770) (lf 7305586274501646270484) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 101715094446217) (lf 954865384644313146) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669463) (lf 119853210615848) (lf 135802102669463) (lf 135802102669463)) (node (lf 186922681647124) (lf 1035947769116541018) (lf 186922681647124) (lf 186922681647124)) (node (lf 3293455) (lf 7674593214670058078230) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40134925950981) (lf 3162439) (lf 1044949473497317408) (lf 40134925950981)) (node (lf 88521357631641) (lf 125353386180708) (lf 88521357631641) (lf 88521357631641)) (node (lf 125907571876035) (lf 8634112148975479734316) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913040483) (lf 7305658325498614562824) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695919) (lf 3219847) (lf 7674728336952530599984) (lf 1695919)) (node (lf 1333088032240467976) (lf 1053928081825529884) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 114912455598217) (lf 1026922977138868282) (lf 114912455598217) (lf 114912455598217)) (node (lf 7181459499) (lf 7453160222693544607756) (lf 7181459499) (lf 7181459499))) (node (node (lf 117108525670533) (lf 109955994943499) (lf 117108525670533) (lf 117108525670533)) (node (lf 62126769446957) (lf 963864884028997672) (lf 62126769446957) (lf 62126769446957)) (node (lf 13893198023) (lf 954875278705459276) (lf 13893198023) (lf 13893198023)) (node (lf 2023639) (lf 8191075026037589147668) (lf 2023639) (lf 2023639))) (node (node (lf 102815008792731) (lf 9060483136) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 819749694476828716) (lf 34638576050203) (lf 34638576050203)) (node (lf 12618104422856248672278) (lf 126451891175526) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244315) (lf 7453367393773962166294) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 1044928582373425178) (lf 1335429)) (node (lf 88521223397525) (lf 1026930675532202056) (lf 88521223397525) (lf 88521223397525)) (node (lf 96111964126363120197550110) (lf 963864884029161516) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14295834777) (lf 7010429355525432049672) (lf 14295834777) (lf 14295834777))) (node (node (lf 1269899) (lf 3359063) (lf 1044943976207532068) (lf 1269899)) (node (lf 15235080355) (lf 83569326489624) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 954863184077553718) (lf 1630279) (lf 1630279)) (node (lf 128108474425509) (lf 909828288926007304) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 11879587985) (lf 837753102634795032) (lf 999906881764573252) (lf 11879587985)) (node (lf 1417261) (lf 837755296893321244) (lf 1417261) (lf 1417261)) (node (lf 129206375243971) (lf 117655261069376) (lf 129206375243971) (lf 129206375243971)) (node (lf 827469) (lf 7674593209172499939340) (lf 827469) (lf 827469))) (node (node (lf 118208171548823) (lf 963864884028997639) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388643) (lf 102262098051112) (lf 12282388643) (lf 12282388643)) (node (lf 114912858317001) (lf 981901275053113428) (lf 114912858317001) (lf 114912858317001)) (node (lf 3187075) (lf 1044942875622146068) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3211569) (lf 6494001599448057430048) (lf 4630585349)) (node (lf 4228112407) (lf 963886877550231636) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 918828888426643500) (lf 1597507) (lf 1597507)) (node (lf 120410684874907) (lf 8781325793804024987656) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 6346382602072256233604) (lf 3514795) (lf 1044942876830105638) (lf 6346382602072256233604)) (node (lf 1026915284114751620) (lf 83570937298968) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023060679) (lf 1026920778652483638) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608643239) (lf 1044943974328483848) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 10403111059) (lf 819740903416971292) (lf 1044957172092092478) (lf 10403111059)) (node (lf 95119165653132) (lf 8412634117704157593628) (lf 95119165653132) (lf 95119165653132)) (node (lf 5436448837) (lf 126451891093568) (lf 5436448837) (lf 5436448837)) (node (lf 16040911055) (lf 7305793435686459179020) (lf 16040911055) (lf 16040911055))) (node (node (lf 1261025489527685128) (lf 963870384875814966) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 65425170161703) (lf 112156629106728) (lf 65425170161703) (lf 65425170161703)) (node (lf 14430150867) (lf 1026938370838528086) (lf 14430150867) (lf 14430150867)) (node (lf 3293449) (lf 7010483406417541988374) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3375425) (lf 936849888300892192) (lf 1105927)) (node (lf 53330676293663) (lf 125353386082400) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235375299) (lf 8486484153190006341676) (lf 15235375299) (lf 15235375299)) (node (lf 12913148743045081579550) (lf 8191075019440519381000) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1187975) (lf 3473779) (lf 7674737340853250474026) (lf 1187975)) (node (lf 127005875298467) (lf 1026904285441196056) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455614661) (lf 8634031091878768312378) (lf 114912455614661) (lf 114912455614661)) (node (lf 8781695141208057757862) (lf 828743704692031500) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 86321931657363) (lf 85770967580700) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 1026906484464451612) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 1026930672914923592) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 6125012668180596998164) (lf 1859795) (lf 1859795))) (node (node (lf 10805780617) (lf 1035930175722176523) (lf 10805780617) (lf 10805780617)) (node (lf 135802505322663) (lf 119854821228584) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295916693) (lf 1053967664244621408) (lf 14295916693) (lf 14295916693)) (node (lf 3227925) (lf 7674638250666331865110) (lf 3227925) (lf 3227925)))) (node (node (node (lf 79790579942186610048679940) (lf 3293511) (lf 7674593222366639472676) (lf 79790579942186610048679940)) (node (lf 88521290514584) (lf 126452897808486) (lf 88521290514584) (lf 88521290514584)) (node (lf 117111747322053) (lf 1053936878858616876) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913024035) (lf 1044926382142177288) (lf 6913024035) (lf 6913024035))) (node (node (lf 2214731789) (lf 85770966892555) (lf 7674737344151785357360) (lf 2214731789)) (node (lf 90067113590792198824411146) (lf 6862963500321660567580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15638077641) (lf 102262635364410) (lf 15638077641) (lf 15638077641)) (node (lf 131407411962059) (lf 6272586616372495335436) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1237015) (lf 125353386082344) (lf 1237015) (lf 1237015)) (node (lf 91882494582086001678942224) (lf 1053936877918584872) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16040714439) (lf 8412697194487219961932) (lf 16040714439) (lf 16040714439)) (node (lf 16577650871) (lf 6494001592850987663380) (lf 16577650871) (lf 16577650871))) (node (node (lf 120409073885339) (lf 126450682822667) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414162721943142426) (lf 819749696624312364) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967038151) (lf 5903588682303826657288) (lf 14967038151) (lf 14967038151)) (node (lf 3375389) (lf 7674737329858134196246) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 548869) (lf 3178785) (lf 1044949472826228758) (lf 548869)) (node (lf 8043618172539944263818) (lf 9329115200) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104466155454618) (lf 819749698234925100) (lf 104466155454618) (lf 104466155454618)) (node (lf 16577650839) (lf 7305541231908302716936) (lf 16577650839) (lf 16577650839))) (node (node (lf 684626317392527492) (lf 3195211) (lf 7674638258362913259556) (lf 684626317392527492)) (node (lf 2617548835) (lf 128652189499498) (lf 2617548835) (lf 2617548835)) (node (lf 125907571875973) (lf 1026920777310011446) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789603) (lf 1044928581165465608) (lf 15369789603) (lf 15369789603))) (node (node (lf 5435957257) (lf 112159246352395) (lf 8191291214212866113584) (lf 5435957257)) (node (lf 129204361732267) (lf 8043555121041219354652) (lf 129204361732267) (lf 129204361732267)) (node (lf 1663051) (lf 112157702848576) (lf 1663051) (lf 1663051)) (node (lf 130857656139946) (lf 7453178237092054122508) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 47830836371475) (lf 9060679720) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879694480) (lf 1026920777309929512) (lf 11879694480) (lf 11879694480)) (node (lf 62128917192783) (lf 8486529206778466173004) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023647) (lf 7305703368091958116372) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1204363) (lf 3408169) (lf 127555698114586) (lf 1204363)) (node (lf 87971467575436) (lf 109958679560199) (lf 87971467575436) (lf 87971467575436)) (node (lf 12819325103) (lf 1053936877918748716) (lf 12819325103) (lf 12819325103)) (node (lf 14228717720) (lf 8191020976244990836744) (lf 14228717720) (lf 14228717720))) (node (node (lf 80999653353768227677749252) (lf 3440987) (lf 1044931881713664038) (lf 80999653353768227677749252)) (node (lf 55528357437477) (lf 8412490000317058220056) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687899719) (lf 963870383869182006) (lf 56630687899719) (lf 56630687899719)) (node (lf 125909249589412) (lf 7231979435594699227144) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1543675923) (lf 963853892201398296) (lf 127556637884486) (lf 1543675923)) (node (lf 3020251173) (lf 8486340029205837201436) (lf 3020251173) (lf 3020251173)) (node (lf 129207314768067) (lf 119854821228608) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929871) (lf 828759097855049740) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 6715326495144419672198) (lf 1035922479140667403) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416606357) (lf 6442975272) (lf 12416606357) (lf 12416606357)) (node (lf 114912791199888) (lf 1026937270790029396) (lf 114912791199888) (lf 114912791199888)) (node (lf 3326211) (lf 8781541973183208931348) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3473719) (lf 1044926383752790048) (lf 9463472261)) (node (lf 12819112095) (lf 1035944469373550603) (lf 12819112095) (lf 12819112095)) (node (lf 6644359235) (lf 918828890037256236) (lf 6644359235) (lf 6644359235)) (node (lf 999919527894007962) (lf 7674539163777948139528) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 253969) (lf 3162479) (lf 7674755353052736733222) (lf 253969)) (node (lf 56628003282983) (lf 918817894384107544) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466154191170060422) (lf 981886979388473402) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805324288167) (lf 1044949471886704648) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7748434236364146507923) (lf 900805696709787676) (lf 1044949475913236548) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 8412679153700431380508) (lf 4228259887) (lf 4228259887)) (node (lf 114912724082829) (lf 8412634141893413404744) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657386792661942320) (lf 7674755338759085572108) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 88520954929289) (lf 100064618741814) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015777091763) (lf 1053958868151468072) (lf 105015777091763) (lf 105015777091763)) (node (lf 14430134467) (lf 1026940568519573594) (lf 14430134467) (lf 14430134467)) (node (lf 3260685) (lf 1044923084546768918) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122439) (lf 3522881) (lf 7305793446681575456800) (lf 1122439)) (node (lf 53330676293657) (lf 9060614240) (lf 53330676293657) (lf 53330676293657)) (node (lf 55530505183301) (lf 1035922479141093420) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967038111) (lf 7674584199774221926408) (lf 14967038111) (lf 14967038111))) (node (node (lf 1433739) (lf 3408249) (lf 891813893100847152) (lf 1433739)) (node (lf 1035927981531652230) (lf 774704900767809564) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035271) (lf 8412697184591615311930) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108541542600) (lf 7674512144379207122956) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14295408787) (lf 94567328481320) (lf 14295408787) (lf 14295408787)) (node (lf 16040452263) (lf 85769960947740) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 1026930674257133640) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 6125039689778361270292) (lf 8121147495) (lf 8121147495))) (node (node (lf 32437539397651) (lf 109960223064128) (lf 32437539397651) (lf 32437539397651)) (node (lf 9076626847213796245654) (lf 1053967664244621352) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641470535) (lf 8053981280) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227927) (lf 891813891356016662) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286739) (lf 3178789) (lf 828750302701420570) (lf 286739)) (node (lf 18143888236565) (lf 963880280480464968) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 837764095133827116) (lf 1564735) (lf 1564735)) (node (lf 122609976533143) (lf 1044912088490803208) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 900803498022609030) (lf 3178833) (lf 127555698196516) (lf 900803498022609030)) (node (lf 6644097059) (lf 6862891440528599253016) (lf 6644097059) (lf 6644097059)) (node (lf 125908377182341) (lf 8412616117599299239990) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442819) (lf 7674638242969750470664) (lf 15772442819) (lf 15772442819))) (node (node (lf 9731940489) (lf 126452897726475) (lf 882809992917844030) (lf 9731940489)) (node (lf 129205167055019) (lf 774704905331245084) (lf 129205167055019) (lf 129205167055019)) (node (lf 99739700883462732043010058) (lf 1035944469373550656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 925803) (lf 7231844329804901122060) (lf 925803) (lf 925803))) (node (node (lf 84023517438318590189256710) (lf 94567328645164) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959840803) (lf 900822184887795752) (lf 3959840803) (lf 3959840803)) (node (lf 62128917192777) (lf 1035940071998275660) (lf 62128917192777) (lf 62128917192777)) (node (lf 1827007) (lf 936849887495585812) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1597587) (lf 3244331) (lf 8191246166121964421146) (lf 1597587)) (node (lf 2214846491) (lf 109960223457352) (lf 2214846491) (lf 2214846491)) (node (lf 860289795624386718) (lf 8412616112101741101100) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1558297154224275482) (lf 6493929528659879837704) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 95118293082253) (lf 3277151) (lf 936849888703545382) (lf 95118293082253)) (node (lf 11611185315) (lf 819738701508034584) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821732469624815622) (lf 1026920777310273590) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029808136231) (lf 7453367386077380771848) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3422740499) (lf 1035911486239457304) (lf 127557308973136) (lf 3422740499)) (node (lf 97318390292645) (lf 1035913683047809052) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634058124478159274122) (lf 7516979264) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503521126143666798638) (lf 855785093665898508) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7896026205551422750854) (lf 94567060602924) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12349489300) (lf 918844280247222312) (lf 12349489300) (lf 12349489300)) (node (lf 5839167571) (lf 1053958868554301524) (lf 5839167571) (lf 5839167571)) (node (lf 3514795) (lf 828747003898052630) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 3440955) (lf 7305703374689027883040) (lf 10000375941)) (node (lf 14966579355) (lf 1035945568885194763) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 8634031084182186917932) (lf 13624713411) (lf 13624713411)) (node (lf 53332690034719) (lf 6493974564656153624584) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 385035) (lf 3309935) (lf 1044931881982099498) (lf 385035)) (node (lf 56628540203047) (lf 8412697165899917639704) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453701) (lf 8412616119798322495546) (lf 44535120453701) (lf 44535120453701)) (node (lf 127008828350631) (lf 5534689831825006821388) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 46731190509573) (lf 963856091224653852) (lf 1044957172628963398) (lf 46731190509573)) (node (lf 7449468971) (lf 1026906483659112476) (lf 7449468971) (lf 7449468971)) (node (lf 936861435992506508) (lf 8412670170690432434248) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811091) (lf 5903633724897170210836) (lf 811091) (lf 811091))) (node (node (lf 10268893321) (lf 102263910039610) (lf 10268893321) (lf 10268893321)) (node (lf 105015777091735) (lf 1026938369496236072) (lf 105015777091735) (lf 105015777091735)) (node (lf 8043744303020015894674) (lf 1026940569324912730) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3211535) (lf 6494001593950499291158) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122313) (lf 3195205) (lf 8191246169420499304480) (lf 1122313)) (node (lf 87046201075363972919820304) (lf 1053967666190827620) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926681115941660810297348) (lf 8634103141776224976940) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 193520556818464) (lf 828753600028393480) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1695879) (lf 3506553) (lf 7305766433879904206896) (lf 1695879)) (node (lf 26940786663433) (lf 981870486713860124) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147913) (lf 102262098362426) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638249672) (lf 828744804203675660) (lf 15638249672) (lf 15638249672))) (node (node (lf 117108257235077) (lf 102263909990440) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737416622121) (lf 900814488306286632) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027448519) (lf 954875277631717452) (lf 14027448519) (lf 14027448519)) (node (lf 7986798647) (lf 7231844334202947633172) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590831888008332066826) (lf 117656804573248) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416630936) (lf 128650377510952) (lf 12416630936) (lf 12416630936)) (node (lf 65427317907479) (lf 1053967665184194660) (lf 65427317907479) (lf 65427317907479)) (node (lf 3490073) (lf 7674701301061115166742) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 7674566195271317061658) (lf 1106053)) (node (lf 1279039888305635348) (lf 1026930672914726919) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356211759) (lf 837764096744439852) (lf 35738356211759) (lf 35738356211759)) (node (lf 14430150857) (lf 6124985639985762959368) (lf 14430150857) (lf 14430150857))) (node (node (lf 352267) (lf 3424597) (lf 7453376408669798318116) (lf 352267)) (node (lf 15235063971) (lf 837753097467265048) (lf 15235063971) (lf 15235063971)) (node (lf 8412670170696942895236) (lf 918834387058524214) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778806341) (lf 855785093397463048) (lf 6778806341) (lf 6778806341))) (node (node (lf 10805715081) (lf 83571943735320) (lf 127556101013566) (lf 10805715081)) (node (lf 8633913991695816810634) (lf 8412535038512355262492) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 120410416455883) (lf 117654187327552) (lf 120410416455883) (lf 120410416455883)) (node (lf 925797) (lf 7674584201973245181964) (lf 925797) (lf 925797))) (node (node (lf 100615582834835) (lf 918828891043889196) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466531) (lf 102261024309288) (lf 1466531) (lf 1466531)) (node (lf 101553901283135817486237712) (lf 963886876006727764) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040845503) (lf 7305793440084505690132) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 872488965) (lf 3391789) (lf 7305649331493499338784) (lf 872488965)) (node (lf 2080595991) (lf 1035940071326973963) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 7822338316140471222316) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122610245066955) (lf 7674521149379438624776) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 112710479093893) (lf 3408225) (lf 1044939578295173158) (lf 112710479093893)) (node (lf 15369347237) (lf 1026904284635594776) (lf 15369347237) (lf 15369347237)) (node (lf 127007083520195) (lf 8486529194683838267446) (lf 127007083520195) (lf 127007083520195)) (node (lf 13208400238163494748198) (lf 7453376393276635529224) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 10403094675) (lf 83571944390680) (lf 7674737351848366751806) (lf 10403094675)) (node (lf 792728653582860428) (lf 8412616103305648078876) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388921869) (lf 125351842578496) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411994799) (lf 7305766414088694906892) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143619768329) (lf 900819990092513334) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307680295) (lf 1053952271081603112) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107619411) (lf 1026938369496318038) (lf 6107619411) (lf 6107619411)) (node (lf 3211529) (lf 6125039690877872898070) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3277119) (lf 855785095008075808) (lf 13221666949)) (node (lf 8191210140627843104918) (lf 119855828041818) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161600707) (lf 963864885774172204) (lf 14161600707) (lf 14161600707)) (node (lf 105784551419033653416149022) (lf 7305631303900850290696) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 647215) (lf 3359091) (lf 127555698245674) (lf 647215)) (node (lf 88859811120685952419553286) (lf 1053925882802733080) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1477224663142154308) (lf 8633995063081749282874) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 135805189808295) (lf 6124985642184786214924) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10182981044251920580612) (lf 1035913683047514123) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11879702699) (lf 85769960816668) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 963880278936961096) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 7674521155976508391444) (lf 2023651) (lf 2023651))) (node (node (lf 10268876937) (lf 963872583899070522) (lf 10268876937) (lf 10268876937)) (node (lf 105015642841239) (lf 1026940568519524392) (lf 105015642841239) (lf 105015642841239)) (node (lf 1531270608053633044) (lf 1053962167089184858) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326223) (lf 828759098526138390) (lf 3326223) (lf 3326223)))) (node (node (node (lf 22541666230281) (lf 3211591) (lf 1044957170078826528) (lf 22541666230281)) (node (lf 88521223381137) (lf 125353654616164) (lf 88521223381137) (lf 88521223381137)) (node (lf 117111747289283) (lf 1035922479812231212) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181475939) (lf 7453232278088559411208) (lf 7181475939) (lf 7181475939))) (node (node (lf 7600842271574581133446) (lf 3416479) (lf 1044942877501194288) (lf 7600842271574581133446)) (node (lf 1333091880732491784) (lf 85769423487004) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 15638012101) (lf 1026922977675739194) (lf 15638012101) (lf 15638012101)) (node (lf 7181262891) (lf 7674521151578461880332) (lf 7181262891) (lf 7181262891))) (node (node (lf 14295474325) (lf 116557292929064) (lf 14295474325) (lf 14295474325)) (node (lf 35737416572945) (lf 981879282806915112) (lf 35737416572945) (lf 35737416572945)) (node (lf 14966972619) (lf 954875279242330188) (lf 14966972619) (lf 14966972619)) (node (lf 2023607) (lf 1044923084412551188) (lf 2023607) (lf 2023607))) (node (node (lf 120407194837147) (lf 125353386082368) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371814629418) (lf 7379517379178834346028) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967038163) (lf 128650914431082) (lf 14967038163) (lf 14967038163)) (node (lf 3277083) (lf 7674728322658879438870) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1597573) (lf 3260711) (lf 7305703371390492999706) (lf 1597573)) (node (lf 88521223397517) (lf 1035937874518523976) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732417495893667069982) (lf 981879282807078956) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14363033800) (lf 7231790284410349322248) (lf 14363033800) (lf 14363033800))) (node (node (lf 1400971) (lf 3424599) (lf 828759099599880230) (lf 1400971)) (node (lf 12013887651) (lf 1026904284635398168) (lf 12013887651) (lf 12013887651)) (node (lf 47833655337027) (lf 954863184614424630) (lf 47833655337027) (lf 47833655337027)) (node (lf 125909316706469) (lf 936849886690279432) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14027071633) (lf 83571943931928) (lf 127556503666756) (lf 14027071633)) (node (lf 26941055131685) (lf 7527109337371195686940) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314784459) (lf 117655797940288) (lf 129207314784459) (lf 129207314784459)) (node (lf 827437) (lf 1044926382410612748) (lf 827437) (lf 827437))) (node (node (lf 118209782161559) (lf 963864887317676076) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388627) (lf 112155286831144) (lf 12282388627) (lf 12282388627)) (node (lf 114912724066449) (lf 1026937269984690260) (lf 114912724066449) (lf 114912724066449)) (node (lf 3195139) (lf 7453376399873705295892) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3244337) (lf 828753601639006240) (lf 1409392645)) (node (lf 6375596055) (lf 981901276059746388) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 8412634126500250615852) (lf 4765294659) (lf 4765294659)) (node (lf 122060489244874) (lf 5903651732698609958920) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 7526974222789667537028) (lf 3391845) (lf 7453376409769309945894) (lf 7526974222789667537028)) (node (lf 1368103) (lf 8412616101106624823320) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 1035927977370370102) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726957799) (lf 8781541966586139164680) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 12013723795) (lf 837755301926486044) (lf 7674737355146901635140) (lf 12013723795)) (node (lf 96768634421388) (lf 8633995046589074866204) (lf 96768634421388) (lf 96768634421388)) (node (lf 44535388872717) (lf 128650377510976) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 7674728317161321299980) (lf 16040911023) (lf 16040911023))) (node (node (lf 1261025489527668744) (lf 981884783653765174) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 65424633159703) (lf 1026932871938015272) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698586323) (lf 1035945569556414550) (lf 14698586323) (lf 14698586323)) (node (lf 3326217) (lf 7231844335302459260950) (lf 3326217) (lf 3326217)))) (node (node (node (lf 73735) (lf 3408193) (lf 999900283084193824) (lf 73735)) (node (lf 35736342732825) (lf 126452897726560) (lf 35736342732825) (lf 35736342732825)) (node (lf 8338874188302428700867) (lf 8634058105779951190060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245099727) (lf 1044923083607244808) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1302673) (lf 3506547) (lf 1044943976610185258) (lf 1302673)) (node (lf 127005875364007) (lf 1026904285978066968) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512069) (lf 954865383100809274) (lf 13490512069) (lf 13490512069)) (node (lf 9076843046387410583718) (lf 7010429357724455305228) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10268876947) (lf 85769423388683) (lf 10268876947) (lf 10268876947)) (node (lf 11745452199) (lf 1026906485001322524) (lf 11745452199) (lf 11745452199)) (node (lf 7449747535) (lf 109958679756872) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 828747003763834900) (lf 1859763) (lf 1859763))) (node (node (lf 12416458905) (lf 1053944576715079738) (lf 12416458905) (lf 12416458905)) (node (lf 135801968320663) (lf 125351037239336) (lf 135801968320663) (lf 135801968320663)) (node (lf 117112149942421) (lf 125351842578528) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277077) (lf 1044931880639922198) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79791760533807327459983364) (lf 3342663) (lf 1044926384021225508) (lf 79791760533807327459983364)) (node (lf 88521290514576) (lf 126451354222603) (lf 88521290514576) (lf 88521290514576)) (node (lf 125907840344261) (lf 94566053969964) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181459523) (lf 8781397851398063046664) (lf 7181459523) (lf 7181459523))) (node (node (lf 3288473613) (lf 9060024331) (lf 8191246178216592326704) (lf 3288473613)) (node (lf 90068884478223274941366282) (lf 774704902110019612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027399305) (lf 1026930672914726976) (lf 14027399305) (lf 14027399305)) (node (lf 131407411962027) (lf 828747003226963980) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 30238247673875) (lf 126452897726504) (lf 30238247673875) (lf 30238247673875)) (node (lf 91882494649641645491159056) (lf 94565516541992) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16040845519) (lf 8634058123372137234508) (lf 16040845519) (lf 16040845519)) (node (lf 25233924214) (lf 7305658332095684329492) (lf 25233924214) (lf 25233924214))) (node (node (lf 102815008776339) (lf 128651921014848) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276715) (lf 8412535047308448284716) (lf 105015911276715) (lf 105015911276715)) (node (lf 16577716439) (lf 6124949611188743929864) (lf 16577716439) (lf 16577716439)) (node (lf 3391773) (lf 8191246163922941165590) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p42044 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac27386c9099149b69368270a587110c950522ba4560362900c34b24014b0609092bca57f21dc443c8f5110d4af604f835701ed14b6050852ca577017c06c87cd11e61ed40408005253148b606c922d031d21e606c87cd0fa223cc47187b510f201fc00384aa8a5f028429752b980d60d6407b52b58472025495a52b78776208295ac12d25670eec92652b1806e02aa957c7b9105d4aae2ac805f08864aaa956c05f2557134c25652a7a54e0362954c88f0b2d4a9e3e887b901011f5e3eb80d8a54b0eac1f252a380be06dc0c752a18df2145294fc3b505c14a7623c86a6a4df06dc937529b8f9a036294cd20305a54a2e94580d8a52f05dc2f148d991ee23643aa529580be0bb401d807ca5271ee441f5291836e040c177834510414a3e1f683e4a51b10c41bf51fb81e203ac8fd520f81be03c41c3482180be48e4458882105a2003c002920ea473017c3de87eb247148ae91582d6a5171f4c42bc8cd10ad4a2618e8380a50f48bc3fa5213802a0364909879e906722c4419528580d2094c30081a890e3238c4385283826a496243fc85b10fd206640c80d88f9f1f3c06c52818072017c081820f00fe49fe3ed8150a4fb499421d5251a4a209aa90fc291243d49ee3dc87c4a4f304b40c642fd87ea0bf293bc5b70c9618ba92fc06b24bd49d604b82fca4e70bcc41488eca4e30dc421d484d91ee2132937c05f020608c4135818d24db48bc405526b919a20c2934c83311621f22933c113066a0e02923c09b02260cd4923526591d221823d2c7a51125498e1ac82e09053235441451ff81b247fc03f523581be03ac91a52618b6247ca3d7c7af1131497e1ac91fa914b23dc452485da45e20ba425c84b11f22172474c8eb11d11f563ea80d8912b23dc44a525d82d20eba3d9c4330f66212a3edc7db11ea1eda043c117038e021a92dc57301ed49660348251079e069a92bc11704f1495617f882d81b2484c416482b91e620aa8d6c04b2359494e14586af05b12076471881ca4a3202c3dcc8e30f71492603182ef2491493e0db826aa49b018406c922d0325492e08f8280907b20b441e837ca49300e403e47c391ea1f0a41dc83b06f9491e02880bca48b206c91ec8f5105948ae915881ca44f018c91e48198f9a23cc3e047a990fe1e9606c87a90fad1e7640c88210f3a1e943da887d244d490e3e880d8a44f489c040524191c621e291fc821116221f291ec28b05a548ee22185ed096548e603e8003031948de0259184907b23d441e52358092021a919c0a10ada03da918d22d01b148a691480d8a45f238c3f3522d8fce48ae47187d0a4531f4c8d1818c90831e944205227800e12b23f1c8f30fc54896030803b020606dc911c07d244303648ffd1ff0f69487e1b2806b079a0b8290ec8cd0fed482e9058818a43708dc0c6521991e6206290bc067010d1fce47a87f290eb23cc43a521581b21fcc909c8f50f9d081e04e8206a423037c1c047e98fd2233440f520f831a01f4906c7e3241723cc3da520984d60544404920791ea1f6a18bc09f062d46560509194a40b1e944105203904203643d287d4862f0d8418b420b813a082a900c28b05a1082e09e820a9077036441d91ff91e61f328fec06b06ca47ee14882e0811b019c04648d380d60d9414882e28f5b1eb44695175809a45d28fcc5810a9947de04e820a9093163c8df47b18f6221228fac29b053a1d8a8f9c5d50f0322643c087af8f5e23ba8f8c2610cdd217642e8434a3df067c1f351ed816215528f5c7670efd47a60f48216a3cf09dc11551d3a3a6212a3d5c8e90f56218421951e58eda129c2f951e387260eba8f0d19900651ece3d9885ca3bf0a4c02882bca3bb10d41e191db90ba210e47c8842a3b309dc0b5822491b7236c3aa48a39002225e47588968ffb228c47c87fc8fdf1ebc3f751d7915222f442851d591f2228a8e9c8f911c947463178755114e23ac46d489d91f222728e7c763239b00b40178692a3970a841b18314a3931dc40c285f4a38f0d8418951c586be0c528e1c4890a99470628f854ca37f1dfc8dec66d0b5723a447588b88b43168407185aaa37716bc2e951b9803600bc24951b7852a0a4c20551b5880e102c8d9c09f05260d8418a51b18c1e18240a351af80ce046404351ad80ce140c046517788aa45da8d5c0a10aea115429751a9903223cc41d485391e6214a13dc0e301e609ea8d3c06d098a1de426151a590f6468e46687e8a34313148cfc6bb0d8a1d8a8cec3950759466e07480ef0065466614a82970ec5465e0368575098546562bb852ea327077c31351918afe03da8c7c13b0b9d4636124866883b7045c03381db010d462e08b806703ba13e4044518983a6189a456c8f31159461e09a817a85070374075827e84fb0a0c06f827ca30b019c280808aa30715c42d4518181e209fa8bfc0670232022a8bec06709f6022a8bdc11d070d45e60af82af006545de05085750a5145c6050844f22e113762b7806d09ba1134262517580ce046c27a808aa2e7019c2b784e9098945c62a2856d0a5145be2b784e9098545b62e385c90ec20eb48b5c2bb056600ca8b4c363062d459e14c8312917f23dc45f51658ed21e028b1c145040945863b58780a2bf17042e18032a2bb0e3420883f6a2b70a641af82e8a2b3192c2db862ca2ab16248aa515785920bca8aac4a709ad) (ReplayFast.packedGroup 6 0x17ec31f536f886208cc92848c7847a0eec0c6484f85de0d2c145805f012e00e494581270f6a1edc3cd92191056481c900922706061dbc1dc83bb0cf60fe40ab884f0b66231a9b6c6a109ee12529b5c601035d4da615e8397075d4d9e08080410a7e02aa9b2c203040e051431f536380964d86281808aa6bf13f437752e58d224b929aec6cb0da21d8a9adc6930ec54d6604d822889ff13fc047535788b2115c3b1535590fe12aa416c097069a0fd44165353a4160b4a9a8c8af0cb54d3e2b784c4a69b0744942534b850e4a549a4d20b05a14d1e1c983aca68b140c047534382420e1a9a0c57b09954cfe27084c4a67b01a412880f6a67700dc26a853f00fe49ec054495b8e16256a97dc11925f54ce60e692590036485a99bc6830d454cd6128835b079e10ba97dc04925f54cce1ae8384a5af01a496b5331905e48bc3e6532f8c5207c2996c3f5047207b2995c35b04aa4a7a8c8c25523214ca60bd813907594c9e344870aa64b10fc255532390b6208a975c25100d24baa404c26d01521f0c404532188a6125a225c44b10d546461b49190a63f1a0c385531d8fba1f1298dc69d0ec54c660c692ffa5fe054298bc4f90119461608d9184a62b475445a866ca62715bc261531189c2130a987c3a50ec54c368d187a2a61704442d453098bfa130a983c03109294c0e45e87d70f6a21fc9815305a3320af2981c0812603001c25552ff8fc61f6297ec5ed03254aa645e92a8a5f7075490b5287831e4a1c0f752f98bca19a297bc60103594bd622684caa5e70e5420552dd863a0302968c5e50d56132a967c7b901014b0e0259216a56b10fc25652b184a204d40d3483d868620f417f52ad889a138424b52a3911e165246bc6a1092d228645088d6a5430fc4217529b814e1f143ee815088a7114c2288762a53301f4906921aa5231814946c4eb09914a060db921a87d3181426143e187c21d6c1f45253a47e12b23e8c06b0fa1036608680d88cab090432a47e781261f9a91dc063253148ae031922aa34301b48d047a98ac21ea23cec0650f3948961189224a2f305b48bc42fd812e0bf247cc347251923de04c92a091eb026496148f386a24ad2475c06524a5238e2b1923a91c304a494048df84624b7246ec06d25a1236e03692ce91ab08c495148d184624a42467c55b2559233604992b08103017c040407d80be01f203fc05f00fd020e02f808283db02540f642d180c60b42055c09301550bfe04b82fe83df02540f741f1812a07c2257c065095d12b603284ac814f024c053451181321442255c065095512ce03284b28963019425842d580c60b5216cc06305b10b4e03182d285af018c16b419380c2064a0c7c061031d06460308190831b01840c6450f8132143a289c0990a2502a604980a88607025c181451581321452180c0970601231e47588da913f23ac44f483791ee20da3ffc8f70ffd1e8647187a09027238c40947dd91c61f7245ec8f325351e6e479879a910b23cc463486991e62212433c86910cd20164348804917722f445d48a9917a22a2450c8bd1141226645e8898910722f44414803917a200a225c8d50895231646a88c49103235444048c191aa23023d3c8f90f4d216e42d88d09167216c459489390b6224a458c8b1119d205e4588816915f2334457480d919a20323cfc8f50f3d21be47a886e902323d4408475591c21d5246bc8df0ea921ae46e87548f4f235c3aa444b90d6112a00ac7a700291e8e3d180148f431e8400a479f8f3e00523cdc79b00294946081805f24a14bc61fa8239069a1072900c0632401486e096806124354bbe0878047242d4b162b792c4a4c701ac93151cb813e472a8e2c09f2389471e04f91c6a2df01b48b752ed823e460a294c0a10a51030e04d80c28183026c06042e180d60b82295c0a10a550ba603582e885cb01ac17242e380d60b8a173c06b05cd0c6e04f831a8627027c1894315813e0c528b3c09f22cd0c6604f8318898b01b426241a780d2069a0d6c069035906be03481ae8113019c044408f80ce023a05fc09b017d02f604d80bc835701a40d541a980d206a2045c0670115458e04e9162840b02741024203813a080a104c09d0411131e03684c6899301b426444c380da130a941c1c32505465e22a9196a2ff012c8bf5237823648da8c5c04d2315456e035915aa5d70da492d52e9901609aa973c069048a07240d35251a4a201f2972c68f00650dae39d836aa49300e4082927f249120e646a8838a517041492441c780d209140e381a6a4f30d1c084843106f5021e0348245038e021a3e6c23900c60eec93c40d981b2157433587cd11e6201c447827106ea16623fbc0950fed195632a81930fd6216421046558caa4a2c21052e3863e0aa2265c06d099549ae91788548fef07c4181926b0fed21664588858a5c308f4410488d90b622328d7c04b235d1fc647987f0a5bf480c16c52dd824e06cc0c652db813a093c94f52d989da1b6296bc24501ed4b5614882bc905b20b41815169813e45a2969c0670096022a06cc10d0aba03623e9c7d301b1076e02581daa5a313bc04552cf824215bc07b529f824220662b880f68fcf20640554087834e006c04347df919a1f7a3e8c05f01b2017c3e888e30fce4a7c0c652cd8e86165a965c09724994b2643a87b48f53017c04c87a925554b1e3f98876a58b)) (q (ReplayFast.packedGroup 6 0x27342088a0694e3027c51cc09b0676036c1c34a35856e0cf24f9ca39263e28d24d8c9b1150e1c6c4d649b18e1e1c544d849db93b61c5c3888a8693b729c43878a76939f10cc4adc86112a323a43c14943813602744ad89da927b254401380e5034e07440e581c51e5e24fc4a18eff1279250e49f80e5004e06bc0d3895103a2072c0e286191e5e05f477f894292a3009c07281a7035e0714a128950937f1daca16495b939e3db41098f0c92a324fc7978951137e1dac1c6817d01ce039404d842f13e610447b083c3139e0fe44a6c84d1089250e3b5838d0142027c4a689430b6210441e18845109a23648ae86730dea256a4edc9db20213bfe0f4809b013a403c77f82151ebd50b61e1877f28571ec4478542985161e6aa13c5a90aa15096050809d28493cbe01380e51e5e069a7b0c76b071a10448ee49b58f5e175249fc02701ca069c4da893f1e5f026c04e81c50396088a4dac9b5004e0394780c1d1034d276e7b082151e01273e10782111dbd26d64e789b5004e03940d380e7085e3cbc4ed54258b8a19843234f2f841a039406d827e93b7026ca128f2f0822276a797cf2f0422415a4edd4250136276c1328f0b042607147b55425813a403c81082650822276aa11c35f05320b8aa10d20d03191d3e1ac941c8e93014c06042a18e921d3c2f9429f853e0a843b1541f812e0d0c3ea541d85220b8a95fc561088612cc95f8514a83711442de84990dca124aa0cc063050e1e6a99fc44d267d505e2b284430d5e12caa0ac6af0961504e096922ca8232a0c297540f8132158c45e42a985da0a1c154540d849a100c101540b823a091c07b5409823a092407b54078afa1322a02c56f0b49500e1ab832f28030a4c18953eb848e4faa9ffc02f27aa457c0bd52c3822e4b0a9fec04b01114fee2e288a8a7f34f9c07b809d08154fde29b85331dc14e0e9c184aa8fb705443ed807ea7eb047c0888ee6a7db0ed40ef839527d94fce26984b0a7e318ac28752698642029c9349274a7df1b5417453ed848e10bc0708280a7d70d6c21753e9a4f6029a9f3c09f06c203da9f2c14308024f8e33091f6a7c3049c0968ed0a7bf1e7c3db53dd872a10ba916c06124594abe9579274a7b70c849ecc28b24e94f5e02c8032a7ab1a2c9e9c77b0ec54f461a18289063e0bfa9e7c0f501c60b8c00e808a86ff1d0c1bf53cd8c0a4f2e125813d035d4f262fe857b0991126e2ba849aa78f3d642fe8f54a46308c49188190a78709342018361085d0e2620191c687070e240708382a77702ec1154f078b5e1752541c5c50c8129fe09b82028937115426244918922007c24d4a7b80a61524536c44f092529863af86a694ab16fc2f14a4f856e0ec2523c395076128de05d81fd0451288624485e293fb1df430a49dd8efa0f924e1c4890d4d269e186840a92af1924320490f8d061c12455c51f0c7d22a60fe864090a316ac3bf474d8d0e00ca3a5c8b71172225447485d50e961dfa048ca7f278e270c53689fd14c21d3442888032762255c53f890f0122025404c80930e361c3c4d38a7b017622a452a851f263e154c783830b08f212340fd80329153270c53689fd14c21d3442888032762255c4548095013222ac9d38a4709124a5a3a6c9c30e9a29b24e1c71714fd05d60ba85e290031a1c34280328e9b29844e188ef11762a0c3a6880114aa198452787690c9229fc424866d144216042c68a3708fe47049e449c395061d344008a550cc2459452748018e9a1e1c3c58a7f012a025c455871b0e2e1c3c4d38a6d14f61a0c3b1870707160c349dd474d812a02644008a551386291c9d388a711d21d324e1c80114aa270c473874c938722ac5308a7f13fa243c04880950132025c3ff88a5276218cc93b87190e361c5c38789570ea6293c51b89a714da29ec05d83fd0eea122434189dd0d4e154c3b183a307420ae428e80328e9b200452a88ab150629fc8b089c30eee4f0c3b1874d13ba10943cc84050dfe4f263878a7a8e9b025404b83fd0e9a1dfa9e1c095012e0e2c1cd93ba9157298453f89fd012a02642d68633114e22ac4528897100a22dc9d887190e361c5c4ab8a37134e29b405d93c1148e16f42448a4f0aaa192c2c0866ca78317542e9814908c208ac2aa82590b0219c2400ca8314c227f44878091278629ec9e4875d0b8a16fc5278769279628dc28f86430e161c141b18739278220049d8895703ee03dc05885510b3e187a9e5c71914fd4f2653f863f0a3e4f1e38c8a36a78b16fc31f53c38e1e29fa9e0d3a9150549969328434a77f05dc1d853bd861a1c1a9ddc3fd13b94ee60ec8224a76f0c349dac39508094ece1498314a763025404993af84ca08629d6d2772757229c9d4c8e90efd4e9e2d88632a74b1dd43cc53a380c621f492092052743490c00582d2a73f02642b288bca73b113426f84c290d71ad4462886aa737014c05f539987ea10829cbc7c310ed4e5625692c901014e4e2bd82430c1218e433453918492047c40c538f80c217b447191a503254e3601f806101fa4e2c46f87e30f814e2e10a80a6883b0d1c218841ca7131a243825387868e10c43ea885908394e1601e84d1095a4e0e964807ea7030d6c9a1537f808e02fa9bec13d038d197e32f937b8b8a18fa9bcc24b027a080a9bbc63922c54dd60a1839504054dce08c917d809a45f29b8c1af26d6) (q (ReplayFast.packedGroup 6 0x3aa49e38fcb00723c5614382ed252a3afe3db881105593ade47f88bc9d53077c34a85e500da01747548eb7063a3afc94a909b206e3de42ff85f7024e1d8c46a87e50f8623347c28f15212229ec52b8099212d3e1607680eb078e4f7275fc06d00ba1ed43db87e31022063c0c880090006003c09388bd1ef20b141554eb781da03740368eb70f6a4a547bc928b0702421275bc06d00ba008c3f1818f03220024093812d077622f47b28f9306960e247c24ea983be03ac036823d046e08c4831901520de17fc2fb93e50ec528862de8a209c93147c3824e398b1e076449a4a7d924a05dc48a4a5787760d4491848a18b1e16242d9806700da3aec488806b1cea01a471a85830b22133407780eb00ba009452b81b103b2077c7108e57024e08c471c85e50c3e19a431485bf0bc629f491492430f9e1f5c1dc83bb110e216c75487971d7e1cbc39886f30cf20b3445085b90f42143c01f8eb71c0e15242954a7d80d601b40338a7d1ce938e6033806d00d238d4118812700d639d49168a7d86a60d4475f87971d51295e03685b300ce03ac06e8a570502395a52bc4cd00da16cc033862700d238d42c7949f03660984710817712b916d605d85548b67160c2c784d3099e2a2c3c188e711de225445d8a7d1c9229248dd85d90ba619bc2da85b30b62295c71c81b3295224d271cca5100d2019c3308e38a95306c42668231031e1fb443f84b31d671aac3774e49a97216242c78a3b14fa133c26984cd295218640ec8e4901de03ac0338eb32987178c2df8668a95329f42c7858914761334a4f86250b7a2a2c3c188ef117647c44ae92971c9312243784a7d8b1e2a2c3c188e7112a133c26985830b22133407580dd00ce528475194a91d6a52f471481271c9229f4a4f81b30502522253ec06700d6134c73e94a9122201b40d8861903be2944a4484a7046229f4a6187730dc20d44a624e49899e160c2c4858f099a189c30f8a49036217942e98e490b62295aa62c7971d5939262698067099a133c75a94bd1c5252a4a5080eb01ba3924a609488a97b07642f086269c9308c43148127287a063c72487e50c76221ca5e8ec2a987019c0358e7d00ba48a43eb83bb10b63ab439887971d9953060ef8280a97f176c30f54bd8886143aa09c237282552ee3cb8e609c2737ec70a8df90422384a6fdcdfb1bfa084c71f4dfb842a083c6fd54b9899e134c0338e990bc2019c034858f296e2a2c49a878303c623bc12c88bb0cdd52de07580dd03620a047b554b581524c740a9490780ce024c04c89071c06152474e54b3a45a242c30c88faa96327d42c78a02a95f019c75154ad80ce38a2a55c013000a4e52a54c06900ce38eaa53c03d00fe11b443787b69c3f01b470f84d309aa3e5a70fc06d00ce38842678e1e9ed701a40338f6a82ff06040bf9212a94b134c26a9118a9471ed443a84aaa94301b4033914f1d97134c765549f925652762c78934a9374a543da82cf11794e1621f9384a14701b403580671cea41ec17890a0a0fb01ac0338e7920fa0bc48515499a5260df27b5cf531ed6386c0348067292f06cc7184f6b80d23d4c0338e509ea73dac0db81b91ea53dae7b581b51f75525616c87e90325524e0db905ea92301a40338e391cba06cc713548f92f6099c4b8548d85d63a4aa45c1fd044952260338e5e9eb706dc0dc8f5aa0ab415472f548780d601a4212839b07d55216036806900ce3f9c74d81b720b5420e17782ed2105520e15b8a6107595206035806907260f9aa3fc06900ce3fa474f81b720b951f6036806b28f71a0436f547980da019c74d82ed2115479603680671d360bbc87348a18eda22848f2547781de03742d454758f7621ec26984ab000e01faa39c7010e061b6220ec233083951c61a2923aa8df1e7416951dd846e08e48ee546da3b610d2a35c75d0ec20a8aa34c31b28cf0e6c2035465850e518e1a982d2a59f4b3c4485317809a4c5aa30c8711111517e8cd84c4a8bb15f4262545b8d121c32a2cc6c92839415682a82ef208d515e2a49455889e14a2a29c11d04fd514631c91f6a4d347d417047c787ea0c843e381ed0006003c93447c78ff2487441987c705fa0014053544f8c5607c2934c34324d1513611b812d0325512e030823f0fa951262e3944788ba1d8aa22c63b22ed510e1a582d8a883050430581aea87f08f40c945178a2e197aa1ec237025a083c0d99286a877043c045543984ce50de9328782a86b225c43054338af21bf422e852aa86306a41f5542f80d60b8c01480f6a3a30e340f491d08ffb1ff410c542d8b7a4d4e3be8762a64f012404650e387da478a810c5c50c7e126c30a500f8a3e154a778c6811de129b635286a300b229b27ebc39902ce0ec27b6c0bb06753d8623a848700653d7e02980c29e5f028404f93269e1b4d4c0404eff9fae427c1dd90e29de31b943514a878d4a1d7c1d64a77814202743214a5b94b63bdc2998ef094b714dc29d8ff6946b110c90949ad8ec20eba4a1c7211285268e050809f0e3a1c4c4d1931f135927ce04d809f1469273604d809d02ee08a24b1c73111621f524a1c0a1013e1c5438f89f2927b028404e893c927f16c42ea493d8b7e19120e1c9cd127a3cbc49f802701ca069c0d780e7085e250c0e18962940f1ae43b1494392c60274a128a5b03d240820e1c1c90386250a4e6c93d127e) (ReplayFast.packedGroup 6 0xefc1dc930f8efe4b7e3d388e4a37b019c70d91bd03be385270ec7971c3946f603480671c2208c40358e171c4e1ac426680ef01d601b402e890d149a19a4535861f094e17a42f884a30b7e297c2f1877328ee3894a56810b0efe239c71c87630dc60e2c3cb88d91c3a0a3c1a883bb25bd38e634d868914ba1c4453146b1899a03bc06e8067043238e435885a91c49448643d92412346490c004818e9ccf13342d446b1a242086471c86b1099a03bc06e80670b520eac7335121843238e426680ef01ba019c88fc5a91d3d43fe4588730a1a71e0c49b46b19c72133407780dd0b521ac2861c6810d49426e03580671cde52f47395095a91a39f2849c78309b6220e44188ee9f2725841328a048d63019c10c8e9f054a1334a5e8ec702ff1bc437786810d4d04be1a2805d0f9e1f54a38879f240a1ac4356812f02620b443d3817f11ca1dfc49b4e398432133403580691c723e4ca5e81d92126426c26890c328ee42ec84a8ff6a18752f484ec0ef01ba16a47ff9068a137076407780dd00da426c2d48fff20d9426e07780dd00da01ac03485a921823ff484ac2ed036e245a849cf93099a38e410c909309a20eac07780dd00da16a484c50939f26133471c94bd0432424c7c983ab1c71424e07780dd0b524252845c887103541be1a892b6a047133407780dd297a41bc2689022a0df01b4a3b914ca04716a48a35015899a52f27c9c219099a03bc06e8f930dc316a47d546dd8dc21d5c36e4f938432133407780dd00da3e4c2d48fa09f27086426684d128ee3e6c7c986f09fff03ac06e94c09f2701ac7c086a11ef60bb47c989869c73086426680ef01ba38e42d48f8e9c73086471c81d31f4f133403686270bc23e8ea3b8ebe9c7313340348e390362521426886270bc23cc67f281b720b138e610c8f311c7224dc7c9d1bd0f053cc6266861f0bc23cc27a2d11f09a2449a798c0ef01ba133403682191e2b16a475fd12309a2446a71cc219099a01ac01280170c32164426888d7215e417488d912f0206125c4508695211a00ec78a48d7899a51da450c025002e235a2c8c0ef01ba01b42d4912284331334036806b00ce009400b85910b66086474d90ad294a449c4508f8d0bc2189c24b81b10d2a1a844aad479211600ec94a82871d7d228610c806d0b66019c74d94a500d23f9c03590ad0b0616242c8858f099a03ac0a481b50072049c45087b50f6e1ef43f187c3240e2104463911112aa3cc471c8f4503c6514c10f820d2046054c11b85d1031e179430f4f458b66019c03682191d3601a47f381b5293938e6034806d1fce049c0338e9b007206d40a4806b215a037402e801721ce47941a2837d063a030405e8549041a44840a980990ba222f4313823703c6087c811495580ce01b474d803901d6008c05488cd041a0854109831d20b6408c1c4945321a60c8487348a180ce01b474d80691fce06d4893806b215a4a5484587cb8d421bc210cc5b30b0616242c8858101de03ac036806b00d2009400b80231142135471c930f212606c43e590011eaa3fcc7e98fff0cd20864314801102523ecc31d8ffb0a1e22243dc929525163f2c7ed86a1057a4db419a85508f9738e42c785910b1216cc450930f2126077c0d8858301de03ac03689551c3e3e8c7d28f710cd218a47a28f930022000c0968f650c763e7c2878889111a1ee43e5906f01523b8a7c9c06d1ee208c40358f7f00ba009400b8023202a3b8c7c9929520de3de403a86a1057a4db49dd89389f2718a4118806b00da3dfc02e87b50fc61fc446381ef1f263d943cb863b1f4e3e7c1a9939ea0df01ac0368f7f002e008c03e929505de3de47c3902f8d420cd415e5015812600dc05487c50f821ee491788bd00fa0b140c64f4584ca280a4aace39099a16442c485b31142424c30f85d103be06c426a80eb01ba01b401080170072049c10c906f2282176c1538f4512aa083410780bf205e152431f820492ab01ac03690c3007203b40a987df0f764a54945909b24ce43fa153c215296908664508e39099a163c2c885890b664c3c849861f0ba2077c0d8858101de03ac33485bf0bc628ec24482a712aa028c2a4864515162574a5881e50f06099447387ff04310a9e01c806d002e008c10681530fbe1eec03e93bb057a1bc453a89af054e42724aac06d0aa218ec28f89551e0b3c1480a82131e213c1610a820f1e0925564aa871112b14c3e0ec9092a12f1f8c0c650939c723e1626686249c73228426a85b3099a01b40348e3903623e1484894bd1fe606dc833509181d603741404f859c7206c445085b301d603740348f8505023cf27c2c1b9036e4f1a79ec06d00d23f04754c1b51ee138e62f288a109aa16cc2c185890b221334036806b00d2009400b80231c72527430c8ea9092e387c7f990b903be049c83388d50fca468c3e187bb252a4a2c84990f31e7a0af2754cea90bca1354036806b00d2450470f8ff3228642e40ef85ff0bee049c83388d523461eec94a90930d3a4c3a79ec31d066a233479e4ea98bca1334036806b00d23aa4a5090c520023e942ff85f703be049c83888d523461eec94a909d0d3e4c3a754c5e500da01ac034869b03be3aa47e990c320863dfc2ff85f70072049c3b188d50fca481c034806d00d63f4c09380eb00420e540a8820d041e080c80d4ea98d421a6c34a806d00d2)))) (q (q (ReplayFast.packedGroup 6 0x17fc37084d30b463eaa370c067099a009400b84930bc238a22ffc4cd004a005c09784930bc2125406c85ff054203bc06e806900ce1a84370861903be168c4098e111c2a4d2c712481380d601a42698f571f023dec2f694668dc3133431282a10c9201b403484cd004a005c09784930bb618543ad85e1092a1a841d8412f899a17fca5e812e8b2701ac0338e7902163932147d35110f504be14780d9099a0a84034812f0bda51dc7ab412f851e0a8406c8567099a01ac03485930dc251dc7ab8f81047e204c77385491f52110c5208f8901320d14177810500ba514c92181b100e6490409784b3001e0b349264813899a51dc298881314823e22409c0fb006e01ac7c0805d002e008c17783451cd61f9c7bd831d0d420af2370c0ef01ba1b822c9c06728ee3892147c2a101b2159c2ff84cd00d2019c2698e110bda204c244828f0cd63882147c0671c46122414780691c2208fc29884cd00ba164c3d2810b1c43464c70a47a58f4a16622c9c5931c41388e04980991bf215247114e2180ce0a3c0348e11047e0174a4687d69027036426980671c3a38a206cc5ff054203ac06e806d11ae40547d080d90cd653047b840d980da019c7108fa5294201a47aa823f0aba041c0358f7f099a017406c949d2486204c37886950d423de401d82ed050e0ab206cc06d00ce38847d294a10aba01a47aa806b1efe13340128017294a3dc406c84950d4224347bc82ed2449036603680691eaa019c71081b7294208fc083806b1efe192402e853101b23b8c2a48f9f0c7e503c2df87b511424a547bc40d980da01a47aa80671c4206dca50823f0aba041c02e8093006e1f9c06c949ea94b18a403680671c4252840348f55047e157408384cd00ba077ca5287d71166195c2f28624a94b037403680170126026404a8ee31f3e3d9410f8549017d5286035806d1efe0d14a4fca411f0d5276077806d0126026477194571f3d405680a85fea8ff0bec8ae53c78f5e1e0a8c4c06d00d21d743ab86149f1b1dd430a45ff91ae01b403385ff0bc2386c7c684d31f1d17fe03382a1099a01ac034805d0bfe159c9e38f8f1d3e3fa4857823f0bda44bc4509189211a51fc82e803b05da040c03e87b510ea1f8c0c888d500120044a4d84b2a78f0a842ff84cd00ce134c70d91891ca2042c3358067231239440348e310bda08fc0128017092614c44838567278d5236459865aa78f019c0348e3100d639bc02e862714d606c49e38a571d4a1e3474b45ff899a01b47c691232312019c0368e9b290a17fc82d547984ca19c2a33c2ed12f1242e2b3805d047e17b44859453820a0bbc1a288bd245a1ed4001807ca69719ac2f68a4ca37b0a2c91d511f8696489a84dc2ed2695408e4c2837512e13e9e1b682ef214539ae1a2828706521f9c05584a50f8a20741694e2785d651c270bc06b00ce0d141a18e6a948303b406e838692ab3b0429d8e0a8d6307f4a3346778eee521a2ffc025002e133424b8695020601b403584d3224e42b445089548b23419c269906885430a843588a6b0b2219dc52f84a70ece29343bf88e7112a385c26984d10bfe3e9c30c85d91481385e2c882a1099a03bc06e80671c2e19dc34dc4cd0ddd19de2c886b1121a0a8426680ef01ba01b4035806900ce017401280170cee389c8118461297a178484d8ea11c62187c8c48627092e17943bc8e5103621a6c2d48a670dc63a7c2c9855b14ae1e5c74b50238d620a842c88677099a03bc06e806720463a64267911ea0471ac415085911c4e13340bf4e278cee133407780dd00ce385e70b8eb5099e16a47634e17899a019ca5e8ea28cef133407780dd09a619dc81185a9225d19de26984cd01de03740358677297a178445085a912f642bc176908c8cef134c26680ef01ba01b42d48ebf0bff076471344db88c201b403588e711da220471c84db0dc61d8c39a838b14ce298c46c858b0cee28cc2448a5c8b230a842ff8e17099a01b4033862703b23a6ca5285909c2f385c15086b102e2389a70bc2a10bfe385a70ec4cd0de1385e0368067099a3a6c75e817f875605fa2ffc6b105421784266806d00d652f48569127114251e44bd42a18d621334036806b00ce009400b85ff1efe388446b8fa11c3e3e9415084950d42385a150c5ff00da019c71086b11c4e1ac42ff806d00ce388446b8fa114d6243426a81071c3e01ac7bf805d0362387430c8489149a0a8452e4e1d80da019c7108fa51c3e01ac7bf84cd1142385e70b8f7885431da43bf88e711ca22fc44e82a10be61a642dc85bb00760a1c9ef92948bff133407780dd0bfe134c37085ff0d621334a3b8e1c9c570bbc4bd4e1d899a13442698e1d1f35389e495807b12f5387670e87cb1ef538760358f811c2f0bb44bd45ff8d62019c71391bd0bfe29ac48681b10bca01ac70b80691c22386c266805d28ee38942ad861923263854118810b14ae4f1c70e45ff8bca17dc2ff8067099a29ac46b8e25295a156ca4694531d6624347158a5ea8a703ac06e80670216514aa46c06900ce384407580dd0462514e1408e149c57019c147806b1c2e01a4708805d278e514c715838b140d46f626691bd0c490a3e033806b1c2e03b406e8345070e3862146c28f051a1e9a70ece1d1c55514e9219241096600442238445249a0efc98753c78d5e0d4c9219241096600442238445249a) (q (ReplayFast.packedGroup 6 0x235c88d425b89b219fc03684cd01b201a47f381b528ee448c083806b215a017412d9125047e157452090e70b0a0d149458eb70f69096e33f806d099a096c0348fe728ee448c03590ad0c9208645358e2b12b6103c1dd83e11381256e12c89f512b610e2715c4d900da19fc26694772246192410c806b1c5642b22dcc0dd004a005c05f8493041a16e2722c8a10ba2055a719c0ef2615213e19480a68dcf291c217467f9ffe096a150c1df0542464a2ccc3b507dd14361ba843a84e7450c26a914c84b701b412d82731482413a139c0d900da01a412d8fc1024e01ac821814909b23cf4075802125160d143da882b0fc6231c8318273041a14347888f05281a080c82483f127b5143606c84d904b601b4139820d02923cf4035904325161ed43db881124320d141778039099a037400b80bd20e201ac03690430a1a40dc19990491d66489a286c31d050e0aac16986950d561b9a139c06d00d23f0409381491e7a01ac924904284b7036426c8039099a01b40358069020606e446b825b1482143406980d5046208cc7e98ffd1fb61354732928b05de3fcc80087b50f6e1eec3df9219240e2044406889304e616642e88153001e04ac16889bf14d51666034806d00d63f4c01280171142124c24b8fcb0a621a54143859906ea0aaa286c4d901b206e4266806d00d601a433f90c11ffa43f4286928a8cff136406c81b9020600e4266806d00d601a426a8e6504da202c3dc87dd00fa3914427928b1fa642e433f90c4909f01b403490f322023f6c33fc8a1024e16e62e881528b0b01b403591e52159143609381b90072112e3da87b70fc6481c46a81530bca0efe2e8861e84b7235c26c80d90372040c07580dd00da01ac0348021002e083410a820f04b643047fe8f43205a08c405e8203063a0fc41df92470662426486e9295050e0d2c95743bf804203ac10183f100d201b47fe806b218243f475c928b05de4adc3da9137105650349ec90dc84b7036410a820d09b206e4081806d01ba01ac034805d002e135474183bf1fa63bcc7f980bf017a152418e8a411ff63f6c75c80990ab24a2c17787b50f7a22f4420825b06f50efe010820d01d6036426c84d51d06080c10a806d099a03740358017077e3c6c85c90c5017e02f45208549214242fc04c8559089638cc2018e4520f642d41a39224889729043e58338877f08c406c8127041a008426c84d51d06083c10a81b9020600e4036805d0b0a29047948eb925160bbc46892b70f6a1edc1df83b91e6e1f8ca0688d51e42025c4278e23117a16e4286867f0895161626c80d91482161475c80dd002e02fc0758021040a080c1f884d500da152431d91410cd615744868e8a8b0b3ae407580210462080c1f881b9020601b475d8e8b0b0616145334ebb812e026486d90fb08060bbc95b91349d7301b4010834506a20d2c877940d21993a2e06e8017017a0c7411881270372040c01c806d00ba22f43e792290f6a48f403e928b1c8a0b04719927521993a0e107820d0372040c03680dd00d601a402e80171e0a406c7d99029017e08c42a4902b148202642ac901f25160d1491049539cca254a73ace65125539ae93d928a9c8b3e9c03690a305da4212703c0ed01ba0e0226cc06700da01a471a80d91d3613647ff8e570462049c0d9818f245e202c26694771d72042c732826d041a08547228e069ccb19ac10c4e458216019c03680691c6a08c409381b3031e1fac42091a300d639d406e805d002e02f418e8e451d063994198858f0b0a3a3448683450fa53916085806700da01a471a8231024e06cc0c7922f10161f9491e806b1cea03ac010809706960a2c91692750b060fc41368203041e3912732c0dd002e02f418e806b00da019c73a8e330662399474682eb068a04241be469b842a1a6a719c0dd002e0ccc05e4e23812e0a2c3cf4809807e1a6e07e80a88bff085440442a7807e03f415344d9899a03bc06e85a909b117be3ae85e289b3019c0368eb901b23a6c2ff80691c6a077c72b869b0cd617bc2f28149099a187c53584d908c2388c533858b1466178c3ac875d0b7e1bc4077806d00d600948e1852f0dde220e39a86e28d3701b403385e501b2052426680ef01d63aec10c86690c3e29ac2df87690bc6118426cc77f110613622ffc5e51f090a86312817f8b7a178a06cc0ef01ba13342d4817f01b201b403382a11d363a642678e9e854303640bf869b05421924266806d00d207642ff4e2580da019c72a8e5b099e395a711c06d00ce3af475a84cf1d8d38862678e789c3f382c2678e049c233a2c2678e8e8dc301a40338e33099e38da34dc0671c3e38920bfc8d70dc2135434d80d9099a01b48918fa102fe4532409c3bb11a117fe31385ff0c491b8634d80d9054201b488c8f9711ae01b489f81d900d23fcc84885910cd606dc495469b8d36134c26880d9099a01a4370909d036e51dc7fb46e1899a01b47d1469b89a6036426680ef01ba01b478a84cd01b21344269869b03b21b8234dc4cd01b2134426980ef01ba16a47cd80d909a2134c07780dd099a0a8470885ed0b52451c32489270d3601b403487790c2a177440993c7126d384607780dd00d216a47fb481383b2188c49283a723121de42eb85ad0ec51b86a3b8f9a8bff17747c6412f81de03742d140d9899a03bc06e8025002e036409784930bc2) (ReplayFast.packedGroup 6 0x127e03580671d260d1473e43bf8fca128c3e742cb84b6112c24f8067148238441a284d903be3894084823103620364093805d05960efc7328271120616421dfc49f068a077c7128109046206c409380eb00ce00841df88c707761fac91788591016107413583f1041a083c1018e46877f019c7588045087e077c712849f03623aac118812700ce0174481859104d624443f08e851c461f3a165c0670896290412d8e1109b2077c7128431059615a42ad85671d9216e475542cb80ce112c520825b1c2213640ef8e2508620b2c70f849f068a042411881b101b203ac06e805d0042005c1df84cf1cca3a9c701826d041a083c05e8e43063a080ca0683f11d020a2c710d2751066507a701c231024e019c02e880b0b2248bc04b809511be3a0472188cd876a4f0a1dfc1df1c4a10c424f8345021208c40d88127099a019c02e8eb11d5610fc02288cd0f9e388c74283bf1223019c010820d041e503472348cd92220de447f43bf824e48b445e85e50fb20efa165c25b0896127c0338a411c220d1426c81df1c4a042411881b101b2049c02e8093007e08542c8826d04d639942188eb11d5610fc3f088bd05961f6423281528fc3019c2b485671d9216e63cb8ec48b23202c403922f117a128e251818e89434694259449f80d6019c7108e728897235c22543bf877e054a225c25b09a6134406c803909b2077c0d884cd00d61644081844b0942432c85d849f00fa29043e5907c893f134c268806b217600e409384cd01de03ac3da87b70fc621a4903867f11aa16e486485e5093e128c29885490cd2431c314850e8943040c26884d300ba1f842508e03119a290487a4e03a52a380a466c05d0fc213342698039024e1ed43db87e3240e23542dc849f0a922904882908701325062250c05d0fc2134c2509109066a381a3f0c2310206049c94582ef068a1ed43dc87e32432235425384a327411286118810309a2134c093805d0942290487a928b05de0d143da87b911fe490c3f184a311a9128608184cd09a600e4093805d004a005c72286a10fb21f7c52084950fc61eec2a4807d2516441404c84a08897133426884d30072049c035844b0fc23cfc78e8f4b1c8a1f7c3dd8a4125163caa3f0c4d309a2049c266806b0fc2432c46690ba8fc3085404981030072049c02e87e100fa4bfc250c231020600e409388df11aa0b14160849f0946484a225c1270896040c269806b1e3a3c5c17692950f6a1f8c90c867f11aa231c7a484a71e7251943cb8f4c8897040c26684d30072049c10a84a11c56112c03e4e2b948241f2250c10309a600e4093805d09421f849458e039482421a3f0c2150072049c93f44a1812612822c8c4cd09a2134c01c812700da01ac02e8591208a41d43f08f13012603ec466903909430a1c2509295093e4f7a466c0fb0072009400b80230d42391424a82bd0fba14c418e87c511991f86035904500721f8481c8e450fbe29043dd928b20a11f8603590450072017417682870fc21524520907320a2026422193df2515128614382ed012603ec94a87b50fc64864a0c818f0942034c169495b8b9e1d8a483c8bb10c9136626c80d9029252da2d9c1b12121136612d80d9099a01a4033801700461364718812711ae3a7c267855b295e3a642d9823f0bda38cc7448907007e010c701902f1cc5241e7158531120e019c26c84cd01b201a4718812711ae3a7c12d855b099e3a642d9823f0bda38cc7448e390fca481c3e1895b295e01ac73780ed01ba017474188a11cc60a1c3cf84431d3a15247018101251202aa741c06700d238c40938e8a9c57019c26c84cd01b201a4718812711ae3a7c12d84cf1d3238e43f2920712b652bc0128017092612542e886a11cc6010c71549079c721f9490384d900ce096c46b8e9f099e3a6406c80691c62049c26680930002241c70185310b7138ce03380691c6201ac7378025002e0d14086922d2966241c29884928b671364033825b11ae3a7c2678e99295e01ac737806d00d23a842d98e3313820f843cb87951d4a0f9c357875f0dc6297a719c0671d4201a4718806b1cde01b41dd8e331d2d38e626c806704b6235c74f84cf1d3252bc06c80691c62049c0358e6f00da231c74b867f1d4216cc719c7970f2a3a943578a5f1c721b8a4adc4d900ce235c74f80d900d205240f18e751ca10b2e01f8093024e08c434d80fd0f8a1f0491787a1117a0b2c0c64817a45e063a26cc4d90206041407d825b09a6133452090e91e4e38cc82647e181ba009400b8495018216e434a831d0fc2205c15544d984b6134c266806d00d6136446b8ebf215e44bc94a87cb211916162a285a28a970cbc1c044d984b6134c06c8039099a03bc07680dd00da01ac034805d00461ed43db88690f8613647a290b31fda44bc09385a30a6215142a5912b1e6a158422185110156388c379831d062a435a26cc7b709b2161446b895b01b2096c26980691fd2049c26692070f8600e401280171d06124c745c5d11c5738ac0a94e838a62152479980a91c570834141495b81b2096c26980691fd2049c03590af0f6e481c3da8039099a44a404c844328323914846458591ae019c06c814900d2078c47d87b50fc61edc12d84d3007201ac02e905d1fd242bc46f8231024e063c24f84a30b0a1e7a33fc23f0bda063a2c2c2cb1179136612d84d109a6))) (q (ReplayFast.packedGroup 6 0x18446f4e7f82322372526c24f1499127e35e849e93471c844d14e7b82d2438a73cc047287539de12793769ceb1bfc8e54e7386be459a296c52d0a5616fc22785e284f7072c13d4e718d5e3832735c1fd0c8539960fe86410ec2102a72cc57b0bfa4e72729c58d0cd91ebe3d791649c8f0a441704e4587360f8a721d3ab22b139061ac82e690f321e4000800d270538fe1e482e49c730a441724e37917a00342554e338d061a92715c1051c19389e3b083e69c4b483403f4e1f872a101a70ec43f095d385e18f92789c2315e41b187010e813836a55946e9c170a2ca214e078cc22a0a6c4ce031c0e1c6438b8d889c0f380c6f6871d1b21380e38787130e22362a700cc4f0e3636ba139c4d304e537fe3bd86810db137f608c83869bf7102c19791b48dc33d0475a80370dc129360a2945093b30a1c1a882d09383043c9bf4997865e1a844a9c293057924ae2df86409223093c53f48d78ec6114c450c68d0065213e22693128a1f1104299850e902b1b04a2e48098236140404447c385324712370c0fb27d201f22ffc1172689168e347851d0e09164e08e82808b2300e4082807c89b7028403483df07b247d43b1845d006513661868338893f1d5c3ae91f508970d6417143fb809a13ec04442ab82324d12138c08f011a038c12dc01f0985036633a930e80871abca31401580d2019c00a84d904b6010c06c8fff1c59036626680ef01ba16a426980691ffe3f0a021c069002a096c06c84cd00d60fec01c84d3037209c4298804328ee3f5477b8a410d3639ac7ee404384e2133407780dd0b5206e408184d300d201ac02e80431faa152452090031fba02642b0834525161ed445e8233046a3fbc3c7900484e313340dc810309a600e403480ef01ba01ac01280170b46010c7ea9007092a1a543508a411f9a3f741768287252a1edc3e1881104e20aac96e8ef687f7019c00a806911ae38dc7328a411c5e1d145334271842a213a10cc3930761010e03486e109a2134c7fb40158086005406c84cd0c4a189c0a4817e8087005406c8461008608640d989372126005406c8219036608c409384cd0072189431385e50ba2063c3f2920702ad086606c801500860fec10c82710b56434a1fdcfff09b10b2e2d885d284e319c44954219899a03bc06e8067036a20220a9c77328f9010e00a80d9008606cc73a412f850e389a021c25b09a6133400a80d9024e13640a48067025e3ffca448dfd148218943138e4f0ba2010c51086f08087019c0358e4d01ba009400b8495018202fc34a86a1063a08347258043050e0bac15588150fbe0562097c25b09b20054097815309123ffc2698e1d2911054e12d84d909a63ffc00b84cd004a1254051806729121a845208e4b067e393c19489a10b12265a097c4cd0c4d005612d80d909b2112c09781530ab616040ef806b00ce00542c98e4d1cee399404c8219148239b210cc06700d6077c72682310362049c0108219031e48b491783471c2e202c738826d041a083ca068e408433019c03581df1c9a06c42f68e7b04320d1c1a48e710f2e39fa10cc231024e01ac033805d0b2209c4218878f1ce1005612d80d909b2112c165812f02a6156c0ef81b1024e017410c85e50c320054118810b1cca063c4868a6b245e295c916880b068a273c1384015899a156c093806700ba3964a448099088622845208e4b1c9e010c143810d068a0054916887f047e08f4a0b8e5d2976394a10cc25b01b21364225812f02a60fec24f82190b1e17b4528449f8596133426c81df0896096ca44861f0bb6293453584a70be217a43bf8a5f0ee6136a1fdc0d904b61364225812f02a613347328a4d094e17c42f4861f0bfe096c06c84d908960b2c09781531cca29ac3bf88f110ce239c42685db14be243408582310ab606c4093805d07f6127c3d287451221127e535877f00ce0d141a9849f1d2a1afc26d43fb81b2096c26c844b025e054c7328a33121a077c0d88127029201741b689110ee60fec4a993bb1c0d0fee1a58351041e0fec4ec948713820b144bd4911821608c42ad8591245209c41dd8432901316a472d415391ae054a1dfc6290cd1054e0ef80671cb6054c5208e8e82a708c40338ec10ac202640358e790362049c02e8109068a128c91485ed07763b143c78eaa825f0b2c22584d903be06c406c812704b6052426680ef01ba01ac0338025002e04bc1df84930a52174430c88091cf2396c1188a411d1e054c1a281091c1602fc112863b1d8a159c2f694b29013096c4048a33146217b410c48098b1217fe2c58a6682a700fc31481271cb608c410a81530fb21f8c3f8867f03de3b1431d8e46877f29041658549099a04bc22584d903be019c1df80931c1637f4732890c877f0b2c2a48531099a04bc22584d903be06c412d80d9029203ac03380210bfe396c7278dfd0ab6522408683bf047e08dc72e8e3f0c7608ac10243bf807e019c0358e4d068a049c266805d077e1f9c90383291c8a392a2ffc2cb0a9214c4266812f089613640ef81b101b2049c12d80eb00d6019c02e8021046217fc7058dff1c02156c0858e65068a128c2c885ed04da38341068dfb0fc318ec10245ff8462112c0d880d9024e096c035806700ba00fc10a80fd101217fc3e18e65077e39e41a28e8e825f151409745b98c2a187a251c231021248b2165c8d70595) (q (ReplayFast.packedGroup 6 0x4eaa637cc6f0e1e1c543888c70a82b19ac8894c7b86f231ea33cc6790ede1c949c5c2c90d69227e44f85f4a6ef15dc334536d8af24264297459f8b3a167a44bc89727414c3e2298494a5c34d5c265526586c60c527a0c03124c9370e1b39268950b2a140fe8395236a46741d88169238a0fba542cf411c02317ca0a8a8518ab379438d8c68950b37b4a0a8c5513561c6c5424c558b6250546c8839525c24ddc9c5936d236a0acc0f2930f275a50146e1871b18a950567a08e0118be5054910536d872a0ec4353814926d950566c8839525c24ddc6f6870f0e2a26bc614938b282a387c8da840f076250e40b48aaaa82b26bc2d8839503ca07e49d6941518ad50661f783aea82b50148b583b104423ff29d6c7692759502e1b8915692a3171c8b548a792a2229aa02c5c7205947e628391f8a7f7171c3b153efa40e21da9f4c17305760ec244bc8a7112e0b2a8e4c5b70c9647229edcf610d454ee60ef93b8a6db11849b653d98aee14aa9e9c5810c9219b2831c68120c54f061b382e08f371e6c436846ca0c712f483153ab84ce10ea9d4d3a90e421c4c62753a99ae61c5461b53a18b6218ba9ccc22504520444060538f8d024f4a6c1cd830e261c5461e4d839b061c84634538b8d0e1a14987537f8cc24fea700ce010e1e1c5462852dfa5be47aa9bbc01f016e123480f536da78e175a9b5c37108654d6604d80a101b603a4a134921802a2482932c02d0b9e49929a8d2b708094b8604e802921f54b7608f91eca3b30d441dd81b5020a4b827a0cf41091e11ec244839502ee0ebc95783b105664b747ff930ea38705ac8ec874904513d061ca8177075e178c95783b10b82170c2df82b3057646d4019919b1e820fbc82480dd1ffe18742d4822b2386030289ad1350bc54d2e88284072677091c1124409880e102404f92b6a673027404f8408a62b16f4816530fa56e00cc0fc90faa617192c6e252dda55e08ac112874903f2037401952b787420e8c01952af813a4d6293fc281044d49f607a80e307094416112822902220a0280fd01f0aa53d061cd84250eee471420281f5220a0c547a0829ea20b10941cd8405220a03d41b18fcd0c0219a2882c39b084a1ddc88283eaa4f7101473a87629e831d843ae84251e82101293cc44f0a5549961d086870ec54986325931522b136466c887130e2a1c3c6224c5f98be375c38a8c6098bf1c3c38d8c5e9bdb37b438a870f18fd492692487130e2a311a924cc7d0e42364a918c7150e1e3012913c6870d02517a910c70f0e2a31aa8f2c57d0985472e0f28632a38b0e6c2128406a34b0e6c21284049bdb37dc38d8c7c9b2337b46c8872118f537b638c871b1885227e44f88a698df37b438d871718dd37b66f6871f18f5459e02780bca283069c30a513f91e2458289bd2170a0944d60b58624a2571dec892c68d0ec544163e18404a1f7102c2038361062943d66108c1f22b23072877c5890cd943763bc8762a1b716fc02c80550bc531262db8c48a1a71eac3bf50cd873610326dac5af1b6943262f6922ca18f11a42e950c1822202f285fcee30bda3ba285dc12f1dad1d3635486a5091a1d3285cc265087542d63bd83e6a15b18f43b150a38146086a84ec0510185426622d9446a12716b42ea508d80a202fa402c36d067110de402886704ca102c20281e5081e4ebc21b80a306da0cea843c7130e223632842c45d0d2541f61328feea0f717341008640a0c71de436c505188aa15d4295504d802a2852824c45b028a466c297502f91463c1a816c7750ec53e9e07080e31f4d40ae132825f15a540a63bc86e2a03f14bc2b685549e433c845964a9584ca2a52428c8510cdd05d62458174a037104479c4a2f802a28ba4f3c01513cd4056016802f063603d429750058236022a7fecfd30f053fee01691f68b3f167c07b4ff78b8e00ca7f9c36d08753fbe93e877e9fcf09d407b4fd588ba14ba7e6c4251f993f4e47388ef112a22ec9e04fcd8eee1e627e5c7730d021b8a7d9c7730dc53e9e18d80310a5d3e8e23f8ef09f3f0f947cbc24b027a08127c6c2a50d4d3e2623086a69f0b047c2d44f8180ca1f9a7bfd0e9209a19ac8754f7b80660e8c7bcc5c90ec53d5e2e481a313f93d5608692a8916b475445a4f4d829a49827a4c02301da0c6a2d5c5ab0f053d1645d88670ce21d1421d4f4185261a9a240c59f0902155279fd4351e0d3cf61328f39a4ca458215cc48d05721a9a79bc06124613cd6426915c9e571c3c6f84f2986ae0e1a790c261156d251600a8944941b00545064f1d84ca085a78dc76927513c5627e8f149e2f0a641af831a9e2b139436e4f1189ce1b8c3744ef784ca350a779c24304fd3b26387871116b93b1638787111bbd3b0638787111b4d3afe6fb87171bdd29be537870f0e2229d2537ca6f0e2e2a123e3c3470f8d3aee02c936c9d73094c9b5482d847220b275bc10728e90dfe086837e9d6708fc9c74eab869a4e623d4c1070f5109ce2c082729c47018c7114ea78476513a154c03b05513a962b494149d3b0484a024e9386b6502a747c03f27153a2e080933a85fb0d3417e48f9821223e247bc56511ed23d62b088f491d70d3c47548e380ca238a470c1b911c138fe14d8e3e932f01644cb450f8ab2143a2ffc1dd0bfd1f8612787e08d3700fc34d4e8586ba45ea741c36727dd3a0608c933891bf) (ReplayFast.packedGroup 6 0x90c10152a7821a4b328ffc05f254d451e8fa82e492cf027c04d833712cd4436364933ea20754448e350f99c7e132c970803107a60b9240cc11b00ce095440c50f3813e0d7c07b50e78ac2110c25547e1827a1f82854c23f25f9414e0dc81b71ea14136829904f0bda3ee27f5c6830e0d3f1608280809eeb1a249de4f5980d252447e28f75036e3d627e2c1b503723f127f0d1a3031d3e364de89b70c36246a2ddc1270b7617d2750cfeb29263a8274ac1e924ed04c609881270ba929ae083867094cf0e341e04a6389a2451a52fc77500da01a42e286610c2929760da81b31cbd25ee082810308712436486897a94670e548ce83b1142b07641f749f58bda3ada4d0c38d08220f02486c9f5121a2684372904c9343054c486ca67121a03bc0768741002a285438d87190e2e26845198a5d08fe1a0ca56490d80d601b44868fcb13eb556c52e490d94ce27d41bc80dd01da0e1c4868a5f221a298c53586e90dde1d9c34a877f11da23c43d688671d29298e5358a5f14ce0374076838700d627d41bc90a90e4a298c53389f514be1d9c3bf88f110ce23b43d68829002a285406e80ed070e0de4886890d0e2e29743418e9505e613dc7c64e95802a0de4886806d00d2019c02e82c71d2a439c7468fdb220613f47ff84f70e5243f482790f3020e08c40db803d23fd3a5600a910d00d2019c35787471fc23a5438c84f7020e10ec87c81b7087e529a886c06d00d6443488086af214d556e38b8a66aab31b54a6b555787da0eba1bfc34906fd3aae11c8eaaaa1306cca8455558176154a74ec4e71d393a3e07e8e8ea7ff00c49ff549b80c6526a32ac0610ca9554e1d0840494af018c52b522980c248a28eec22f23b94e1e1199386a2430184890523f8d5e505c91f82d6aaa31abc9298042aa1308c4a84554f89aa00f403f5383903e1eec03e800505a53ade0db8eb709a6468c46a801100064e0aa09c0952825553602591e0aa971ebc2ea51b980ae46e40bd554984be228a249c0570925551e08f925a971349c45c448a38b6205342ea88a323d155161ae9408aa8709943375541aa8237dc38c8d92aa831c3c3898d94aa7f0134046553d8e0e39cc371527f813a026c93f553b813602842a9553989364d3c2a65537873a53aaa9ac41108654fee95b803302ba07e42e493faaa67043c06055318d0a11ec351552181be09dca9047c781fe1f1aa97c1b9036638baa96c7f30f6d1b4e369876282cb4adc0b254d5891e5352a95c5bf0b8647da0b2d15f02ca00ca158c68705621a92a94c24323ed549e1cf91f6a92f00cc0fc8408a7f706640a353d58efa4fea83cc2bb20f13d4e1c993d49c373d4c72894971c35235e2de88d6aa4b11ec2e085e2aa471c8438a8cd6a0130a4c8044f798ef23de27fdcffb062549fe06d80e524fd54868fb8226aa170284a8551e782d2479aa8fc255080d54760fc81630451546e06d80e7070154660b181fb045152c60fd94b0a6a717149a9551786ae0d743835515849606a2908c0f12421544e1498318aa230e541d7550f849604f40d3550d849a47daa85c44f0065402607a83129f9340243358fc8aa13049c0c7550786c20c6aa82c6f905fd540e22d8528aa0301a412881411fee06baa7fc3e707c609440d454fda9e62546a758950a9f70d9417154f98af61312a7bc1f3044a09140a354f58bda504aa79c39326a5505628d854c9eff3dfc2189414a93f18fc320852b03f6466a6dad49f1b6a36729a5c1f70c8105960b281f9028e08940e5934aa0f345aca709078a9e31dec1ce8762a10753843b1507982c60eba744c44d29c1398e7448e63210641e2a77c371065953b61f3914f82821d8a765d14f1d96454aa75c77d1ef153a6352875f0d0a1a1c1d894e782c600caa70c397073200caa6ac47b29a90e761ce94e0a9cb0f2c3b154e38c0e53462fd87629d13534474454e1873e00caa6fd0a10bda3f3a85bd0f11d5a0bbc85b54dd9d1a17b471754db9fbe17b488054d9802a25caa6bc36705c5514e0319452a9ab05dc87554b7a96e4412a69c5890ce144561d983b107260fba875cfd707620e5c01950b19fd642c48758ea1222a204c82f54d185e20bac73754cf82ee0eca13ac1f704ea089289ecea321da0bbc859510b8efa17241cf8762a0ef442c89e843120ed53368308ea31fda445c87688132165532e115822904ea47daa64c2b7067d47be3be91eea98f02ec2a8509f82d20eca744d09f21063a2243cc06510f1531602b84930726114aa5dc1a513f904e609c813b0ec552e607180f305013f9e13b8fe6a96f092411254b5844e074c11454b3851620b2a58c5cd0c8152be1ae8386a95b0adc35354a98ef21b6a4c8c015132136ce2d885af1b6552961d89443075934562d885af1a2935362358d4ca94310a40fa84069a9b11a46a64c498b623122a4fc5b10b6e3662a4ec615097a189aa46c7790ec6228634588a0a25744ac019548983fa101aa43c4770bc551f62de85e30c2e51de02c849500620af246bc77911ad51d60bb9418913f16dc44f546f83620fbaa33c83710bd518e2e3868b21b951462e393d4a89f31cc38a8dee936b26d43c14c7d8e3e1c4463e4e21868638829b7c2ef26dd2a165428c6ea88f077c115489f8ee20614325889ea88705a41f7489f913e18baa1dc07b05ed50d605b822aa84f079411253ab86ea))))) (q (q (q (ReplayFast.packedGroup 6 0x46f2b1ec3b52c773b64b1cd3c31da13d0e02c822d046a08cc118822f1dd23b7c7678ed10ae21804034809d027a19a49e587950c720f5c8cc8f42ab970b5c91592190002572a91bd2371dd558de17582ef1dd63b546fc9635246e3b9ab1aceeb2c5a37e4b19d60d1db958c63578569248220742568013008558be0f08edcac5b04341a982ef09a639c293cc54524f158ae2b0855b1dca3b9c0508818ac53151477056278c7646aab12c34500c648ec3ea883b050a0a2c458831d1db21cb41c491c70de60ffc87d55938e5a14c4379852aa883090411c8ee90c763b42786c00100163c329ecc6c11dd54c8e0d79441027e4d723f0c259046208bc7678ed104561f8275dc55b264623244429241111e12b4953843d002610fc2988ebb1dc14c8e1a487430ab61cc275dceeb06921d0c2ad959327b218ec3798ed11d7608e411b8ed51dbe3b3cb128ed70d5e0bac396932305a558961ed9623ac2a3b72b10c00d06921d0c086855b00ca1f5c954885b0e261cbab0fd4231db158761788ed4ac37094497bd2f72c33074476e5615845a585476992e7039204f40d68ed10476585e3008ee8ac2b08bc76881d12a1d494e3cb8eec9e87114c0194e819dd6585426693731dc213bc2808ee31e861abc21f92531d01585608c95dfac22023a740d3731dc2046404b835300c61abc4758569087e0ed40438ed31dba3a040e68edf011e133428084ad2bbe3b9ab09c01f230958460e68edcac1f1abc21f856909654b8e14492e2ac1b07848d64a078d7e281ab05c4e1102902be057822a9afb0eb48f1805502f52cf65618b3d1afa35c4681954919a9582630185f90ec5581e304860d23e9493e081924eac0b0d1c95456038c261d8a7d4d3f71f3514eeb018fa90a763b9ab01c53f0a663b92ab1c34723fd4b3e08392cf2ac558060db8190abff15f4aac86d50062132aaf3c0972bcd57f602c8498aac714ccab14195832a051a847d22d224200442554f1fa11e42cc1768ea295e3102c1268404953b3cb478f8e0e95332a6454e826704c22baa54ecba704be2bc254cca9d1532099454655fb83c213fa7c1cf8b1c520bbc7c155f98286080aafbc4d3099e3ad2afac1192be7078404755f1809a022a8f4c26523d143762de90dcabdf05a495751d38b1a19c23d9c3750f653c8e2d8814d0ba93bf68b091d322b9277e17d80a10136027c04e80a51e463bf428581e913bd276e79789daabdb1224a9d55eb8136027c19d55e98136027c19e55e7869a48a2868c2fb0e4a4342a2dc0a1013e516aaf2c75b0ebe1b6282bd057036e3f8a51ac56114693d969ac847f2a753c261098f089e0b3c147b255e38bc2125aaf0d2410959577e43f95a0a5e7027c04e92f2a58f238c9638ea6ab631dcc34495b0abbb1d6c1d655db89364d3c2a845ef891217bc4e151258ee64492aecc33d067e3d2495e55d7805e172ca97c6452a5e18fa9a8c40906124d42204c03304021022aeac09f01424c7a26cc30d09b2574e19e95d1822602faae7d19d2a220154ade486d8c764632237c86d08dd573600982d2ab971ed403e55c9820e553aae3c29326f557160d3802d05d1570e33e930cab831dec1f554a9a95240a425e86f0ab7f1a2438355bd861a0c4415e538b8ede4e2aaddc6892b731cd438348058822457421982f9100956de22d86370a5d56d609c8032954b1c6c55249118c8a244431f55b3853e0c52ad8c7350db14c1e00e9306ab5f013c06155ad8bfa465aad5c3970759551615b90c2aa6f54dc019551f8afe5512735c51f1cd5429e127951ea12b1dcc39a86daa0ff1714a814a678592299a734d07f212a39a283fd07f05de0bb4844507fa0fe0bc48534e3580be38d2ad3c1052b4d56a65b9837918a1569e084810d1cb538d603080651c6952f627b94bcab4b017c08283430fa54a4eac482f1252554ce3b4864b237d1a6e10a803f01fa029c390869aa8c31104288946108d9011e0239532a15b42b42054efb842a083c77d501d812e025480e4e718ad239c2ad1c0fb01015686119810b0fad567e1b1831aa0271dbc16489a09e1f15bc26447b3a2ba10443d94f039e06084c1078f0e9e073c0c10a90129ecb3d947714f5d9eba3b5a7b2cf7104223d927aecf5d04223d9a78fc2ef1e3d562601d9588ab3b00ec03f559b85de4e0aaccc2e705c60f4c8fa5597853e0c4a9b2c24d08064d92acac7dd02b53e967d584d31f49564e2bb9454ab230a6436182e2ab1f18ac32c558d853e471a949d29306f5562e35e87629f6308cc7d8558985e201f2ac3c03700fd561638d8717185d49e62b69278ab07080c936c01b24d956061c683f8aa5f093c101505384a606b270cd0532a5e38627a1c55f0ad23d0a936c02f09292cbe118926d031913fe08d84fe95272d445498267165d55fe14c835f05c155f6723804b01c2485aabdc359070d55e688282450449545609e9514aaef045c14055758aea11542655573801a004c91d557189ee1bbaaaec56b0e654c361e2955d00c24c32ab7c51f0c8955b609a81aaaad70d9c173556984a206b2ab3c17107655596325866eaac715642cb5561a9c200cc0af83aeaabf1d74320864508ba4f62aaec3c1078a08f40c7555b8aee14a2a49c5190aa55246293863ea6f70164a8551d78cc24dea715d1d70c5d37be1a28e2a9b2737bc38e8d92a5fb0c3c1828a84a59b) (q (ReplayFast.packedGroup 6 0x5ae6b4285e500625ad4b4a8ee2ad6f0a6476c82911daa1794018802900460d3c77696b323223ba42f68ee30daa5ad62be84caad670d3c77683431db65a14b4856b184a206bab21d6431db15abe1a383551db63bb4090857325715ab61f6925ead5755fc76c55538362063411881df1da545d624f855b06b2041c26995532d5600ec8ba555380ca1ed43dc8875095a1aaca1182e305ce3b64016829b07b60f7c3b18edf2cea08b412082391dd23b4431c955323ed5aae26981070ab601941ac964700fe06c4a8a8ed1012a4b5c35586c3095a3bb492081ab07b63b7c1aa8239248506ae170802d03554b5e1ac874f05ce59ac76a51759daa3b741e8925e9033047496b44a186ca046c2ff8ed3046259fc8ba808b10323b8400e8ee9087e0b8c2f686ab09420642b14c6ab12c63b9c1af8ed906b23b6c1b38eed00c20d0407a80e1283e59d445892410e661be47758ee50d923b8c25884b3099a10fc87fd6290b49258e1af8ed9012e0d6476d83671dda01841a0810d0abe1d0c4b143e99dda1d0c2af810d0d560d0407a85e5097a0fa47678061047a5aa476b835f1db243fca0f56a9847a01841dd94952486493440e800f05b15256004800b292946a63a1810d06820d941b08ed71db258d4b1b8ed5223e46a446443e9897e0fa2b53c097051604bca388ed505de4b4c6fc56a586820d641ad8ed71dbe0a2c1dd944d85b21fa4a2656a38e863d52b50ceed0ad215ac2b28ee31dd23b94adf866123555a7e8d08eea96df0cdc18f82f116dd5a7621888bd100e1f5442c83b507a210749788ecf07e23b440db9229249e0494b3c569b846208ccb4ccecf2d2f0f6c76f56958bda4c8e3cb8ee8a29f04fc8a7520b823237e401d81211dce03e406f80d70ab2156c2ae855f1dca3b8c7748eed08aa183c8f29575099a4c8c36a83b52cd63b5c168920b01015a4608c8df9023a3b4c0908ee701f20384b488ed72d2a5a4c171569581f204646fc81211dce047476996911dae0384b4b8ee32d2a0b8ab4bc11d1da604646fc81b70462025c02f81211dce03e42698eb70bda567477487b50f7222f4b3a834f24a63b7ab4ac0f9023237e40908ee7023a3b4cb488ed705360a7401880e32c12132ab49c5590ab615747728ee31dd2581caba5691812e06dc118834b05da4894837855d0abe3b7c9298ee8ad1f06c40db968d834e3b3ab45c343063e4a8493a56898bca17b4b28537d847e08ec11a8ecf1da23b4c9be8ebb1bf15a1eb20915b2d0b1b0c77556138c1e3ba2aa8d66d1dcd4b8e2af8ee6a2e713bc7754fe18de60c6a274c5e5023613a47f08ee30ade4b8caa886ab22e6584c77552e380ce206c40f8811234606440c783bb00064f8476f809d25a609349f38ed501ee3b641ad92e31db55546a3292d31da93f862f284e902360d4c3578fe1282e583c7728ee10ada16127f0c87b10fa468c902818f09eb003c16944e9899a13a427a8ee31dc210fc2b4960f2aa221ec0078fe0ad075a0c2808eeaad07046c045804b1daa0bacb2cd6591db55a0627786c9279e1312b3fc0190142036c7728eeb0116140477384ef2b1e3b8ab3ec067023203dab3dc3f12cf3083410156779da20fc41015675812e0d3492152c1868a0d2c76d92c11db159ce9fa96718ab615642af8ee31dca3bb49ec9574acdf4c4cb36c4e71dd559ae17696699dba0f4476b566783964a129ebc45327ad5996035958900fa3b5401a8291007a00cc2298ee0acc708f4b30cedd07a23b3aac7d5c52b1d596e1168231045e3b3c76881cf0c0204f40d4558f821601942ac80992cb63b6cac8958f248608d4118822f1dd23b3c768813d2cbf073c942565d8e86494ab2dc5032cb357d476e558f8ab2490487385e50216019404c95912cb23ba411a866b0bda1f4c76788af039e5454ac78ed0acb3490487385e52cb208c41178ecf1da25844a8a5659ab22019404c855902161f3c44392412c5e156404c8503235a3b5485d8ee3262e023c77080df01c6133c28790e70c524be285dd3c90d561b2485d559186820d0c1a283491db23b5cac88eecab8b133c770804d099a558eb17808c87f70d142ad8065021a038c2bf85791dd23b9404c85ff1da608d433588bd2486223c9208eeb2ac6133c770962f07f5558e2ad859521ce4fdc2f683fb039e3b3a75dd18b00ca3b6c08682f1007602043da887524323aec76b8345050e58b41688eed076a15fc2bc8ee91dca503c873823f0476179476793cb1da13aee8c58edb021a0bc401d80810f7e224c3de88410f6a21d42ab8ebb0d56595c776857f0af23ba4772809921ce17942f68ecf03965714a8a83db1da23b7c11c9562acaf3b6c178810d06921d0ca11837d2cab0c7c76c4ebb8aae04349558ee50af23bb43a1859b9d76166ab29c11727ea37e48c582f10076591ab28c1af1d9d593e148829b076158ae2b3962b1dd159361238592ac97019c95c92bd1dae3a0476c5649887e3b82b23c107010117fe2ff8eeaa317134c2678df923163b82464c31f05d60df2442d6351dae0a440868885111e232492088b10ad20194269859b1d761aaca11941d1db20d94a0f8edf047a3b3c172962187a23b7275dc4d30ad2233c95584b12c423b943298ebb1dd159167238ed48337066c1f25643aafe59061e68edc89c7110c2208ee31dc2138caf8563f81c60d842a551bd812e) (ReplayFast.packedGroup 6 0x3b4c08580632be637e4269855b24864904b248e0d095a0bb421f8ed51dd61f2c77056498d561bbc77555fb807a3b8232dc66b0cb557ce9b08ecf2c86073cafd5325899e4c929b0d2911dce156c03c8ed7045a4d84769810b2be617b47748255049e3b7c76893e106a20eec04a9229036206dcb03cdf92c8657ee06f808eabe74a4477393611da6156c0858eb71bf2037caceceeb0a0657cc76e5361a5223b9c2ad80791dae17fc1218249048e37e47688ee91dbe041c2f688f2a65f159c9978ee2a68b07340475333abf63b72997c56b0ac63bb4772845510294a4677580f301be5b32946c4e50b51483e9068082a2fb091c1288ed3036e3b3a7f9c29f06351b6e34487010db52a5e18d852f07e24cba401c109020a1f4676985ff1bf1086e1238251049a3b4cb618ece80f301e4b10959c80f3086c06f8eeb22fa01e2250d6411dbd01e6ace80791dda3b3c06f80f10fa23b8c25086ab05c600749b047d181e2593c211c6c905c5086e03c8eed1d9e37e40d58423043501e6b0380df003a5aec03c84231d9d01e614882991db20a6c03c8ed30486091c768840d1dbe0fd499983279db23b5476d8337063e2daa10dced3048e3b7c1248ee904863b4410d96071dda15ac1aa87d1020a483a10dced3048e3b7c1218ed100f203cc07880eb01ca0a6c14882991daa3b6420683f5152e3f9c5748b8d0436200c432832716d63fcc19b44239bf201e408181b708463bb4b03829105323b5476c803b00fa1ed43de87e310824a449468edea52308b412696b927c2063a211cdf9036e040c11696d72d964a440008003007648a476a8349069e5b1476d84231db14a460db80792d96040c116929100fa0024a1052918356017c03c822d02065b2c94c92231da20d541268ede84b703cc06f84ed04b6022a03cc0df01e24d14767929100f25924170801d2cd7584490b5649a68a5982948d3451d9e037c07881b1252237e490b801d2c420b82aacceeb05563b6a948d3451d9e03c40d58eed1dba4a441e88e46a68b03c4b2483b5268a37e403c81ab036e01ec7768ed32522090c1248291283a4f8477495590d563b8c85485ed0ace1fb443f84b0ac93037c07882e1003a0a44b2481b1242e37e40d592911dd9592607882e1006201e4b2496811dd5592607882e72d0a03c4170801d01be01e4045829d05ce140c3b986d8a68b592435580df1dd61b0c3648eed1dc612848bec1b1268912862b480df22fa3b841da85ff1da603c4b358ee70a02128476f96c902124d0c76d566b8ad210fc08584cf2d9212b476f887b049a09548d193e121523ba2b24c0df01e20b8c00e96baac87140c77550f98ad23bb203cc22d01e237e403c941d05c6508c1738ed525223b641da82f12cd63bb404b834f1db63b3c76e83cd268643e47738ed32d26041c12193e1245101e67758df900be08b406f80f10d561b0c36486c71dda3b8c2b480791d9e094412582451dbe3b447698355012a040c9c287cf0faa3b8491e88b10e62590c170957f050a3b6417e831d06e60e1476d564381d6039416e966b07b206849eb8ed480f33bac3618eed0d923b8c2b48df92c9201e477482550492590ab24cdf901be03c417082911daa0bc4b6a5643a1f23b4a03ccee30bda3bb4355822d076a06443f6887f2da612cc03c800d002248a41aa834f2c863b7ab03c0f12b9b5a14171528d9c2e4a32999d3331dd54a4676a82f1251b3bac9998eda835706ac9468ed283573bac0d880f1036e3b3c76e92911dae0f4417381ab05c21b1c2fd91f4a52303cc0d896d71dd606dc76796071dc6040c116805f04a23b7c1aa824b1da20254921881d24824a44ae685e50c4a133427b96490959573675284b300f65732b03c4eb0c0a1892948c6ab0d5e4a44771528dadae3bac02f80f1048a090c12482471d9e3b447748edf2da23b5cb67928d020a041cb038edaa51b0d5404a822d01e61f5c479885b0bca17b43988ee30d564a32b6bc5690ad6157c2b28ee31dd23b9c77284e52b59483e9078edaada306dc769806101be03c4b6881052dab0e1c76d56d38bda12c2b68c2471dbe0d541248ee90ad6090c7688095045a03c43e987d710ae216c77596cf0e621aac1739423076a3aae7558ed8ad9f03cc06f80f122f63b6c3a18ee72d9b13f42d456cb876a5676078964f05c143e67758df902063b7c11680f100be43e41da8e472afe0b9c76a8ed90d921b0c1788ee31dda3b6c2b496750f7256742699607a6863b9a87cceeb1bf2040c76f80f301e25b1476a82f11db63b749998eed06aa5b2477186c905c6508c87c8ed90bca581c04b8ee90ad63cda999c0df0d864ccca11833cad9308b41aa85692d9217b4774824f1da24f8404a9228ad93448479b80972d8f003476c84b30d56508ab62ceeb1bf2040c76f80f10522391ca2c941d1dc61dec3618eed06aa15a43e88ed1049e1e62b61d2811da15b06ac48ed4ad7b55fc04b8ed88fa304b404a822d01e21f42b5bc3b505c1108e92f8423280548963648eea830f0a6476c809705223b5476796b706ca17b47748255050a1aacb5c8eed0ad25af4b608ee5030e3b9c9fa81211da63b6c1789224ad83038c14c829b0d1a4494b5fc7072b6d5af676a8ecf0bda3ba414280290046007407b85710aee3b9c77281871bf25aeeb179216830f110c032803b25561ea443b81870f3d))) (q (ReplayFast.packedGroup 6 0xcbc1f884031daa3b44143862b1d4e1fd43fd87a1116600ec32c8df90cd6086a960c3531dda01e42b992c0aa0b1e4c37f8762a89b22bc32e5411879e0fba9fec5790dfa50429f2c2412c2a0f3c76f53e38a6245da984d30905360a74b04530980624b5e9b084c6a523139c989525b8dd23baa928c3530bda1abca26441f8abe15a42b28ee71dc63b9405088da80df3b4c11883b501f2036c76d836700f201bc0db81231dba0f3476f96af0862107c77588550d861ee4a0e96c0a41f06dc118812500064f84b3c9250a30b08f43dc8061058e59d476c87b5001222f41a88ed72d0a508a8bec23d00c20b1c0db9175093e1ed43dc88750fc658040c685e5001200447e28eed2bfe3b8c2ad88cf2cea1aacb0f449f858e553c770845300fe13342698ee31dd6127c3649609098d45d611e8061058e000400380030076063476a87ed245e1d3c43f86ab119e3b8c36a8eed1f8b157c1aa92429d0b3b7c1198ed3023a3b7c11e8ecf04663b4c03c81c90501136e1778fc480b73b84771843f0ab6019405084cd058e01e42bb8e851dda45f4769805b00ce0464b3e92b9257a0d6c76b8ed91dbe1abc11995e12ce9016e05085771d0a3bb48be8ed31dc63b84266858100f237e428291750d561abc76b874f06b24ae424f8ed500b6508c72082e31db200b4b4896bf09b63b3a8bac43f0ab601941639385095a06c40db887f1dba3b3c300917520a6545476b83cf1da20d4c76f80952b4145f6771855b1dc20b1c03c85ff023a37e495c8ed70d5e4e1485dc1b105013a162bb8ee31dc213342c0807906ba59f42828e8522f63b4a742c0790aee0d74b3e8df90ab60b1c74286ab270a06c40db8ecf00d218049429053003600bc0a086b929e13a1601e843f0ab601941638e110f2e3b6476f809704660d348ff92430f9e1ee4aa781b1036e3b3c96b92851dae04947114e7f858e1604772853b0ab21652712c5e50c52195a6a2c6ab1dd6140c3774b2f86d237f252bc35d24b521c60e5924a8f971be4399434f869e54122c1d57b1dad13a689084aa833b067400f8eeb230a007c73f8edb08aa3b9404c8ee70ab2096e2ff8ed30212596c85d96331da90676a7c819d045b489476b419d8af6130c3078ecf0c121794a7c86ab00f20674773822d058e3bac36091a11dda0d4ca0996a91da24f9476f425582864f8a116c19d1dce157c11642498f2e3b7a0cec57b0986183c0ce822d9dda205477541aba40a382a0cec5ff1da63b3c118968309d101e611680791dae4a4477382c7033a06ac6fc85ff1da60924774825304aa093c7678edf1da24f841a883bb012a096c914858314ae2cba12dc2491dd206ac6fc819d099a1f2c77180f301be06c4044801f261109260d58df9033a13349488ee7058e1f2c77180791dae08b407980df0aba09240d893fd01123b5400f84c50d5621c40979558849306ac6fc819d099a037c12495df1d9d09269488ee70aba06ac6fc85ff1da6067426682c70f963b8c03c8ed701e609241268edf06a20eec12d86ab0992126c2f28ee501323cda124c1ab1bf2067426680791dae09241a2965884933b449488ee70aba06ac6fc819d099a0b1c3e58ee301e6037ca0985e509863b7400f81e1011106ae0ce84cd25223b9c16387cb1dc601e476b80f309aa3b84775933f273a396435586c10bca18147748eed1d9e4cbc0d583532d52504c76f824d1da106769488ee7058e1f2c77180791dae06742af855d0ab23bb47748ee504a60954127824908aa3b3c76f8ed11da60eec6a28df9036e4a048d18eeb0f76582caa78ee09a8b4a44773819d0ab23b942ae8ee90f963b8c27695ac833b06746fc962f033a581a52bc0df01e210c4b6a425b80f23b5c9488ee7058e0d443e58ee32d52179412d4871a5223b9c16387cb1dc601e476b80f3013202540678ee51da21154125824d1d9e3b7cb5485e509da130a0cec19d1da64a4477382c700f23b5c438809500020024768824b049a3b3c76f81b71c4a231a438ceeb0f963b8c4388eed0d8213ac3774871a5223b9c16387cb1dc601e476b8063045a03cc0d5835324861ee4aa7807f1dc2000c22684e10986179491687d18c0a3b3a0ced2911dce0b1c0ce80791dae08b42ff82450486091c6fc8ecf1da24f8476f809506a20eec95d922905de06ac76d8e851dd90b1e083810b0fa1086e2ff8ed2833b1aac3e58ee3043637e48b985ff1da61f2c77192911dce01e476b80f301be1314264849b003e113422b85e51dca153c044809927ee06c40ce8ecf14ae3b7c12682551da2191c774862b1a89086e35587cb1dc64a4477380791dae018c11680f304365924262849b087a11347728ee101324fdc01e924310e211b477586950de1086e03c8ed706a20b3c1638edf22fa483c10d56b99dc25a4e99f8eeaac931f2caf9cee326c313ac77547cba5223b9c03c8ed700c608b42ad93611d9e09441258253048a3b7c7688ee91da60d4404a866b0216490c3e988bd2482215c44795f31bf2134c2ca87cb2c923bb4b4986ab1dd613dc770803d0a7647fc70882c91d555a4e256843f1dd6593e27b8ee0ac934a4477395f31bf2134c03c8ed700c64d8476782451da6042c2ad824b1da2025411682511dbe0d4492187b9248206ac357807f000e12b23e5c0791dae4d8476782511dbe0d44116824b1da202549488ee7048a) (q (ReplayFast.packedGroup 6 0x15ec2ba857d1dd23b94776823b0c561be43eb87f7111a0fc447b84e31bf20bbc76e93351db502260688ed70c26065c76c813d1da205040448ee30af615d42be8ee90c8e3b94776823b0c561be41de8bd881131e4477380d11dae184c0cb8ed90aae018c09e8ed1012a0324044881f9dda15fc2bc8ee91dca08ec31584430fae223437bc6f70a2902261458557027a3b44064801b00861abc41191bd10fe08ec0448ee9088615dc77247918c26065c76c855701c6098c76f80d11dae04f476880c9004e15bc97585711dc63bb477486af047646f2309c079058e3b9c3098df9020619664388ed28c270b1c9998ee6832f098c76f81971dba0f3cb0a41978aae038c0688ed700c604f476880950192006c3e987d524861f5c90e92052482223413d8eed032e15d42b68ee31dce1abc0448013008658dcb6a40898aae038c25688cf099a37e40e78088832f04f476880950192155c0688ed700c61f4c90e87d7111a09ec77692432482038c1318edf024a006c0168ee5077a0c6c1f88ea71dd215ec2b88ee31dce1abc22192ab095a37e4266961b032e02221decee51dda155c04a80c900c61f5c446924324821f5445886f3121e0ef43158ee90af615c47718ee70d5e110c39684ad0b1614421dec557005e006c28a8513088611042988ee31dc212542708eea84f7155c092802d0afa15fc2bc8ee31dd23b943158ea708864b02131c0d11dae018c09e8ed1012a04fc0648125005a103c11c8263076e0ef490e86130aae15f42bf85790fae3b8c7748ee5111a18ac753844307ea09ec28a461384c6050409f87fb005e098c30983b7027a3b4404a80c90472034476b8063027e050422387d51066103c016865929d63b6414582fd0e2a20b232cc0630de61e443b186ff0cb1184e13183b7027a3b4404a80c90472034476b8063005e04fc0a084470fae22341de921d081e04940168ee9103e3b943158ea707ea3b64a7586ff0de61d8c28a84431dc6184cb5a481f9da2207c465c6410a5d207e03186f30e021966a598ed8888f111c77485670ac63b8c772850fad6a4ff4b01444787aa3b8c22385611dc90f5630796b4877b098c1db813d1da208e40688ed700c602540a0813f019200bc3e983d51dd20ef42ad85591dc63b94307935d2ae90ef6017813f0282098c09e8ed10472025406480d11dae018c1db87d3004e008403c855701ee0f54774881f081e00b4773929f02363b6c6fc82ef077a3b8c2b08ee5088e1aac88f8ed90e0253aa223c741088b1bf43c8876287ab15742b38ee3077b4d74aa8945c876f0084013807901f20b1c07b85731dcd098e09e8ed10472103c0688ed7027e03240928021004e00b403c8eed076e03e416380f71dce15bc2b8856d1dc63ba477286af0c56098c465888b2aba23d413dc6f329d63b62131c2c71dce15c4774856d1dca18ac065921d115e07bc32c820d04c609ec76943b79dda04f4768823901a23b5c031809501925564ad087d52486481492083d50bca06643028ee30d5e583c75284b31dc213340098447088a48ec16c83bd076e54fc3d38df911ca01ec3bf8ae087ab04f47688095019208e40688ed700c656843eb888d0faa22c4902802f07aa3ba482986af1dc63bacaba84c725223b942708ee70c56143c7705053881e034476b813f027a032401680792aba1bcca758ed91c160ed4a9681ac87ab568401793411dc63b741ea81d120a50f560688ed70d5e018c09e8ed1012a032411c87d5240a103c0a0813f003600b41da83d51c160b6491587631db20a1cb1b94691daa3b6c34195bd2805568609f813d0ad615a42b28ee91dc63b948d89574aab31dccaac552d827a3b4411c840f01a23b5c0318095027e0324092802f005a53ac76c828b07ea54b417e83031dba0c7437c81cd1dca37e498987d3237a487417781f11db618a493e852eaab33bb409e8ed10472103c0688ed700c602540a0813f01920494017802d0ec61a24a758ed905160fd4a9683030df23b9498987d3243a07c431491950f314c4e09f813d005e008401380790aae15ac2af85690a563ba47738ee30b3e46c4989552d812a03240928831247a48743e781f10ad215943148ee323563b92a75c40706350346b1080d08daf1b3c36b8762a58314547f0c3f11fc127d635e8eea8da700b417144a1805e00b474186d50dfa0e7ca7596b481a300b417040c981920d0401682e10192034477683550941195e26995c51bf103460648341005a5732067c6cd0da503260648341024a00bc00d8021004e01e476b835306a20d141a58eed1dbe3b6c76c80cf1d2659f47698df901a20fc495b84031da2195c6fd8ed50f2e1d0477487fb02821734767852f036e3b9494a952d1d4d1fee5038eea8caf3b5c1a88edf06a63bb49918ed706963b641a98eed0e023b9437983511dbe03442018ed107e20d1476d8027019e00847498ed325823b9c06b80d3024a19ac3158ea70ff6223445985150a26195c22193f7043717949ce8ee281a33b5c1a28edb00f2009c1a080cf2cfa37e41a88edf00423a4c76992c11dce0d2c76c83531dda035c064802f005a0c6c37f842f073e53ac3cb95050e6a3ba40a096b51d9e27d477140cf9dae0d4c77685791dca15f477184430afe3ba401092c11dce0d2c76c83451db60d4476f80d701a603440678341024a00b439c83150636) (ReplayFast.packedGroup 6 0x59f407c811d1bf23b4c0db8231031a48a48d1809500021eec768807f0286051427141c986b200b4b5b41ada45e20740c992d11c15065e92680d1876a0b92044c7f910b220cc3fa881d05160eec17e82d106e24bc203bc0c9024a00bc09e813f02823b4404a808901a201dc776835d06d20d8c1b38edb1dbe3b6476b880307ea018c0cb81ad1dc60f54774850f1dca3a9c2b19214835b3b740e8808900ee3bb41b38ed703920d8c76c801b01c20d7476d844724020ed403c81ad011201dc77683671dae0d8c76c828b0192006c070835d1db6111c7758063027a3b441b48edf07ea200c09f840d01a202540a08125005a0c9c25281f10ff2487441987d305fa159c18e8ee9057a184498d44a58036022407080771dda0d9c76b835d1db6111c1b18ed903923b7414580c905a618ac6fc80631006034409e8ed1012a18a428587b70f9e15842ad84a51dca3b9c26d91712bf5142e314808900ee3bb41ae8369027e04f41b1840d1da23b7c76c83f50036038476d83671dae111c1938edd05160324775862b1bf203d4017802d247a21bc17e8303063a1bcc15e852f0d2a1a847728ee10886142c268803d08d918ae0e69216888f0bbcb358df88393022403b8eed06ce3b5c031813d1da20da476f83631db20fd4145835d1db6200c06880f5012a0324092802f1036207491e87f324860c0c0f885610de6111a0cbc0771dda050409f87fa80ef0344044813d1da202540a0813f0192065c76d835706b23b6476b862b00ee3a046fc8eeb0392467c77141c99dae018c03c85690f9e0b1c08186591dcd01de315881b0112065c76d83591dae018c09e8ed106b63b7c1ab8ed907ea0a2c09f840d01a2025406495a10f9e191c77186af00863a0476e8df9020601dc76981c91565191e04481971db604f41ad813f0e4603d401784cb23624e92315c13d1da202240cb8edb06b63b7c1ab8ed907ea0d6476b828b01a203d40648125005e48f43f9830303e21bcc37c84478c5214bc7724197832e3b5c016813f02823bac76e83d105ca1b1cac541978112038400d819705de58dc6fc8ee311ba3baa0cbc80301a2022407a813d1da2025401781971dd215ac2238df90c263b8c31586ab22e61312315c6131dc6200c070812f1daa45cc969461390061abc0978ed52c6a48dc773444781a2018c09e8ed1012a032492192410faa481403c84471dc61abc021922b002600141da84b3244617940d881ac888f034409e8ed1012a032404480f5028204fc017844709c71334b4f4447a57647fc355803d2d71065e01781970abe15a47738ee30c1e59ba0cbc06310060344044813d1da202540a0813f019200bc00d87d5108248140cb8edf088e37e42ff8ed311f21d0c7758ee72c5e2022223c0d1027a3b4404a80c9011203d40178079088e3b8c357922b076a4bda223c60f0996130c3558263899a4aea0cbc0f506c23b641458043032e3b8a068c08901ea038409e8ed1028204fc064802f0042009c063823b045e08e47748ed31dbe46442ff8e9306ca3bb46fc8edb1dae0bbc0cb8ee31ce258b426685a91dcd022609e8ed1028204fc017808909c63b8c068823b1dd2065e307862a81a3009c0108079011203dc3098ed327ea111c77688191db61d0c2af819701f2098c76f80d11dae04f476880950c8e5892309c4e31dc6184c77284471dda034401786f70ad6157cad093131dd23b9c344860f2522425237bc13d1da208bc32386131dca111c7768197004e008403c808901ee03e40688ed700c602540648125005e00b43e987d5243a22c48de87331db21bcc54b464789c63b8c3098ee50d561814aba44e38c263b942238eed032e009c0108079011203dc07c82631dbe034476b8063027a3b4404a8141019200bc35785690c8e3b4c11787d509c622c4465865d8de61cca309c4471dda065c013802100f2022407b80f904c63b7c0688ed700c604f476880950192049401685650c263b8c35786471da608bc3e987d509c646f490e88b11dd23b647538fe10e65191e07c85ff27ea462c7388df88c2702240a0813f005e184c315c4cb0ee61d8c35d8eea8c27111c7768565004e008403c808901ee03e40688ed700c604f47688095027e03242f291b11dd208ec315944d0fa5138e04a922b076a586a223c197004e008403c808901ee03e41318edf01a23b5c031813d1da202540a0813f01920494017802d0f261e5c3b18ee90476138c77285630c561f4c3eb921d115e2234753865d07e21794223831b1db246f43558740888f1bcc34485152d6a110c77141978112050409f802f1dd6065c77184eb2341065e013802100f2022407b80f904c63b7c0688ed700c604f476880950192049401781971dda1abcb1b85691db659f474981211bf23b4c773822f1dba1f4c3ea87a9266a48744588ee507e207c431487330de614ba0cbc0891dd6098c76f81971db204fc0a08a072a0a1d020cbc02f027a04fc0a08089004e008403c80f701a23b5c7758a07088e03e41318edf00c63b4404a80c90f261d8c3cb8ee904761f5c44681971dca138e37e88ca877b0f3c76e4197888618ac37b408984c63b7c0688ed700c604f47688095027e03242ab8613032e3b6404483bd1dc6207cb1b8edb1dba102c99a43bd8112034476b8613032e3b64145855701c6098c76f8063027a3b4404a80c9024a)))) (q (q (ReplayFast.packedGroup 6 0xeec2b8856d1dbe3ba477292a1258d010e0ce8ee30ad2016c76b86af00ee3b3c11b809500c203243ea87d7240a21fc22584a51db658dc30980431bf2004c00284b3030a488a252c0771d9e016c76b844b07763b7c0ce8ee30ad208dc064809500c21f5c43f87d511621f3c3f982630d5e04940178079085e0fc439981f10de618a46fe8df9070e4d0c0718ee70a5e4aac772444b833a3b8c2b480771d9e08dc064809500c21f5c43f87d5240a016c76b86af024a48a491582d92c6e004c1438edb095a3b54266807b22fe37e2131c19d1dc615a402d8ed70d5e01dc0f28ecf046e025403080c9024a0ed41cf81470b5a03443ea87d724524934915920510fe17c4b1b82d900260a1c14684ad104a50ea068c19d1dc601dc76781250042009c03c80f9058e03dc77385710ada3ba47598ee480b700b402d80d11006112c76d40d180b6098c01684a506be0d941ac8ed91dbe3b6c0688446894b016c3694263833a3b8c03b8ecf0042009c01680790aae15a42b3855b1dda3ba477383672a8e4a7c17480f7023601bc6fc405b805a016c1b2822dac820b8202dc05b058e200c7738edb06b24d0a02dc6ab1dbe3bac35e86c3045a06747718eed0ad201dc7678237012a01840648125005e006c0108027005a01e43ea87d72452493442c887f036217942f68ee904c6129476d929f24c60aac77394f11bf2457c95586231dca13dc02d44a580ee3b3c3558edf1dd61b0c77686bd045a01840ce8ee30ad208dc06480950faa22c42238ed903da0fc432e8f1683db01dc7678095046e04940649229036201843e787f3270e07b4769820d04f9111e03b8ecf012a08dc09280c9245206c403087cf0fe64cb41fa820d270e09f4769426386be3aaa116c19d1dc63bb42b480771d9e08dc04a806101920494017802d076a072476d880305c255fc3e787d501ea3b643f988b107ea07c431487070a5e1f2c77241ad8286051436b419d845a37e425286ab035a0ed403b8ecf019200bc0108027088e3b5c1dd8edf033a031c11f8231046e06047748ed31da215ec0a1814527863a4c76c8edb05160bbc16992190f6a138c041419d80ee3b3c0d684471dae0eec76f822d1bf2067425286ab076a0184064802f0036008401380790c8e098c76d88db1dce10bc1638773256e1b141768eeb1daa1aec36087631dda051476880950faa22c439986f31bf51b1601780270042006c03b8ecf035a0eec76f80c9094a1aac0ce822d1bf2191c1da807904c63b6c21792b711b63b9c16391bd1db24f0c7688147012a172491d92bb050e133476a963f0985098e25286c50d961b442be80c910060674355822d1bf20bbc8de8ed900ee3b3c0d683bb1dbe191c1da802f00360084013802d00f210bc9e18f7b1da2130c04a82628d8b0324401819d094a1aac1168df905de46f476c80771d9e06b41dd8edf0c8e0ed47768eeb0d8a589404a96388d8b129436286bb1dda06b41da802f00360084013802d00f21d0c77392911ef610ba323c35b06c23b6c76c880305de46f2223d225094908b68b9801b2ac5067600d822d1bf2191c76f84470339191e1168df901aa129435581ad076a01dc767802f005a0eec76b86d52afe0b84b50896322de3b9a0cec22d1bf2155c252802f0042009c03c819d01ee4f9c1b496a11dda45bc971419da2e6046c0ce8ee70aba3ba2223c1b109da0232116c557094a06b41da80771d9e00bc00d8021004e00b403c8447045a06dcb6b8ed31dda3a0c36886cb1dae0eec76f836901ee10bc7bd9672888f12940d680771d9e3bac36486c11dae3bb41dd82ef0abe3b7c76d93811dcd08b622380cb01aa155c25286ab00ee3b3c0648125005e020c26684c30bca063c8d193830459111e2ab81ad00ee3b3c3238ee70ab2157c2ae8ee51dda3ba42238ed70cb30eec1244647805e155c09280d500ee3b3c3da87e3031e1794b3684c28c573b7c9f38ed88c2301dc7678021004e01e499581211dbe4ae41dd8ed68b2f00f416392cf0b2e3b942989444894b00bc2529361098912960d683b500ee3b3c06481250aae15ec2ba856f1dd23b94773823f01320b1c76e84a50a1f51bc91644a58ade3b9c16380771d9e01842ab857b1dd208fc06485751dca026445e87b5035a00bc2f28185098e137c2768ee12a9e37e20d6c0771d9e0324092802f035a155c2bd85750ade3ba47728ee7047e0264163924d0bca4b5c0d6857b1dd201dc7678557047e15bc77382c7024a03242ba8ee5013249342f29229036212ec31241ad80364d842528ee7035a40146fc41ad835a3b6c2528ee7005e4d8426185c90bca131403b8ecf024a01e42fe8ee9047e064c8d1850f0ad706c40db924b1da5143e40186ab00ee3b3c064959b1dae1b5c36a81431dda3b442b59412835b1294773802f26c213142618021004e01e40d6812114ae4af4b5044a5805e4d8426184a50a1717f477444a5858e00bc9b084c50d56130c2e485e500ee3b3c0648125047e15749268095292a3b4476b81430dad12868868eea888f01dc016855f0aba3bb47748e8309420e7cb1395b7028d0c9e1938080881b0bbc26d8327800a0b420d6c0771d9e01840648125005e0c9c1ac835b06ae3b5c76f8ed9047a025c0d69243058e3b9cb3684c3098a1794355943f07ab1fa4705432780ee3b3c0648125005e0084013807901ee) (q (ReplayFast.packedGroup 6 0x3b641f89275063a0e0a02dc12f05de016c76a43d5832e3b5c0218ed1019246f49e18ed8876f1abc92942c383da3b7c0628ee9076e494a0f6c19d1dc601dc76781971dae01840648125077607b41db8eed04c6490c3e792290f7220740d883dd094e12a477582c313b20c9c1ea8ed4858706c40cb8ed700ee3b3c030812500360b0c3cf8071089637e21eec0771d9e0324092922903620184921881d2482065c76b819d1dc648ac16c8013050e3bac2568ed500f60f568d68df8876f07b40cb8ed7018a3ba40218ed1033a3b8c03b8ecf00c2032409280210d5e024492192292456490440e81b12c6e0b6476d8013050e4b6c2568ed51dce134c8d78df88123067477181971dae1abc39180c51dd2010c768802f012e02640488ed91dca15dc31d852f0e063eca0f6c1971dae031477480431da20674771802f01ea07b404b80991db23b941b1863b0a5e3bb438186af1f6602420f6c1ed1db603840cb8ed700ee3b3c03080c9024a006c9219229103a06c41db8eed06c63b6490082ef242e37e21dbc19d1dc60324357963705ad07b60cb8ed7033a3b8c03b8ecf00c203241ae83571dda3b6435780972406382a0cbc1ed032e0314774835f1db20d9c776809701920d6476d880300ee3b3c03083651dbe08f43eb888d05d203d403c92f92c51065e0628ee903da0d7c76c83671dda025c06483591db6200c03b8ecf00c20d9476f823d0fae223417480f5024a00b403c92f9032d0ba60218ed1033a3b8c314863b11ea3b9213dc23d049107b60218ed1028a00bc00d8021004e00b417082e313ea53c20e4c57710d90346010802700f203e416380f70ae23b9a062c02d018a3b5c0e483652d6e031476b81c906ca01dc767823f033a3b8c2f680431da205140a180c9024a00b485487ed10fe034492680970132003476c8ee50966100c3558f1705d21c0c1ee876281a300b406841c9818a3b5c0168edf039207b44018edb06b2034606886ab05c507b676f81ed033a3b8c09280771d9e072485487ed10fe48bc0628ed7047e17b40218ed102860184064802d249a59d40068ed909660d7c35582e90eee0f920f6c19d1dc6049403b8ecf039242a43f6887f245e031476b823f0bda018406481ed249a59d4b6341ed80863b440a288031db60d64acc86ab01a107260628ed703923b6c40183b500ee3b3c11f819d1dc617b401682e52c520b82062c0771d9e07b41dd80c51dbd07b60f68edb033a3b8c13d8eed0d5e0f5403b8ecf047e17b4064812501a2525492640c5818a3b4c0f68edb033a3b8c13d8eed0d5e0f540218ed100ee3b3c0648125076a3b749e18ed9012e0edc0818dfd1bf10ede11f85ed0a1d03160f68edb033a3b8c13d8eed0d5e0f5403b8ecf047e17b40218ed1019201e41db8097018a525476c96a9076a3b7c201842e876f07b476d819d1dc609ec77686af076e0f560ce8ee300ee3b3c092835706b63b6476f83bb07aa42a21dbc0771d9e0edc16380d11dce0eec9c08ede876f067477181ed1db601dc767823f0bda03240928079245a06c42c9427b83da3b6c03b8ecf047e067477185ed00863b44064812500f20d741db8263245a493413d81b1076a0eec7698edf023a10bc0fc827884c7010c768802f005a025c04c8ed904c63b9213dc1ed1db60d741db80771d9e08fc0ce8ee30bda0324092922d249a06dc1dd8df9165e3b7a0f6c0771d9e08fc0ce8ee30bda0324092801b100607b46fc85ff1da6111c776827b245a12960d8844bac86023213dc02d012e026476c8ee504f61c04acf4447900601dc767823f033a3b8c2f680c9077f1abcb1b808884f7010c768819d1dc601dc767812507e2100c76f83bb215249ac20e41ed900601dc767823f033a3b8c2f680431da20324017802d05de02243578eed03da025c04c8ed91dca0d8c131c5790e020c6c100852e83db01dc76780c9047e3b740ce8ee30bda0494916924d03621662044d3a32ae612ca021c0430111016e6fc960d1dd5010e0218eed00b63b5c03b8ecf046e02540ce8ee301920494010802700f20d741db81ed01ee59f408e81211bf23b4c77381b70ab653d491486591dd107b60218eed00ee3b3c11b8095033a3b8c03080c90aae15e42bf85730fae3b947748ee710fe110c2f686570955022603b8ecf00b63b5c04483bb1dbe010c3c68eec81133b6c044805b1dae067477180771d9e0084013807903da3b7c13185570ab658ac07b93f51bf2234476942639db607b476f880300863bb403b8ecf046e02540ce8ee301920494b4a924c83db022440180431dda016c76b80771d9e08dc04a819d1dc60184064802d00f2098c3e788f3088e07b43f988870bca17b476c83f11dd209ec18d86f30e023b9422183bf0a29098e0ce8ee300ee3b3c010802700f2155c2ad80f71dce046c9fa8df910263b4a044c80300863bb402d8ed700ee3b3c11b819d1dc60324092802f01ea0da41b18edf1db20eec1fa8089088e07c42b086291dca1cec297404380b63b5c03b8ecf046e02540ce8ee301921abc2b4804304c63b6c4018613089637e41dd86471dbd098e02180f5033a3b8c02d8ed70d5e01dc7678237024a01e41ab835b1db23b7c14596a507ea0eec92885e511d63ba440d87f3077e07c2021c19d1dc6016c76b86af00ee3b3c0928021004e01e4131804301f20b1c06880f71dce) (ReplayFast.packedGroup 6 0x7b67718743069217fc769855b058e07b476b96350d5e3b54a328823103a216c41f872d06fa23e446486f3063a3b7c76c831707fe0ec20f6ceeb0a0607b441f92412c5e0c9e2ad808f262e02340708ee1003a133c21f82e30d5612b20f6c7430bfe3b4c47c8edf1dba0f340f083ee825f3b8c0718ed7025e3b541ef8eed2c5a56746fc412f868a0194163855701c6010c03c96351dda15e42bf8ee51dd202642218657025e1f5445e9243240a1ed49208eeb09565a241da832726c637e2097c04300f208d411f8ed31d9e17fc0978df921ce21f443f92050f7e020c19381b103d90f7e1a2836d0af23b942bf8ee90cae0264163855701ea01e41fd8df900763aec8ff83d5846a3b4a1dbc36d1dda15e4772857f1dd2195c2218099050a01941638557008601e415f829105323b5476c8343063e0edc3ea92431c4220cc92093d1095612b437d96890bd6179c2f6886b1d9e0fccb4b43b781ea01e49be834d847e0904b4c42e9858e0d941af83671dbe3b64776823d012e3f12116d361279100a676e82e91db60d641a6809705865a6c08183b500d601e41e8822d1d9e3b9c0148f372bce4f8404e92db11b642fa014c12106b201e42ab841f257200a477642e9869a0be404b82c32d36040c1da806b00be010c03c836d05d20bc476e8eeb1daa0f44b4e82911d9e155c1db844500fe0f54770805907bd11162ab806b008600d401e8ee107bf542c8868ee50ac23b8a1dbc4310f6a0edc42983dd87e210721eac4cd09a24cbc7718ee90d924f221dbc04300f21ed43dd8853101a4bc492796791da10ba6161969b076a3b6c401804300f2590476f8431076e0ba476e83d107a60f247679665241e50821dbcedf1db2027476890cd07ea25ba174c2c32d360ed4401804307e20e6c20e885510b21ee491c966507be3b3a161c1b72cc1098e1318e4084f73ae47744263823a3b4c0908ee704933b74116c3b507a20f341e983c91d9e45f476f41ed876a069a0d5c2ef068a200c02f86ab1e1a22f42af8eeb0d823bb20cec6830d4d065e01d8349100639c40408ed70f6a01ac415807906924f447388ed921e63b5a048c1d10352069c2fd860729c901be0ce811b1bf2065c76d8eeb1dba06ac0378ed705de0d147698803008601e40f686ab0d821ae435f8ee309fa1bc40488e0d09a23b843508ed5050e0b4c90c87b52b1206c40db968f1d9e0f2ca6881a88123010c0488ee900b64d3476741eda6be3baa037c0e10d860b9c1e8806f1d9d06760ce8eea8357047c0cec5732d99065e1ae9342825f010c03c85e501a3072c0d440cb86b208b2064c6c926120b8a063d1f71da1031611a940e8123159c77184e7265d01de0908a5680b73b4c6fc805b00ee290476d405b805201e402d835d253d00a60218029003200ac0508ee51dd6158477186c109ce517a03bc06b00ee3b5a02dced31bf23b6c02d855700f203dc03b8ed70f2e01bc76f84311bf2016c0db80cb01ae391c7758ed50d864a4c8ad965480ef204c124405b86ce0da476b88131dbd010e017819d1dc6010c7688143028a016c2ab85690ace15847768ee91dca18ec222852e80b7010c76880771d9e03240928021004e01e40628ee900b602440638eed04c615fc07b80d11dce4fd496d811b1da63b6c6fc81b709450346068812f1da503460ce8ee32316031c77680c51dd2065c2ff8df900ee3b3c064806100b60244068826304f64c0a0cbc0c71dda065c76b80c51dd20084013812f1da617fca8f8df905de3b6a097c091018e3bb413180c51dd2034402d819d1dc601dc76780c9024a006c1188eb7245a12946fc40c7818a3ba404880d100b6010c768819d1dc601dc76780c9024a006c010802700f2031c76d92db1dce04bc76982311d6e37e4b3e81190aee485c77281b1013248b2097c091018e45ec76d40c7833a3b8c0cb8ed70d5e0314774809101a2016c03b8ecf019200840139637011208c476985ff272237e4b168ee68123016c0cb8ed7033a3b8c03b8ecf01920244063812f1dda1abcb548edf06b60d8476d8ed92c6e46a488f8ee7104621fca0b960f1dca45c477040c781ea016c0cb8ed7018a3ba40ce8ee300ee3b3c09280c7058e200c7738edb0c220d741ab81931dda3b643f586af035504be02d81971dae01dc76780c9024a0da41b18edf1db208f41dd92ca8123016c0cb8ed7018a3ba40218ed100ee3b3c06481250c763b9404c8091025e3bb41b48edf047a4aca097c09100863b440628ee90c763b94314805b032e3b5c0ce8ee300ee3b3c06486af2d524afc76f86f906c23b62048c0f500b6031477480771d9e049406382c710063b9c76d861106ba0d5c0c98eed1db21f9444382e880b7065c76b80c51dd2067477180790bca016c163880301a23b9c76d80f50c220d741ab86691dda3b643578e0b21160ba202dc19d1dc601dc76785e5032e3b5c0628ee900863b440928021004e016c118823d03163b4c76f85ff0f2e37e40e48eed1dca1abc221809127223b9cb1688cf1db621eca0491a32972554c76e409181c203d48c681fb1de5016e0cb8ed7033a3b8c0f68edf00b60d6c1b083691db63b64776809705161abcb1b947080b7016c13180911dd9016e03b8ecf032e3b5c1618edd076a07b476f819d1dc6031477480431da2018406480790f9e48f41db83d50582016c76d93c3085e))) (q (ReplayFast.packedGroup 6 0x3b9404c834d1dc6096c2b0844305e23bac0378ed51dba3bb4a0e921f1c8e0f441e483d306921aac35e8edf1d9e1d8c11e9243248212b425984cd09a21794a5f8ee0869b0324773806b00f215bc07b802b1dd61b24273934e84b70324773806b051e023c6fc807904b63ba42b890f301ee3b640378eed0df2460c26681971daa5074a2d898284b70324773828f008601e40378eed04b60d3411a823f1da63b3c1efc1cb034d096e1a484430ac20264401808f1bf2017c0218079248649041ef88e304b612ca1efc3491006023c6fc805f273e1ed402180790d56507476a95890362492c76982c32d1d0b1e2258edc81933bac147808f1bf20324771855b058e1aac3618eed06921d0c1a783b705e23b544428730876f200c0478df907ba00d4003803d0076233c7708ed510fa1a841488841057a0c741be434f8e86156c0478df909a6200c3da87bf10ea224c2cd42c781923b8c147836d011e37e403c941d1daa00ec17883dd0f7a2104b2b82e3076e50ba0f6c34303d90a3e76d8eeb083a0a3c76b835901910a3e1ef8ee71db610740368079069e0a3c2af85591dda3b941ae80a101ed0a3e76d828f295e3bb2147cedb051e0ffc76c834b07be3b9c163808f1bf2017c25280972486207470583b5069e3b7420e806d008601e42548ee5014203dc1ad8edf07763c0476744a99db60a3c1ff8ed906960f7c77382c7011e37e402f84a5012e1f5c42d87ca894b3b7476d8e8506b60e1a1a7c3ff1db20a2c1a5808f1bf23b741ef8ee7058e3b6c20e805f01ea155c2bd85750afa3ba47728eed069e112e9f2823f1d9d0d3e04b87d510664a241a743ff811e37e422582ed07fe3b52225c3df1dce0b1c76d841d00da0a3c03c8edd08964af41ff85570af615d42be8ed51dd23b947768287013251941a99205095248ea225cedd07be3b9c1638edb083a01b41478eeb011e37e402f80791db2025c1a5911f103a4814252844b01ee155c2bd87d51dd212a69f2944b1d9d112e76c80a11302112c77244a59db2025c163808f1bf2017c1ae835b1dda3b7c7428fc488971aec360870d1dda1be44c143ff87fe3b6a1efc3df1db5111e15b86f0888313cc2c2441d883a0f7e77583df2d9910761ef8441083a3b62222c3b52c463b3a220c4411dca3b8c7738583051e023c6fc92ab10ee48f4145834b0f5252bc76e8eed1d0a0d3c1ad928888833b8c773855b011e37e426982c707be0a3c02f804300f2028495c8ed7083a3b641c394af1dba0d6c7768edf1d0a59d4920881d096223ac2f283b50776594220ec07914824af21ffc3570a950feeabf925f06790fce1248ed287bf03d41c343dd89a6591a1c2c58109aa14ec96784412c8e1c943da88690a210a3e1478ed70d563baca578eed0d5e3b8c9b0849b070a3b9c74e84dd0aa50e16794838487975a3c7694385858e3baca578eed051e3b5c3578ee30d564d8424d8ee50aca02641a9808f1bf23b6414583271dc2113499f84c729f249f4774831d069e20cca2587d0864f1be42c08565007a135429d94610d2a1baa147c6ab06b21d3ca11833d070909c60d881a684df47d4171425bacc25a22047c08f1dd507b618f837c82330f74101408f811e3bb408c8ee309de205400f95628233023c776826f1db656449998ee7058e17fc76981191d9e08c4030855b0a0607b40d8953f235a3b8476a84cf04b6490c9208d450555096e04b89751db20bac76b86c3284507b60478eed26663b9c2ff8ed32b1e3b942bc81191d9e01e412d85e50bda3ba40f680951da218ec33441ed8bfe3b4c08c8ecf26663b9c163826f1db65644281855b04620184921924103da58bc54d8327235a3b5c1758ed483db4ccc773850303d9096e2ff8ed302323b3c9998ee7058e09bc76d95910a06156c118825b03da423a12dc26f1db6564408c8ecf26663b9c2ad85ff1da608c41638503001a13a40f6c4cf1dc258bca9f408f84de3b6c12d8ee326663b9c0478ed72c6e07b212dd3331dce157c1378edb2b220b1c2ff8ed302323b3c11884ef1dba09c476b825b012e026404a8ed91dca3b448cb849b0bca1aaca4a96a9119a3b7a12dc4ef26663b9c2af826f1db60a3c12d8ee8851f4ccc77382c70abe0464767806104de3b6cac885ff1da608c43eb88b31dba13bc3a1866b0f4a14c41478ee5232e38948bb428fa6663b9c9fb81e12a7d09c627786c92d024f3c71f930908b213249ea82e484df3b74b2195f48233046477385010236577a08cc2710bfe3b4c08c82351dd2183c771958f0fc23b9208cc5ff1da601e41378edb023259fc1ef83cb051e3bb477485772c950f7e13885ff1da63b94ac783178c0a3b8a147c2710c0a15741378edb26e63b8418b82710bca3b8c267843f051e12aa1e5c57906ba59f2138c04300f258440d4426f808601e41378ee31dba13bc0e6934504e2069c04680e30c160f2c00f91a084df09bc770804d09f63b740e6808c862f17fc76980430cd6597c774426f8ab656442ff8ed3058e010c267843f039e4a14774866b1dba01942ff8ed3008601e40e681a9034e49642f283b51dbe12ac218887b2482203442b924304de107404a820d2ced023eb17808e8557156c26792b4811f140c2ff8ed32b1e3b942ad82ab011e4c5c04683271db603840718ee1003a007c43e924106921d0c26782e31162224495386ab2b25) (q (ReplayFast.packedGroup 6 0x31e01e84d52c8d01be03780c91dc615bc036808f1bf20a3c0148ed705de200c03c82a1064e0b6c9f38ed9018e1aac26e8ee1007a06ac44487b9103a01f40c0920083570a840648ee30ade031c35584c5087a06ac7728eed00f201b419382db27ce3b6437c812f0a2214c42d240c783563b9477680c91dc615bc03c806d05420c9c16d93e71db21be40148ed7051604bc1478345011e37e41778043223e206c91e888706060fc42d285310a2618a40f580c6864f06ac772809901923b8c2b7812f00da0a3c0148ed7068a023c6fc82ef100601e419391bd04e218aa193c28f00523b5c1a2880303563b9404c808f1bf2017c09780c91dc60bbc15080790d5613747878ee1007a1814911856b1d9d09c6097828f00523b5c1a2808f1bf20bbc401805f008601e491d922b000a0ed41dd922304e23b3a16dcedf048208cc77492ed1da50a8606482a08357032477181ab00521aac78a802901923b8c14782db1dbe11542b7812f1dae0d144019197234e1794b548ecf0c1e1e6216dc0c91dc611542b7812f00da0a3c0148ed7100601e49f38ed91dd6139c948849b0d565a9c30295ad1d9e08fc77441abacda126a097c55701923b8c0978ee90aba4a34773412fadae3bb40648ee31cb217f4770812f1dce13949ec9406825f023c6fc803d01aa0324771828f00523b5c177855909aa591c77287b5035655d2064c04300f2032406a812f05b617940cbd619035103260218079064e03241da81971d9e06bc0d3860103960f547744197864e01e41188ed329823b720c0c3b5008601e40d881812d19032619380c91dce023c6fc828f100600a476b834505de0ba40378eed1c1a13447708eeb066e060c91f8ee50ada11020c1c1b1008601e42f28183032d0cde0148ed701923b9c174808f1bf20a3c177834505ae48643da882310fe0c9c4018e0d09a23b84266804300f2426c03e8ed5000e3d0c2598ed30bca0344767823f25da3ba2193c0291dae032477382e9051e0d140478df905de200c0218079025e0b6c2f281af03520ed40d895ca85d31abc0f642db85d215842b38ee505b63ba2174c0c91dce0a3c0148ed7068a200c1df81ec85b703247738571011e37e416d84cd09a243fa16dc0c91dce0a3c0148ed7068a023c6fc82ef100639c40f6412f81923b9c09781ed80de3bb2097c08f1bf20a3c0148ed71d9e0324773834505de200c7388569077e13342f691831dd1032624e828f00523b5c1a2808f1bf20bbc40180792c5a04bc269855b1dda032476c809f06c603dc0348ecf03da23fc11dc05f117a490c8ff93030f6a20740028083030a0b420f6c23d05b63b7a064c0291dae023c6fc828f05de58b4776849d025e032476f836903da0b6c767933d013a3b4411d932285b708fc99141ed80523b5c14580970ab6023c6fc84d3051e0d14177880300be010c03c88bd24864c0c3da881d0bca020c16881b1030a065a064c0291dae0a2c04b855b011e37e4269828f068a0bbc401805f008601e406488bd24864c0c3da881d0bca020c16881b10776065e0d48ece8193156c0478df909a60a3c0148ed7068a0bbc401804300f208f476780c905a2208c90c87b509b6020c00381b1035217949aa40c9847a1112014c28f1006023c6fc80c906820d9c1af83651dda3b6476f81971dce157c3a182db1dc6134c0f68ed5110a00a4355873080533bac01486ee85b700a40cb8ee701920d7c76c83671dda03d40478df91dd644343648ee109360c9c772402981920d9c776828f032e3b9c1af8ed9012e0d9476f83411006023c6fc84cd03da3b5401495f3099a157c401808f1bf23bac16d86ab1c720d340478df9007a593a16dceeb0e860d3c1db4029811e37e4147880301920d041b38eed06be3b641b28edf099a07b476a829101ce01ac0218eeb1dba13ac771802907fe1b1c12d40299dc2023c6fc828f1dba3bac40180c906820d9c776835f1db20d9476f84cd03da3b540cb8ee700f210fc16d8e390052530476942db811e37e402f804300f21aac35e88cf012249041748ece832f065c27e8eea854359b477141ed812e017c01d82f1063e0a2404087b50f7a20ac42093d124ea07b41bd84150e4e22f20cbceeb01920d7c76c83671dda0a3c0cb8ee30d924b149a7849b08b23b9438686f9054238e49ea8e3f1db90a8676c836d011e37e476a833705e210720cbc0c906be3b6404b83651dbe0d9c7768341051e200c0478df900be15a415081971dca49e4227854522e21bcc7f58495288201643ea8ed510664f420cbc0c906be3b641b38eed0df20a8416d80f501ce0a3c0478df907fe110c76a8e67032d110e35086ec87ff01ac0478df900860bc476a8edd052238e41e9825a8543023c6fc8ee109a20b6c064835f1db20a3c1b682a11c722dbc76a42a1811e37e4064835f1db20d9476f80291da60a8476e434dacc647fa16dc0c906ce3bb42b4835f1db2025c1b28edf068203d4073806b051e200c0478df90d561b1c35e82db07fe3b942208ee1007a10fc268834d27290ffe7768ed9012e0db40478df90a0e1be4221870d069a2edc2688ee107fe3b5419b841d863e2df21ffc04304b63b721a6c6ab0ad2200c0478df900be010c03c82f11daa3b7412d8ee109a212b49208091248608f4767425b874a4f5a064c06b051e200c0478df900be01e40648ee72466) (ReplayFast.packedGroup 6 0x3b9c76984d5036e508403f411983d6025476880991dca025c76c8009076a01bc767823d0052023c6fc804300f209c49fa8ed3036e10c40c6926f0fd6083442c811884e309ec43a8eeb053200a40709423084609c213dc08f1bf2135401480e3111e3baca118edd0d861af43bd83c91dda1d8c953863d0a62540a0f5c3b500de3b3c11e802901f203840478df900be22f492187b5100e4904917825b025e07ac76d8ee1018e0bc47758ed528b25074138cee30d560aaa12dc06f1d9e08f401480f9011e37e402f804300f23b9c9fa81211da63b6c9408431270e3b44b3d924e83d701bc767823d011e37e402f802901f222f43da80e301ba036c0218581025e3b6c0918edd07920f4c0cb8ed50357594c2508ee2832f0a449eb412f8052023c6fc811d07e502261da806f1d9e3b7c11e802901f2038c0478df900be0224837909b05de3b547758edb02423b9c064c09d117a490c91487b5103a000c007954f00fe0b6477084d30d564cfc771409d80520484773806f1d9e03e40478df9012e002476c818d132e468c77087bb2a9d02261da806f1d9e3b7c11e802901f2038c0478df9036e3b4c9fa811d1db60bbc044809d1dc24e7477184d304760004005934909b5027601e80c709aa47fc3da800b24320b42044c06f057e1df41c983ea80df00a407c808f1bf2017c021807900de179404e8121023a3b9c769808910ea06ac064968f05863b7476b83cf0c0a3b7c771823306a2134c71b40c9832e3b5c09781ab011200a404e811d1da603e40478df900be3b741e78edf04660d4445e809701923b620d5c029013a0484773806f0ab61574b098ee28193065c76b808f1bf206ac76e82ed1daa3bac014809d02423b9c07c89971dc2553c3df8893019106ae0cb8ed7025e0ed404488530052027408e8ed303560fc41de8edf04660d4421041ab832e3b5c0449219025e0ed49008ed9115a00a404e811d1da60484773806f0bca03e40478df928063b54143909b13b2482c06983531dbe3bb43cb865b1dd1065eb10812f813a01bc014808f1bf2065c76b82630ef204ba0cbc06f062e022443a8029013a047476981211dce01bc2f280f9011e37e402184d30ab63a9487384b11dda3b943558e111db20d2c43c823504f504be0448875005202740908ee700de1794070808f1bf2098c92f86ab1daa49a4931860b050a3b8c90593f2811300a404e806f011e37e40448ed704c61de42fd91f524c659a4044c88f0f6a023c6fc808905da3bac76a8edd019300a404e811d1da60484773806f01f2038c06e80db011e37e402180790c0a17ec303860101223b8c8cc8ee90d3a134c2ad825b0cd6165477085311cfe496c22e86890a550226014809d023a3b4c0908ee700de179407c808f1bf218143008ee31dd2134c2ad8235010602240d883511dba504476f409d80de0c5c76d812f1dae0d140478df905de01bc2f280c90f6a21d490c809d032e0ba41698013095d065e03785e501921ed443a809d1db604bc76b8345011e37e401482ef2432010c77381230ab612ac00982d1076a4b9c76e409d81921ed476d812f1dae0d1403785e5011e37e42698ee705d2180404e8ee88193010c03c80c92c32069a064cedb025e3b5c03785e5076a585c1a2808f1bf20bbc0148567011208d476993f523160f74206800726aa208a044c02901f2023c6fc805f01120ba477384d3019104be02180792c3258840d340c9a60600041ee409d8ace21d401480f9011e37e402f84b10966134c00693f507aa22f2037c04300f2065a014c0c91dc606ac014857b058e3ba2014c1ab00f204bc76782311da642ec0648ee3011e37e414780291dae0bbc0d5812f1d9e08f476f8079046e3b4404e806d047e3ba48c88eed00de3b9c9f38ed9046207ac13887b50f7a48644209201223e0dfc0c586ab2aea4bd479c8ee50a9e4fdc6bd412f83d601bc773812f01923b8c036828f00523b5c1a2808f1bf20bbc0218079035e06a41da81b104e21ed490c920105a20b5c76c80050d56027caba92f501ee3b947708363070a3bb2138c1eb00de3b9c0648ee3011e37e414780291dae0bbc40180c701063b84266844d098507ae0d580c91dc607ac767823f0a1507ae0648316835701bc773812f01923b8c036828f00523b5c1a2808f1bf20bbc401804300f207ac76c81ab1dc200f426a80c723fe3c343da809900161aac90c8ee5093655d41688575076a4f9c76f83bb1d9e186c0d341ab83d63b6404f806f1dce04bc0648ee300da0a3c0148ed7068a023c6fc82ef1006017c03c844d0356490c04c8ee50aea4f9c07b8edf06c609c435583e91e1a13348cb427181923b8c04c8ee50aea5a4a0d5c1eb1db2027c0378ee701923b8c036828f00f206ac13884c527ce03dc2618edf06c60fa2138c1ab00de3b9c09780c91dc6023c6fc828f00523b5c17788030afa15d47768ee50e86026415084c70d5609c4b128ede85430a3c0148ed7068a200c0478df900be04bc0648ee30aea3b9404c87d710b60bbc0378ee70afa3bb43a1883b063a03d40f58ed90e5e1bcc2fc86032b6507ae0378ee7025e0324771828f00523b5c1a2808f1bf20bbc401805f012e46f4a0f92430d5622c43dc80c71dc211340d5849b28ba3b9477686f90e861cba0d5c08f1bf20a3c0148ed705de01bc77387b9018e3b8406484df1dc5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b7c1a18ed906923bb41a296871dad00060148001013a3b8c02d800327ea59c42ae850a80b7033476d808f1bf20bbc0448ed68007000404780cd0052048c02d8ee51da60274771806f1d9e37e40408ed700061ed43f192192cda465c24d85e50d5613d446a405b80de3b3c04785650ac6016a001ced301023b5c0378ecf011e37e40db80cd0052048c76d80c90002027477180f900fa0464b3680031dc2137442786ab0bca566c8d188d48103032401480e12c8a01bc767808f1bf206dc0668edb019200a407c80e100f256243da87bd1056210406a8ed91c2e020476f40d58192000404e8ee3244a456a044c0cd1db600040478df901125872066c001013a3b8c01480e100f2048420f8ee71dda156477284551dd613ac40a40c980020ed40648ed7019a1574774809d1dc617f4b3840cd80de3b3c014808f1bf23b9c9fa81211da6234476d40c9876a027477180d500de3b3c01480f9011e37e40448ed501923b9c9fa81211da63b6c0db95890f6a1f8c0c885e5258a3baa064c09d1dc615742af8ee91dda1b54116409d80de3b3c014808f0ab615a42b38ee727ea016e776805b1dd10226148802901c20b8c77594590d8643e4771400bac8201bc767802901f203840478df905c20b9c8fe8ed505e23b6c7758121023a1b247738ed31dc6061c75b400180163b5c000802901c201e476e83cd243e1b9a040c2892d15002e0478df900f2033476a8287005203e40708001011202043da921905a20ed4005882b013a3b6cb458ed905a601bc76780c92786526c11b8ed08017033476a8287011202043da921905a2000401480f9011e37e402f8181001622f2040c0cd1daa0a1c0478df900760224000806f1d9e00a407c80e300fa02040db84cd1dba3b4c9fa811d018e0f7476d8ee11dc63bac0c6939d089a4cfc2f285f90d564684a3893ed29290336044806f1d9e00a406e808f1bf2010c06681b71da64fd409787b5018e3b840f58823103a481443f8183012e026476c95c71dc9060e0478df9005201bc76781b71da64fd40638ee101f2017c921944b03063ba472c8ee309a64c041ee41eb811200a40378ecf011e37e406681b71da64fd409787b5018e3b8402c81eb1dba06c42cc82d083d7023c6fc80c71dc200a406e80db00860a14002803307ba1134771412f8002023c6fc806f1d9e022401480f900be486400588bd047e1e3c774400b812e02540058ed91da2233416840cd813a3b6c044800100de3b3c014808f1bf20324066823f04623ba476993f5025e1ed43df9219112607ac771962d24a507ae014806f1d9e08c476993f5047e3ba411b8ed10112000407180dd01b6023c6fc8043272606340f58ee12cba165a0f5c059089a00cc142919905a6183435592f4831b00a40378ecf04623b4c9fa823f1dd2023c6fc84d51cb23b82097c02900de3b3c1188ed327ea08fc77480f9011e37e4aa780831dc2462c72c8ee2819b027476d808900de3b3c01480f901c6023c6fc805f117a490c91194530f6a207400285e501060b4c26684a70d56132477140c980de3b3c01480f9011e37e404b8095019a3b6476888cd10410276044800100de3b3c01480f9011e37e408e8ed3046220841da809d012e0254b1d409d80de3b3c014811d1da608c40908ee701f2038c0478df900be22f491187b5000600f4041922d1dc2134c10d4089800201bc767802901f2038c0478df900be0bbc1768edb1dd63b5476e8121023a3b9c76981b70462027445e92430f6a4904aa780891dc2001c0019229245a0b242f288cf1dc61134988409d80de3b3c014811d1da608c40478df9036e025c04a963d0139022601480f901c6037406d808f1bf2010caa7807f1dc2134c35080591dc64ab499f939d089a18641f7839d11ad00060378ecf005203e4071808f1bf2017c76f823d00023b6c090811d1dce3b4c0db80891dae0eec84d8eeb01923b52044c0011db6022476f8073811e37e492f8ed5007600a4131806f1d9e047476981b702423b9c11e80f900be498cabf8eeb05363b6436396750f72127a000c089011e37e400082f105de063476a82911dad000601480f9011e37e402f806f1d9e3b7c11e80012486207491788bd100e1ed404480e302323b840978ed7077641bc915840d0392096c3558073001e0f74a1f8ee30bca4bd2097c089011e37e4097803b1daa0a4401481ab81c20b82097c08900de3b3c76f823d011e37e402f802901f2000445e87b502323b84070804300f2488cb478ed31c8e06ac76a4119811e37e401e812e8003022476f806f1d9e00a407080dd0086025c04c800100163b6477281191daa0a4c9bd8ee1031a04bc3da92190392391c76b41c987760b420c6c02901c2023c6fc82ef05c23b5a097c02901f2023c6fc804300f2031c03e93f507950466044806f1d9e3b7c0478df905e2046476b83bb12d50466b5e808980de3b3c76f823d005203e406e808f1bf2010c1da80891dae07ac04b809900123b64772829902323b849bd8ed5025e3b9c9fa81211da63b6c0db818c825f010c04b8ed905320264772802901ba4dec76a80951da200241da806f1d9e038c0478581025e3b6c09181ab0f6a1f8ca1f85e5273a3b8c85481c91dd106ae01480e3035506360c6920d2b1104660f5800900020ed40378ecf047a00a407c808f1bf2046476d8121023a) (q (ReplayFast.packedGroup 6 0x4d0a306d3a1116a550a08bc11725a5182e37290c28c0f36bc3898d7489474f1c863423588220e348b08f39137e239c47881b3046a049ca84884d10ce48bc8ae95810866202c04b8343041e50f408484a30c9a09b2301c345021a572417794988bff1c4c66c45f18ebe1d740d181468bd7336438e8cf48bcf1c5c38c8cd48b571cdc9c445a585624f6a2cdc1e90b6238acac04197832e0d942794597828e22822cac4112b01164e7bb8a5d1f8d080eafc91cf040516166b9870f1ae9160e5df8717178513fe27f85548aff32ec3888cc28afb34dc3888d3e8af715ec56e871115c515ee38b870f15b515d65618717158d13be2778d2d16a6097c56b45439bce3bdc5b344c3a0420f5e300937915050f1e0f2895683d714e429e85431e8d05be0a1820882c30e5c03686190c3a130c07481610af647943ad87610f3205bc14d86190c3a465c261857b278a03cc07180f50ec201b42f1816f091e07aa0b7c0f301ea03a495b839d085d05860b0816f006507ae30e85e1092a013402993dd03d60f1c1eb94b504fe078a0e4c351039115c628d95d68adf025cad2456d84721f1a1edc55b26490d561ed835484f71de413d456b8666477a068c24501a1158634490948aaf03ecac3454b806e568a105c24b0415151601593fe8a6f09647bf451587262542289cf110de11446033954c873f0e7ca76450f8ece0362285c16b288d1206342922688af18f482440ad815a1202226c44d08ae178a0f6c63b03d90dee02a91e0859f17b4031850b06f60b2416792228a1721fc89087bf058a01f2280c053089e152424a44fb8806037c070950d1ff604dc05744f586c61c049d944f38eb2389a278c47f0a9913be277826104ce2cc2277ca951571139e2d591f089cb19b48fc862c89c71dc4253867505921ada26fc6750cfa1e6a166c231087e01144058807248248bc3d088bd0556237c166867d0e561ad226ec76f14cd136e2d787690efe214447388e511de225444e88bb1e0e46ec2fa85bb0cda011411881b302a2042c3ee92e889ab1ddc8e2839b084a3e7a267c5b1127e18bc0a4942689931a044e144b38cea4e2a258c2c9218912be2df90db2609064682b8e96802303ec01b807d0f6a1f8c43a809300be08fc2b3867f0bda488c0088191059e12ca256c3ed2ac205b48f144a58a3e1292254cb2d0e2e2cca252c70b0e121d743c5863e8943198c9a5449f8e6a4e2224ec77729fd11ae344868d0635117615b911488b3147c48885cd02f6015c027900e8897025c92a444580ae578a137c3e507ce0d941374443a07e3f440db8e6e88830de487644238ec217042e1916b033a177c1d84421872653f220fd1db078110762078798881b514401943ff871a23621f9c6610b8a22aa1f4c0c90eba55ba1eec06100be06f21eac5710aa10f4e2d7954a879719d43b68754811f1a0c064819d201e0a4c0288333011d0efe361956a877b11fc35443b780da3a221c4ceb10a6e3aba1c2ca5b1fe90e069ab84c2803b0074016817a86ff05cc0b188a086f7159c2f684b286ab09441b2842e869f158c9f8434d87ba156ca51433780aa01441144329813228d217ec28b26620bf209dc13b1fed0c9e35193370d0a407a192c3931ea644aa18fc80129590c5e15b90ea860704dc10242f1809e02fa176ca6107610bae2e685cb22d50ba6018831306320d8c2d142e78ed2390a16dc2db05ce393c176903c85cf0bc41758e4c85b740cc72582ef20610b66016801b05790b5e025808c85a70c3419e42d18576291a124c17304910b1e0b98a468587104412f8f38857f1dfc1bc9272854353841d8429b8916178a14cc6890dc655fc383428f87260eb44ee82b5034600ca144c78303761fbc477428587da4d1a13dc68b097e1b62138c39307da47ba131d11721ae0fd4813425b897a51ea124c2b5148d08b633394ba80b7016c7968f19063e3c9210dcfe91f1e06d474f41ed849e4dda0f5c39b2a4d065e3ac876107c90636a6b8706830f03c4171418384ce19ba0c0c06b032d04be1cc8163149d04661888f61266d035e27885e281ab16bc23585d281a7006c0b19398819b0c3438540cb82f2436c52340c98a3e1c2a04ec2b502f20ec2047c0bd01c204548e08314811300cc8af94868103037496e811f26f6154203cc54d0aa601ce08a80bc80df157412088bc80b7016c86783252111016e19483212101010e1ac838080531414313400b80a6542a001c09b016e525a000c00b076a016c76b806f1d9e0004014800324be3b54b5996aa8007023c0018001008600a2005c08f00060004014800b00873b6c091834903d9002e02d8ed7000201bc767802900f23b7c0058ed92d663b5414880ca801701e476f805b1dae002c0378ecf011e37e40018ed3036e00a407c8043053201cc768929900763b5490f832f220501e601481211dce016c76b800b00de3b3c0478df900063b4c0db800101ae034c07c835522ea3bb403e87b5230a425a039d40d015e0e2202dc06f1d9e023c6fc80031da606dc01480f900b63b5494a87b7102200041a28edb07060c74154405b80020d1476d834b00b63b62005c001011e37e40058ed7068a0d2c1768edb1db23b5402dc32f0705002e0018ed30002035c01480db011e37e403c800b1dbe0d1cb578edb1dce0924039400b8002035c0054003800200a408e8edb068e) (ReplayFast.packedGroup 6 0x5443ec87dd0fe222f49cf87c503de15a489480a90c524f8c891400f875e0e641d991e300ea54440219379204a3e3c15a800f00c206c40d380df048a485c82e88e11d3d01869bc9025047204a40308e9f010e4174107810908622c7490483f5007e43541998f3280c30e644708156808701d4a888f8f1fd20184093807b0086026c088808d21d2478c1d983af00a201f4846875f052a0e6418e833302de43548128097068608dc0ad8e9f043600e408280bf05fa0fd4857806b1c720b84355836722621c1c06887b70fca1f3c03f818f0ad2159426685e52246465c89440d1a47a1fcc18081f10df218a489491ab26f6448c88d8569270902fe0828343222647f4857828b25160bbc3da87bd1056210417f870f06f902360218075248e0eca021c3b31f1e3ccc01f807b1fd2049c03a951100860c741d78399259a409410980bf21d203fc04640bf80f601d4a888043075e0e64966902523c60c747f4832f07f6034486a90af03960bf488940439f1e3ccc01f807b1fd2049c03a9511017e43a408e8043215e03440e59113118e1f9490381510426409412181428397091c1ad842f07261ddc1f340d1836246bc10d40bf9f1e3ccc01f807b1fd201d4a8880bf052639cca0091c7215e03c488983bb0396409410980d1024e4bfc90d41cb80ea050e9ba83ae817f3ccc7c7807b00ea544486a80bf042640949668143075d03460d89257043502fe19080ff1f1e00fc7f48127011b029c3e287dd02a206c4961821a80fb01d4028810f017901ee7c78fe920ba06cc03a951123c60ecc1d7807b1e66026c028810f248e02fc874816f02124094107815b1d3e078c01c8a8d03960bbc068911280f706cc093803f042a05443ee87c50d3501d603d822b00ea056c1d94075875e0e641d9829500f641748f1820d2a223e3c74f80390372040c0469113046601f40e58fe900ea070c1158051021e538404d820b1d7244b49e586052246159c2f2905d1d3e040c7c781b903ee4dc49bd8521223603dc268834110f1072e119812702a248243ec84310fc643a4463925f215d01f67c78e9f007201a400a807c811b01ec115951123c60ecc8fe90af00f641747c78e9f037200e41d7820d0136014408781cb21d24a2c3db920702a2049c0948fe9204a01a410593cb29c2475c28d8253018101ee046807a84a7478c8fe833301760adc1d78399052a1d7c3ad87612a220144a86878d0f1e1c1ca4f912f0de21ba425b86e283970d6c933410faa223e3c07080df0226044408790e920ba3a7c01c81b904a608348f183af0ec21d6c93490af26de072a129c11120ba3e3c0878e9f037200e408990e901f254441298fe926f24094094820f045e054490487df08621eec889928b06aa42ba129c11120ba3e3c0878e9f037200e408990e901f2037c07082311f1e049ca8891e3075e4dd4812820f241210c40e5c42f222501f674f820d00f601f4081905c82df57e40b780eb0ae253820adc10f26c644ba08bc06702925444028809b041a083c4e09025075e558473c816f08e25052046c3b303ba4b0a03dce9f00f6478c03a81cb2a1d01ee7c78e9f00720ecc8f1820d2a223fa410d812700f6054481287d90fbe1f8c3f887bb011a42bc3e6928b22264fac874408da3fa55fc889932d21a901ee7c78039041a049c0a887df0f761f743e287d900be0ebc3ad87610766478ca88821f1e66024c07d8557014e02a418e807b011a43a488d940324be118c86a9429215d03468fe90ae80eb0ebc1cc91e31f1e03440d8807481a3478ca8881c300d23e3c8128129012a00e402f83af07320ecc14a820d02a21f6406880f901f6041479990e900a20cd40219403006642bc86a843d285103467c78039041a409409481510fbe1eec1d78399076601fc007808d22361344891860501a20892046c29500b20af4350912e80fb3a7c7c78fe90436049c3ed407b824e03fc01f81510fb21f743f187c5014e0c8486a8e732b1a42bc4639112801f0ecc26682b5001e3a7c0e7808c801f00541d783b3056a478ca8881c329c210f41cc84cd00f60abc00785d1056e3e3c01c807d2246134488d950b092244a429894c726f2409408b8157a0ba09141ef41179f1e04a41078eb902a244b43ec8869069d01f601c801529c210f41cc8605076e4f3422a81af01a2446c812912904a641742328129225a083c1a781510fbe222a03dcf8f03620b5c03e8e9e80eb06e403d400f899a0c747c780751d3e003c0d8807d8372086c03dc1a7048a4172007c31d099a01d474f8039001e056c0ab820d024e04a47f493792049003e18e84cd00ea3a7c01c87dd0fbe1f143dd807b20ba003c79980fb014e083410992cd2049003e18e84cd00ea3a7c199833521aa43a4007859080f71f7c3dd87dd0f8a0c7426680751d3e00e40818e8f00fa3ccc199833521aa003c87440759cf2023408b8f33036241747478215007e56543e2400f802a01d403d82ef225e42bc8fe83bf05ca444c89886c9224613442b4911b2a1644a437c800f0472090411e9025225a3fa430093ca801f041402f83430ade112c3ef800f02ad1abe09085a88cff02ec80f465d98fa513a32dc30b05451966719865788fe1bba20fc41f0869191e33e867b261918ee13088a28c5709940f486108c4751b480946138b2a253480946118822212c2ca460faa2e))) (q (ReplayFast.packedGroup 6 0x18842df88ab05c31c3c4ff427b93ce03ac01093a514be185c8c489f113d624fc7918149128208949dd91f708061c1c542427380d601a41f783932b81091e3c693bc84731da43b589bc83b7064c7638a63229907063af875b0ec21b7c6e195e4835b01649b441ab8e0a1c2c1b19596832709ccafb8ebc82df05bc666858d19a105be2c4858f19b1056e2088a67285647aa09fd3372b7901ee6928d2f0c963472020c04b00820b5c148807b03ae438a006d08f001a13a208dc7630c6e15dca8140978cd6025a020c04b09f2046c0eb957d242e0384a0e850307520eac27691af0ef601040be83e51de24b54977833b2b62109478b411b8522046c71c804b02dd046e09f829109f2056c0ed811b0b020e9490f804102fa012c033819326724ed4203835f2afe06b417e921725de038c0d5854f038237fcade8d8883831b3406781af22be18820c9c13f032604fc14881db074a487c020817d0096019c16f82fd242e4bbc06d81c1035e1a042358238838301040be813f243e0bf40e0424586e20de463f41dbad5a46ba0e1c37906ea2b9a0c9c1e12af9046e08d81e1027d046e0e0804b242e046c06d957d076a04fc14884f902b60e940ed86ab0082133403385e5097a06bc34088a125aa41d4092823103261fb443f81c31f3638747d041c3863a012c90b811b2afa0ed4977938d1e950706025921701b60a4427c8067042618820adc13f243e012c14880670d8e1af436183a502b6438c90b80db01be038c10d81c7035f4f54a9b415b827e0a4402583a50d861af4363921f00ce0b84abe91fb01ce03d430d8320818b03148fb413f875e04fc1c9957c827f0914148804b00ce0ebc1c982e101ce0d9c19a40418522012c0338041048e0c040e0815b069e0ebca88813f07260b840e1956101e20d9c13d81ae869f07041a7430180820a441808e3929f61ddc14a434fa1c638e21a1cfc71fe210c47ef4335abca12dca7043218436071a180c291048e010427681d703c20ebc1c993c12bc90bf63bd829587264a3a129c5b71a15094645e846e848f0104122c08526c508f605082230959086e3b181cd8b9a172c019415d998a350c2088cfc80830104abe83d902b6012c90b80e1283a036c1488067075e04d4206815c80830104025921701b613e4148806707560734109d15f0bc50736977804b242e019c8d7957d01b60384071941d0082487c1e491ad039a084c0d5c291035a1dec11181ab04363e8c11cc33b25a9088e22d8f52843700cc29581450d121d8a109c1cd2afa01041e4804b242e0384a0e811b01b64bbc27c829100ce153c310945100660514885938f03e31a246c441ad896e06b401941cdaafa01041e4804b242e0384a0e80db0522019c0e680cf22be07c401994510c4107c6025921701c250740e680db0522019cabe80410792033c8af83ab0396442c31041cd80ce012c90b80db01c25074abe804107920eac0e591ad0ef64b620e5c75d0b2d071e3348798818b00bc0a2908280eb296c1c281cb1de90106020957d072655f4025921701c250743bd80db00ce0f9403a88a1026e0eba03ac04b242e55f4070941d0ef6037c06d92c30522019c3b183af028a457c03a817b0b9613ec8d291f6808355f4025921701c2507406d829100ce01041c980cf22be0ebc09d86208083071cabe804b242e0384a0e877b09f2031496a831d23c6010434591ad0db1072e29f9002808355f4025921701c250743bd811b01f2038c06d92ef235e4b0c14880750d7a1a247fc90071fbe3be47e38fb5201640040e58041045e157c1a48f80839714c452d852b1fea14fc77a41c7aafa012c90b80e1283a1dec06d829100ce1b3c25b839d00ea0eba0d5d4730f8653ac22b8ff326a214ba0d3cbf317020dd45d6416f85c60384871921682bb070409a92350351056e0e683d12af9055e9a180f50d5d050e2ef918e822f458c3b141119a022ce41328d5e821f0a2c1a582fe8213441c2f690fc820b1a44185870681a3034411b8231047a4042068c0d1045e08e47de40d19f623eb2062c6e51bfd02fe10080a98b9a051a053c3db272e4d9a04bc559021603149514095849a1004afc408d81be03cc2d4408ba3824f4c4554087a292436437c914480fb126c384407b8356022a03ac067009256d2030c15d0445010e2af96a2801f3e3c03a951100864de48128129012a01a48f183b3075e070c14a8399001e43a4923940324be3ccc86a90af007e084c145806300c201ec21e803300b2446c21f9123242218140d7407b825202543d087a30fea1f7c9968151222606c412881a680c300fc1cc8069063a0ad4a70843d0f421f140538e8f01f641740e38e9e801f0ebc1cc83b3052a010ca8891e3038601d49bc902500d23e3c007911304a2069c03082b523fa5384857843d010e01ec082810900fa3a7a043c0751f1e00fc01c80451e663a7c88d810f211a11c4045407b80c60c740d88129012a01ec799833321aa0a2c71187a30f6e1f7c94581511d3e045c03ec08720b901ee0948213253501868f183af0732010c007911304a2069c0d8875b0ec20ecc7c780752a224de4812812900fa563479990d5007e084c07f83212535003e1d783990766478c7c780752a22010c9bc9025025202541a38239001e01f4799803f042603fc2b690d51ce6500485780f106c6018c0d391310362) (q (ReplayFast.packedGroup 6 0x294c486902f1e39064648681b9026200940c882350476186c11c89bd04d61dfc4788867059a05a4a8889d7059f104421a42cd830a04c4036806b00d2019c1418fbb20b640fc728890b1fdd08ee11a81910262061407580dd00da01ac034806711f60a0448d8fbb20b640fc728876b22c20eec42888f10ace08fc4339453087108d60c88131030a009412c8265059a186c48d876b22c2239c44a82cf0292544448e823504750b3e0c2893f14be24a2166c06900ce249c4a7827b82d2078a0c8c5d100d2019c2f291650b5e239c44a85d50292064412c81e30c4106462d7916511ce22542ea91bb008a052447788bb0bca17440c280eb01ba01a4033826b0ce20644ae487b70c42481c0f1827f041a3a2c0a8812702523bbc10f8fae84d708e4428423ba37e1dfc47388ef112a229445d8a5f125216c416584610a7a1394491419180da01a40338e310bda3a6a0c2c025026206142d9819104d608ec0dc89ba847724240348067290a01ac22184cd22c223bc47888bb10ce0b342b3827b14be243451f82670c9e3eec72886710776041c11d8438859b458447788bb03062432135c131032216cc7b5814904d624343a5818284f706c4310426b836206143108649032216cc7b5814900d201b43ba86150b5a26d20c8c5b31ed605240348067290a01ac2218185036200942668131149606441d4890d0c42099c7dd8e5104d619242b3823f231240b4489806b00d216b427985d51396226c1dd8867087225ec11dc34505de08ea135cf6b0292060c45b8895127e297c52c41918b6604c407680eb00d2019c9a3919d139610bc4f28411032106160d880eb01ba0a04012813100d601a40338f6b290a185c0bb890d04ce3eec1358a53030a17b44e58ea107c21e54a40426b80d224341338fbb00ce52140358443064206e411c877f11de22ec4de893b0bda47c2012c13100d601a40338015145e0094230826b059a0b3c17e8171128a248412f84431f7609ec4db832187763ce2167c2cd029228bc00a890500da01ac0348067141a24343a58321124205a44a282652a863eec82d903f1ca209ec3388567047e10fc01e89b7020e0b3a190c1b10c4d09ae07580dd04d60a0217ec177135a178a13dc06b00d20f84207943684d703ac06e827b002a26dc517876b04d6096407580dd00da01a4486827f10a2192492e87610eb616e2135c259004a1184517801505fa26dc30c9161121a283c13588ef0b7e22ecab28a1085fb0094230806b00d213cc30c826b81d6037413542e1920e19ba012c1b9004909ee73d827e804b00540128a19145e26dc3b5877f11de22ec170825905fa074c13d8619121a283cab28a110b7e178c2448a0923a628a213dca2f002a26dc3b5877f11ce225413d8a0c85fb4244170c06900ce0b341708a0d0bc205c474c8f3112410b861668149145e00544db876b0efe239c44a82cb0bae28442d78a5f141d0b36034806705f9009600a89b7145e04c40348067004a1a54166844505c2096417ec1e31c362482170c0152a22406c4e842cd859a283400a80eb01ba01a40338e9905c2283c30c892105023cc2170ca2f002a26dc3b5806b215601a47f283bb221e1dfc47283b900da44642f685e9223a1e9c28787970f2a19cc3718a1e859b28bc00a89b70ed6174451780150efe239c44a827b8596284452f861e84d744d413f41318262279a0dcc777290104c60dc826b0dd2280c4b880ed01ba0e1c098806b00ce398c15b871b131506e60dc826b826203b406e806b00ce25c41c3913c83730c8450141b3ab7a4ed2098ca03026228140d9827b121a3ffc0dc891f0c42139c17e8f58837328144f7890d0ed21dfc472889d11da231447388a5112a279c481805d036218744f581b90b5e214478389f12a6618bc8dd85f50be608c408585bb0b0e083c166826a84f728140d989ef0ed21dfc47788bb0262279c07780eb121a19a472989e9037218742df847d123e178c27382fc8373243450289ef0ed21dfc47788bb1ca627a4473889513d646ec8df84610b02470417041b394be27c40988a0504f624343ba80ed01ba0e1c4f3806b00d2019c30d86170f06247c1f789eb11ce23bc1c9889511760fac49f866f0cda1e5c0a48e19037206cc3a18e3c84f7297c4f889e70c363ffc30b891f0f063d644f588e70292225449f4131940a279c09889fb04f60c86372871713ed0c06036806b0d121cd47d9427b826227ec3b9806d00d61584a3d8a6e82632434098872513fe1c8c3b3877f11ce225432489e704f6186c4f7864b13e20c04724875d115509ee324827b13de192c4f886210b7e22ac180c71913d10bf60bb894084f703ac06e8281123e03bc03680690eea462413d861520fe1c12098c7670efe239c45288950d56279c00a80ef01da03ac09887410de60bf44f78a5f0c2e186c4f889eb123e0b2c49f8f23121a052402289410e321934882871703ca51849d342fd8d5604c43b3877f11ce225448680ed01de1d0432487190c9627a44f888ab0a3e1d742df870b13d646ec230900f0e361c5c4c589f706661a9a098c7670efe23b446288e7112a279c00a890300d2017417e861b13de243438c861d13d63c1c8dd80451ffe04c480584fd1f9104c68dd85ed02621acc33d84de85fb247c3b3877f11ce225432480eb01ba2434140871913d209ec4f7864b13e2) (ReplayFast.packedGroup 6 0x841408fc08043261c3b3877f11de1fbc0dd81bd0072002407580dd0d5a008414094d9001200540348fc709fa13dc7e18fbf087e0d342f28620804300e40a489870efe239400b820d29b2002400a80eb01ba01a42e882811f8e13f427b8fc30bc6591c2d687b70f4e481c0958158802f261ca6c8151121a24e409882650c2e0024006801500ba005c01087671fde1dfc47388ef11e21ffc45d88672762550c33884350aba04341a382410e8a20ec39092a8804324bc0a68a44802f53640a8890d127204c413280090042005c30b817b0bca03ac06e8279002a01b4035806900ce3d3c70a8f671ee2054c3a595430ce2159c08381851bde1e74a558fef0ed60b520c2c2650ece1dfca1b88e711e61ffc78e4153a9b2054430b897682a304c4004802500d601a448b8979291e261c1f79165072623c443384350207103c3bb83ea81071d842f1400d930e00940048273081e245c09894391219002601283ed0012005451480ed01ba01ac0338973070e020c0068e690dde1c3c1808a228107005451487171431003615b871b13210026004800d01060adc30e8a490e36266a041c61d0012290c38b8a48801b04c400680090c3a252c0c28a4b0ed601ac0338977121a0a0c13282db06da3fba006c009046a00340048185026205a4523861d13aa458420887aa801b0024098861d12ee0de45244009830a00340048083020605a4523876b0efe23c443388e7109a04c40a8902312da20144b2415191e2219c473884d02620de41b889e3100a26ba081c131001200340128169020626141b889af056e29d438e8a3b0213077c9dd410382620dd41bc8965056e1c5c4be40838476002203fc0bb067d002600681850362009407680dd010616bc03f8169130e0e1c8b288e703be225478385d3008a04c4486916511e2219c0c588e5113a1dc42f2820d002a03bc075806d00d2019c02e8fef086609a4208841712da0024a4594dd0cd23a4203fc083001a061407680dd070e08340d88025002a04c4035806900ce05a408182c91f9e39b47be8189007205443ef81df0f76243481e826900fd040e07680dd070e16bc3b8820d0362009400a813100ba04248b081df11ce239447788f1121a225444e88bb10ce3c1c2e9804502060b140a9818b001209a45354009801201fa0c5c41904ba10e20a9c0450ee201b403480671d1a38bca6e8189237e05449f782aa80131ed43db920702a200242dd86511179040e036806b00d2019c8508e6d29be40f408193850ab646fa084c169004a03b406e8387041a06c400a806b00d2019c0ef81091f9e39b481e8f7d031200e408187da821303b406e8387002a01b40348067021238bc7a88fb91fb600e4081807f1fbe1ed427e84f710ea3f741558fd882130b14160890d01da03741c3820d002a04c40368067031606241dd8109209e3e1c746826900721f6a084c90d02622a2c489805d0bda042413484330b5e217c43288951176174c783866d008a10fc2c39212821319bc483843881070034012861b03b2077c528871b133e1c649dd8a30801b06140a9800d0106042430d894e821304c43b5826b1fdd020e006813102a606148b088f110ce243485c828322c2239c44a890d1e0e46ec022846111de22ec472889d0b5e17943b581b101de03ac47e895d1482020c27e8109237e16ec2f9843f04f619a43878e5312b247044a4427b80d6019c02e8e91214a0a349ef95c8821301b40348649209a19ac0848fdc81072434036806900ce14142c094db0cd900360a98185026209ec098876b0362009400a806900ce01740ef9161121a239c47787ff117609949d895431e7219c42ae8419082e043445e800d0f6a0eec71682ef010509ee49c837912b9054e0c28153004a077c11d813112c203b406e806b130e0e1c164903d04d70994486423b951604c41bc898682a72a040a981d38dca2a2c38b8a7882a7074c0a98a7883a71c5c54541b983b2291a006c13122c223bc45d801500da01ac0348f3910a23fbc3388fb72086106420b8567021a17b400641918f5e46ea0c2c1b1004a04c448681850322179430e81d9139626ec8b287690b5e06e447388e511de225444e88bb237601140e9826b0bea550c2dd825d2631074e486916511ce22548dd88f110ce23bc45d87690ca2194c0e9893b138e1c6438d89b92776262211ccfef0ce210d408687450a7a58120e9c131120206c4035806900ce09940a58fef0ce210d4086834712d248a493883791c5a180c7db41b983223c1c44c88ef22ca272a0c8c1b1002a3e320c2cfff004b06140c881d3124a009430b80eb03a6037414081850322249449b8131124e459447381b9109a246c11c8177044a54440f28595123908e60c281d3126e2434493916511de22ec3b4813104f624520e9c191026208e4486823b05c228f43b4916511de22ec0e9894b04f70994166954283a701a4033827b147a4594478886704b2074c73d951113760b3c4ea42e18c36009211dc61d004908e60c88025046b18745254191826206440c28937046a009407680eb00da01a4033890d047239ec0b481e32a22096430d842f14a63f8c88884350bda0b8211cc90d026206440c28937046a0094034806705063e4c30d81e3086a294c0a48f3e846b03ac0358069081e0f844e5841113ca544470f814902d20794181896114be)))) (q (q (ReplayFast.packedGroup 6 0x6ee344953c820b04140cccd510e2e353a0c2c7171ad9054605d833c820b04140a881850e2235aa0c2c1050e2e05466b2870f1ac504160988185020a1c5c6ad4105826206140c487171a021c5c6b6871f186a16c40a88c91033235a40028735020a127c28e86890eee35b45168393095a1d8c3788ac12b62357ca1c91970c1210720ccc717144e28ac2d8876723d6239c47788f1112a22ec4338d5f0baa0b2c0a491e307da2b04a1c826703061054326823882a305443b58d690efe1cd4adf88e705f23cd20c5c7171a01062638b8cd0830b35646678d671aca33fc0c28c8f03123584ac2849f0a0e16c40c58649114e18b20c5c0050e6a041424f851d0eee28743cc8d5d081e50e42568abe831335646678d651ace16c450d8a170de614c43b391f30efe052447395850e362254452818905961ca402294610c6607940f48b37017608a20c4c7670b6247cc3bf88e711da213444a88c5059601140c487510cfa19ec23684df10e604a441983f907fa104c17f418991b21acc1c8838f087e1e6a0c2cd651ace0e343b584110e3630bc3bf88e711e2213443383f907ee10cc0f482f906da3db459b41518ece19d41c692de826304ac0984135a2ee127a098cd4b0e2e351a095c7190e3a3592083c3a106221012081c0c31ebe01440ce40bf8746066405f40c9915639ac3ae851f01924d9432140ef8dde1a92076c6ef14d903ae6a98d4d1acd037600281cd292200ca06bc1710c49029e00292e481071cd47ba406d849201b2030c1f900c101b60028e6511520c240e6406baa5208aa034c5ed014d019e002817329cd017608e8f28807704d40d44025a29e06a2011c3891c09008615b8a86802b16bc1ff401381060ec2004c17701064efa003c38d058a106c1e04005802a001c00281d3145d001e0128009000a09cc2078131004250da002c025001200541f780ed01ba0e1cab886e90026001402e89a4800b04c4009802515021e0c4788867000a00241f7839300d601a40034013802a001401286e92ae203b406e8387002604c4034806700760de403680230756386406b843910c223a48f5871b1365035e012806900120fbc1c9806b0205008e07680dd070e005401295710dd200ec036800907de0e4c077806b00d206743a0810301da008c18a8131000a0de4012800907de19dc06b89b3151243444f240d7826200143c1870f11e226ac433936a80db009400483ef00bb0adc0ce806c807703b406e8387004a00241f7803b0756067402e806d867219dc7a4405d82620094545878311e2219c002800907de0e4c0358069000e26ba01dc13115161e0c478886701da001406e83870012004c03480670076117470c9271135d00ee002813106e20de4004845d135d0086098805d0025005607680dd070e005200bd055042a2a7200ac013000a002409880eb01ba01ac033890d0502099c82a40138012004c49687171269004e00480251242004c1f78677123a24dc52f89290262243400a845d056e0524305892f23d6239c3ff889523d224fc53e40158012246438d89348027002449b8009124e04c4012800500d601a48b283ef11e20e4c3bb886707d6103c2198379126900360a9845c800f040c9b540058012245c0108131130e5364006800901d60374486828104ce00142c084fd0026185c00381490ce222e43a588e923d62912003c067000d004e0028131121a099c075800901ba0a04010801729b203bc310815301ae25e400a85bf03090016098890d04ce03ac00480dd0502008400b800502a6004c00ac06d00ce3aa472b4013921a04c413380050012005c0a98979004203ac310910501ba0a04a6c80ef00ce17b47ac86690c72178c27b800794ba3dda002c1510262243413380eb0012037414094d900ce001472a84f71cbd00162f281510262243413380eb001203741408021002e083400a80ef00da06d4002880f102221d43f887b70a96001c7b9906d20d23c4c873822120e6405ca2b8237025a041a003c5e5004a00540369647000e00ec0098f71075640da009c55b0955001601081b50bca0544098890d04ce03ac00480dd050204ac01280150312062c0098005050e0d347b983ab2071062e48680eb00120374140813104ce0544a6c8021036a00940c581bb07563dbc27b8f768377536481a84f72075062e095803b05521c7c1564189a9b201b483384f720e10546098890d04ce03ac00480dd050204ac0108987004a01b4033878311e2219c0a88e5720da06d40638f710f6a48641d59037050e072421a41518262261c012806708c21e0c47788bb0fde243413380eb00120374140802102a2396c0df8149024e06241ed887b2346060c2cc90a8831303bc07580670bca17b431094c31cb9054621f84610262243413380eb001203741408021002e005407781b5007a054431081530bc63dcc2df834d030b19a42f68f5882a300f421f8131130e1e0c47788bb121a099c00a85e5069a19c2095c021002e002400a813101d60374036806b00ce24341408267208639340da8f67025641140a89041007a10fc1a685e502a705dc310415181d6002406e828100d6536427b9046825703ac00480dd050201aca6c84fd208d041e31481ee804304c402e806b00d2008400480eb01ba0a047db4021801a25fc098802100bb099c4864021801203ac06e806d00d2) (q (ReplayFast.packedGroup 6 0x95614f8318847f192c2db91d0847707a49d6418587da06120c5c7fd0c650626133901a822307a444f41058b7a0fe2062d04b07ea4062007c105022203140078717058a35b2095c77307f61d8a088c00f047d04160c58cfe818b003c088823f02560314082818582e2478a095c23b07da0446312800f047e06240c5800f047e0614007878311de23c445d886702560a0c146871707e628ac51381111abe356c3379437087619c4327864d08263d5211fcd671aca33fc59b8d5d0f0609944778f4511e108ee00780c5199e33fc59b8d5d191e1044132823e8473051c14d80328027178c00985c30b820ad41578032842b198411d417581c246020b5c7730e6a1e62044c66501ed008e01189550a6614fc704406b80d608a2007c00f04c65614007c10502ea18640b5800f0112357c6b68d57047228dc9dd8d5b04b20aa2044c105001e05d40b58215017608a40fc92af0492291c1578088842b1c5c10a417582ea0954131c27b1ac909560ba9584849f05dca884175801e04144e6839502ee09249df9475055e1ddc21283b908a60012007c105139a04140bb800f02ea1d8452683af277252da0bac105001e05d41278e7b0189093e0bb85e308c21894127902d277e19cc1528699118223b43c1818482eb003c08281770c92333c6b38d6519fe35743c188e711de213445d8e531a8e05d4a43834d075e095473d93b9191e07942ca42559aba19240c18abe849f52dc312824f04a9097639a9168842702eca6540c58e2e0a346688d6d04d63242029c7410f31003e0828177001e014c3bb8e7b07261e6488a80c50b7a18920fbd5152af103162f191990c4a114c1f28f5726ba5172029c105001e097430c817700a61d643ad85e3075e4ee428581e50a024f1406281f701760a32029c105001e097430c817700a61d842df85c30b824efc1d794cb00a200cc15781f7a772079413d80c58426359a029c105001e09740bb85e306ca0e5c1cc80c503ee559c28580530112110c06f874883ef0e940d640c5820a003c12e836502ee178c37880c524d207da062c75f0f3205dc07080f101ea0d741b1873b2be23db419d83390a5a014c1d293c5018a098a0fbc105001e0974378836502ee178c3cc861903ee1ce42bc8573298e36220fbc391044a02bc0f293cb01ee0e1caf881f7299a0e947348bb517762ecc9d68bb086cb05dc2f193bf075e114c8cc80590a160af405d849484bb05dc12e85e30c4a1dd49d2835b0c2a1134a2e935d076e016488a435baa1e55e212ec1770841003e082800f02ee108c3bb842b1cf60e4c8f19105222a0f3ca9591990bc61d8c31283e508a6016430a82d9092a4eec05d95db2c9a11ac7b6400f820a1bc40bb8423085e038407a834106d20d941b0835b0b520d9c3c4800f0ec254ac9dc83ae847f359c12e8cfe801f18640d881770846178c9ce86dd001e08fc1cb83990886014c222c0590a16559a221c17701120e248e193c523ed08fe0bb85e3277e1d8c22982d9233201640538692801f05dc7b68339067602d424a8501005e114c9e296b1074a54340078fed226643b47c89127203a1574086823f024e43221b3c10502ee108c21780f501c24414140952b2a1e08ac2f180530a0218943ba8615089a13142d58495277631ba131c35d06ce0d8c89e8263171d10c601283ea8847093499d44218ec2506220ec01d0761106e102830305b2291a109cd5d1aaa4eb46ac4005800a084a062c0050189086e002821a839b00140e641cb800a072a0d7c005035d08f6002823c86f700141bd440d800a1692204c0050845100600284ac8233001408c4317800a0c5a150c00505410bae00282ea863f001418f428f800a0a3a09dc00502750fee00288a087f30014a46437f800a0dfa1fbc00521050c96002832480070014001400b800a002a1f2c00527ad0f86002937a80ef001403b4089800a02221efc00508110f6e002880087b300147bd43c9800a55821dcc005292d0e7600293fa872300147f3438f800a53a20b2c00502c90e26002950a870b001428a4355800a41e21a7c00508410d3600294e0868f0014a6a4345800a167a19ac0050e990c860028f60860300142a242e1800a4fe216dc00522f10b56002916a859b00148b640f7800a03da019c00500650a1e002915e83330994ab24105820a0662123c37904be10ea098c68f28090416123818b048e06141238131020a0a1c162c111058a32448d2827b061a0a0a162cf39081e09ec9db8282850f1c5c123c131020a359c6b28cff1aba2cdc1ca95850e1e358c18691a5086e44fc6474131850e04c49ac861f020a4dfc3ba82c5048e09ea162ca85072a09249909555289219fa143c1050262187c9bf8d671aca35746ac85b1050d0ab605393bc8553559478d88b8848f02ec124830d2a3a4ed40538246851b1c7438b8d4a850f561438780bb1ac63f4c1869161234a323a141c7110e2e35aa13dc71f0e2e30d2139d1970dc5097679c8c8e84771dd42614237879e55a211ac7690b5e1dfc473889507fe1a5c8dd410584ba041411b823b0e2208d46b5426b9a02458420888e711e23ce4426871f10ce04448ae8c3508660be41b68f6c84bb1c5c11b423b846e1c5c11cc12b1a9508de08282151aca1c3c6b1823587e6187a10ac12b1a8d074e325860c839302c4a9041bd8176555411485072395) (ReplayFast.packedGroup 6 0x10fe3b58bc71b5e0de47f782671b410aae4e682ab1b1101c601e807107bb309c38d8d3e835b060c0d64071807a1dac3bf88e7112a0fbc1ad818308ba520c0388d1086b734fc38b8d34855705dc33f9474807b0aac01e923085570fbc1ad858d05550d6e1f782ab03060d6a155c03d0afd01c60a484610bb100f601e86fb00db1c3c29e403d8e1e1bf437d82ab00da1dac3bf88f110ce0fbc33d901b00e2193c3b5877f11e2219c33d901b00e2239c3ff870d1e72105c20c843b11de1fbc1ee83ef04fa418401e86250dde0e54128c68121b901c60389271182900f62e88695099a120c27e850309d6416482e95a71ca2416c01e855b087e0942386ca692762257a37ec6c70df70aac03683ef0b1b1634357c2b708ba1abca41467b84be19ea2c6c9f308db0adc22e82fba90616341d642ab855601b437d846d0e1e0bea37dc2ab00da11b436346ab85665292236c3ef06b727cca41835508ea189a17ec07f00bb01740a842ab80da0fbc0c1c2fd139a11ec1aa407195ee0b0c5ce406d8af60fbc03680c704fa1c4431b90610de21ba428184fd09d613dc26686ab1ca2417482d905900e20aac21f887710de11b42988d88818f09f454c90610de21ba428184fd09ee13ac3558e5120ba416482d80c725920aaa036c57b18de0d6c37b876b0efe1c44701870f017623bc45d8da71bbe3f4c13381830b62406c3248dcf00da33d21adc3ef299e05dc22882d706b61bc47518fed036a3e4237bc7110e1e34da327c64f072a4674a8890fb05760ab2375c47b06991b9e8fe957f27691b7e2da8389298d06b6a678177035a0bf2358c6b10b291b66571814d16c91b4e3b5877f11e2219c54286d50da6104438d8aa9287231a236acae319f606246f246d398262ad49d58cec8da3473481646cf98d2534c62144c3898605ea366c7150e26306217dca8505f61c5429e818918291b263878d128d8f1c3c38a8c288d8b1c3c3898d068113199c04446c3872a01b43c794888c07458447388950e1e46ec301438f93e61a943af93e9071d1afe38a8c1c8d77315ca3f8ce489cb270caf684e48bdf548c60944e589ca17ba358c20f203519ee599826716a90c5e7eb831f0d4e1d7c04e42b193e654c415886a9091e0c5a31bc6b120563c8469443a38ec219ea0cac3a303290a0e979828288471d5c21144558ef21152036ca7700d9056e3b3815a866b15cc19a4347868e12164e6863688a32734242425b8dca096a0a1c451028515ce34285728d671704a43453780be488a040c0b101010ca6324853680cb01941944349872635f2021c34900850e163ae83848233027c08c43dfa6720f7a204d5d508110c7e4f9831e86ab0d542dc457f8afe1c5c3878cb88d632cb45488267169d1abe02b9328868f27341a346ad88be1d6436f469b88a6126602b849889571dcc25545df813a4c3a249c76308a6177c249468788fa1892255c3fb09550fe6a1285c507f119fe3b094870cf519f62db83fe8cf70e5c1fa829b06990b86214842705c1094e1298d08837b11840de4677a1261d8a337c3ff11cd19ae6898f071a39198e3b9821a8c9f0acc20e463984b64f04831463782ee00242ccc5e305761662316c77f1fde239c1b687ff21460cfa314cb1b16ca2c3c599947f1655183673b87628c0f2dcc2868ba08c071c4c6bc45f59bbe51e45ae4069a0be4174785905920b601a47dd41f59c3e4ed40fa92fd01ed17ce8ce9443148d17a63b58767196d175e15a816d148d0c661ca83192a21029657a80a5178117367ae8efb1e1240322cfc7670b3d025604a824d14fe0eba242c17705fa0ebc239c48508e60d322ddc4a10b8a52c48a045b9875a0ecc0b9834c8b67019c1a683ae8b570e548ce93b3080910761cb841c84b71de412d45a584ca49c22cfc7690ed6328a274c4e90671166615982868b2f170c16a45918b2230b43898c328b231c543908d488b1b11ec1cb83f48b0f291c8ce817107dd161608a908c832b07fc0ca45798b920b5217dca851bca34bc6598c6b19de0bec77e44f38d3e13ca2b9c4790d45066e216819a8adf0cf419c811305e115b67f5931f0ad31ce4294452ba84614aa1cdc777084a4694a11839a8acf04e40bd45658b0a1c64303455f80a201541154559872208aa29fcaeb171a07a45d245218ece14fc290455789121a8a2a5c71b0e3231022a2cd070e4230a229fc70f0e3631d229ecae30e2a2aaa299c1372369139634284e48a5b18142824501868a1404282452b85c60d6419c45219be61c5463b451581c203d42d3431787ea0c5a0c6d4230319143e0d183ea8a0355d42a744fb9526097c1328ad489e7176c3b144e9a11a0cea273c2d50d0a0d3a272c68707e9137e1ac959884ff038c079827e8987473409c44bb8062007c15e44a18b8a128225bca552b0624aa256c5bf122112ae143876288df171433194ba88c7069412b445b896e173c36b4301803e0c0222bd5151c3d0fd60bc83f488ab1d7430486d88887019c11544238eba1b3c30a442189761b72209c13704110fd60b3803287370e6c203951507d50ede21286b0815307ec054439f839a0c921b4cf5707f50d9e1cf94fe86cb0994154435d8726438c1f6831985b60eb2162c5c707f10ab609b817a851b147403c4283872a09244d381f9055909ee1078f0684e7149c382426b84e64e22131c64b23a1))) (q (ReplayFast.packedGroup 6 0x291c157877500660f94a249554859f303c633901316f108be13282ce826721342088595203608bc09943df93e60adc0b6815f063e11e41a683de826721343b5838d0b2a10dc1e181330b624a1a2bec5b10cdd156e3638007007a07bc30c86f705721dac3bf88e7112a031c36442b9856e0ec415c875f2539031e0a4816d018d0ae615b89f307620a843af82b885db24fc165814908c20bb2244c6e50c7107be6c886c522c223c443388e7112a21343b5800703de380c15b805d100a1c3c38984890ab609943168149148e33622adcd6f0b1a334a244cb1f0b1a2cea0f7c6c522c223c443388e7109a362415b88050be615f2080c2b702d20ec43af86a7072e04bc84f89f30c32475c2278a7b2326110a02ec171048d00f6080803d000e122402e81ef0ab6165c3b5877f11ce1c3c38a85990b5e16ac132901b182916ae38a8c530b56303a2d7c71515fa2c142d5c5af086d16666068b0308da312a2cbc395000e00f4080848900ba07bc2ad85310ed61dfc47388950e1e1c54628858d236a07942cc91bb08c22c3c2cb92208b331dac3bf88ef1176239c3ff899d160a314c78e82652a864ebc0a794371fde19c4284c55d01fe106428445978ed61dfc47788bb11ce1ffc13293af0ce2028c2c085548b1b4bcc523814902da057c2ec83db1f11156e3b5877f11e2219c4738895109a0adc40282a30e1e337c67283a1856e0e82151c2b713e60e542eb8a4702be0c7c1ed847900660c2419c833d0546044cabd41ef98de07bc286c7110e1e3b24762846d19e910de3b5850c83df0e543b5877f11de22ec473889511e20bfc3888ec10e1e3b247628dbb0bea10dc8dd8581066611842aa41bd8d02198a02ec007007a0404244805d150a1dac3bf88e7109a1c3c38a8e01182a156c35d405d82d21dac3bf88ef1176239c452889527761c4405d8259203606f40f782b700ba53220f7ccdb19d607bc67041bd81760e5412485f3146e547452782af0dbe16049dd82590ce2367c6db8dc70b5e06f48dd4489800e00f40808d891b221dac3bf88f110ce239c42682b7100a12242bec70f0bfd0e861d091ba89130adc2eb8a4702be0c7c23084888ab716bc286cefd0dea0ffa277c12f0c3d1226301856487bf07641d64101800e05c41ef810109ca57b424485988203001c01e83df09de05c412381010e2a1c4c6c18b0108da302a080c007007a1dac3bf88e707be13bc0b8824711de22ec3ff83950b0e46d40f287150e26360c5808c39132a09949d795431e3a50dc338803f020219443298509882e1f9a277c171048e12142448d9088db099480d43df807a001c2368d8918de05c430e87110d661dac3bf88ef11761c3c76493591d8a36ecaa1801304ca192c245901b286e373c2068cf5081e0f7a236c00702e21dac01e877f11ce21344e687111b121acc1d1925d02122a149dc81e50b2a1c546084109939a05c435983a302124972225c0e129d507be2d781ee878f550c1e38f1c88730adc4f99483075a11d4243834c87433c1c230814907421a9a129cd1504a5103615782a0862f0adc2eb8a470292031e0af85d908c20c7a01ec0c7007a0c5c30f43a18ebe293a18bc00702e2091c38a86cd131e093e24484e50d66165c2f1424793e60adc18b8a4f2a4a123c1a6403d8dee1dac003877f11da23141d082471a3a1afc15b8ba30c1600f2123c76b0efe23b446288e7112a1b1c4f982b7048e293c3af8399049d091e0a4816d02be3c1c12343a18c3a001a19ac3450a990bfe52381d923390b0e1d083090583102c5788302855711e41a642898ae60b5419a412f93e60adc0978a4f0ebe093e1cb83210d4d091e4f683db081a344c5d086e50cf2343a0f7c0bb1ff905361d183ae818f1c3c2be4071856e120c18b403d8cf2346a003c03d000e3224558878311e2219c47788bb1962099c338843b0e8a330a003c03d07de1dac3bf88f110ce01c455c8aa1000e2aa41b8936b081e104455a919d0dce16ac9da8e1f06ae543c77f4007807a01c455c8aa107de001c0638ab509de406a063c3ef233a01c415b857a800f0c74498876b0efe23c443388e51086239c452884d041a031c55a838d0822165480d89a11dfa001c1e1843323ba0b0417c82ff025a0db41bb882f10623db4225922f243a2034562818f03de09b42849158818f24cc3b5877f11ce22541278acb233a544412482b7055e05242d98adb127e1c745688ac503fa172c28d864480e3091c03880c7029a00f43b5877f11e2219c277927118f610ea123c071018e053401e876b0efe23c44338b7d15ea097c2868bee837f01544a9414d807a0f74063c0710ed61dfc4788867007a053406381bf048e1044161843306f22d92123cb29048e33ea0dfcb9b05862bd2063c3ef007a01c40a695110292467415b86e70ed61dfc478886711de1fbc277827d018e0a240df903f05de0eec21c414d80e21dac3bf88e7112a00f41f78b31055634440a685d908c2520c1ad42ab94020aac2368d3485571c5c69f4071855601c401e86d288bb4dac63d843286eb2df45f78b9b06ea54d2155c0710ed61dfc478886711ce2254426803d07de0aac0c182b708ba520c8ce88050292118421fc5d919b90aae01e80710ed614f415583790e2e3fbc1338ddc855700f403882ab1b1210fc05d8de50daa3ff436185b11bad14f65f3871717dd) (q (ReplayFast.packedGroup 6 0x384c2688f030002126c1088f62858b3de416280328a1314ec7d48f9889373dbc2688f7088bb168416b44578d124372227c54d0936076a21fc43f1d8e44ec8848fab200e4764865443f887e16242c78bc2887f2f8c2c58bbc820f041c542443794ba38ea20bce3b077639f21eec2ab0142113c0c743c3a32e501c48743bfaafe0efc7f541e783ce003a0c7c34d031d0ece29180f68743254c1ba4381a32e1b044874237846e115a1bec36306250dd638387090142029a1adc2c90b990cae39a8fea862f015c2b342ff80aa46643b1837b0d0a0af217aca251416274c4c9894713be284a176cae30e362aa2127c02f003e05ea11ac149074e19da117c5a1045e0a22043c24f010e134411a42d783b6003a01cd35723360e0201bc039006e0002155c05700b20eca127cec31d0e1be47664235a2a2452c37c90de829b178423b814c845f036c07485a883df4c9c16b83b283cf3a8c89784d3224d063e1fa83ae82fb2d7c67b8cbd0b363742096cd9719be3a546cd4101875a0ebc02a918680df37b40379540818f20a442340ab965a07a4691406380fe05441ab8ff280bf475c703851b03f600ca01ec68714a9001e01e805f1912029458c8007196209940558063021a326c3c188e711e2225443380c71712300a063c0c7057102ae01e805f1912029458c8cb104ca32543c188ef1176474c66140a5807a017c66180ab00c6017c01e80a50a1a3252055c71b1805029601e805f0e32330a037c2b913e60adca4183ad02da0aaa02fc03d000e017c0319231021a0ae40a4815f02da0c7c230878311ce1c3c44a85d91939018e01e857e80bf00f43878713192d00f602f803d0202018c3b58007014a02ac3bf88e711e22134433812d02fa33b4634841100de45720bec76b0efe23c4433817d0e362d94132927120362e6a0becc13045e2c32096cc55072a04343b5877f11e2219c47388950ffe14c4096858d236a07940be871b16ca09949d7832b087505f63b5877f11e2219c47788bb11ce1ffc4d48b0d04ca3c74aa193af08763ce4338814f0a1104b65a08c4f0b4a2f1a086d5ed02e2093a052c05f007a04043b580ab0efe239c478884d10ce02942f78d830822457421a843304ca0c8c58640a58ed600f4055877f11e2219c47788bb11ce22543ff810100c6017c00383951b0604349d4858d236a07940528b0d188609949d785410ce1043602f8d83072a001c3b5803d0efe23c443388ef1176239c3ff81010b0e18748da859103ca0434052c721014a2cfa086cb0d04ca1b3a052c265275e49c4052410180be00f4542876b01561dfc478886706ea11742088c130e3633ea055c05f007a0f72037c3230865018e637805f807a1dac003810d00be0adc02e82b9054605240af816d063e1184031877f11ce23c4426889510ce201421f406380ba34443c080c680bf0434080831d007a001c0d881ef00be018c037876b0efe23c443388e51086239c44a884d01563684676838d082216548ae89a1078610d48ee81e7021e083c4178f07102d02ae1328f3908220bb2037c76b0efe239442188e7109a2d6c5a08b29071a10442ca915d134208d41e191dd025a043c42e818e80c71dac3bf88f110ce239442188e7109a05c430e800f062e018c3598a6519da004c1d1838d08221654402848b07860794157817d050e08e2031c76b0efe23bc45d8265203619c42c78cfa80bf07bc01e810d02020c5c17f876b0efe23c443388e70ffe09949d8843b1e72103c20b8e1f03ca085c9d78149007e291c152805f06f214f202fc531063a03fc05587c910821f043bf88ef117623b4414837d0ce22144037806300be0bd218bcb5b0e2e2d9217fcddd0e2e37920f7c03d06b5043601e876b000e04343bf88e711e2213444a886703de362415b880505fe35cc2c68cd685ff001c01e81010ed604343bf88e703de362442688f110ce0adc40282ff0e3233ec15b877f11ce22545238149018e18b41328da085ff0adc17f8b2883df01746c4410d807a341438c8d3e820300f43b58007021a1dfc473884d02d2040405d822903ca0ae42ca81ef05db33cc38b8cfa83df4eec0ef95108203001c01e876b0efe239c44a81ef1b120c5c30c8d73056e04041768d7e862f362401e810d0ed61dfc47388f110ce213438c82b70be6201467d41ef83de3624086803d000e1dac3bf88f110ce239c44a884d056e0c5c1d0880519c507be0038d8900ba1592099c61d001d043601e80071a7e1c646828717086e34d201ec133000e00f40f7810d0ed6156c3bf88f110ce239c42685970e2a1c3c3148c15045e31aa2cbc6190e1e38043b5877f11e2219c47788bb11ce225438a9221161e09942c69543086a0acc324840f276a49949d24133800e00f430c810d0ab617940d88e010e1e2a14106876b0efe239442188e70e2a04cc60a41ef98de04363b5855b0efe23c443388e7112a21340f7803d000e043430c82b905460adc40280c70e1e337a286c007086f05a415c410d8ab610dc286843703de156c2cb831d0ed61dfc478886711de22ec47387ff0a621c443878ec51d921c3453982652a8617d421a843b021a103c20b806f1c3e1f040f28f1d275e053c0554597807a001c30c8ec0886f07bc01e876b0ab61dfc473884d000e1c4405d843702d208a40f285950e1e33d221bc0bb02d24bcca8e83950bae) (ReplayFast.packedGroup 6 0x30a41328b0e87a71c6c38c8c1917f2302c61c8c3716021ac41e947bf8d061d543de93372a625154804856c8f7b187437747bb83d2184a3dccb1b16c22c3ca058af687430b641d047b797f60b2462e412d825a368a3dacb09160a456458344d989b2311c38c8c7e8f63318438c8c3a86b72f9465a8de306b62d5a088c1110f521c8462b8c6122b231aa088c71b0e32044455147af8f521c8462b8c61055231aa3d4cd851b0245646bc41118e361c645808c3917f230f4605811118751e9e38d871916e11e9615982bb000a120c31247a3aa4a12ea3d0c3791fdd181e3038bc8807b16fc01e893d224a0fd2393c7130ac118e631c87268f3f18dc55b8d23165a33244518d0c8f3b344c6658abb1666349431d8d2e8f37099459547258e4a33aa163d2f3148e0b1c0b18067020e0c443c683748f2b3afc3888f2a8f231e041d843cb8f620f2a3c0c7610eb61d7c1cc8677035602dc28f806a83371ddc0cd47578eae34e20becdd11b7a05f43258de08efb1cb4353477b96c637046ea8e951bc505f669c875702f9118e07b8089085a118a366c0792a761b32246c75f069a12343534779a55e198406e446599de34bc2088cb281d711940754769999233ac1328b248eaf33dc2088cbc8eab1c2c382873b28011d4658a8411163d15a61ba85690e151d3e82885ba8da3172436847378e6e350a126c5c50cc2381c4888a7f049a50cc9d2474d94aa11cc312474b93e60f6a3a2c7570f0a1c1223dc47b23711d0ea868a4d0f310c4e18991c701e203d439d81c68d834abc36047378e2e34e22cdc313238e39d407880f5038d148e0ae859a89b31c8438d8d9486630cc4381854e8767148c39c870485a7136402782d284af1e143c387890e0a095c1d9473388ce1c2c383801f0ad11cc638b8719167906d621b8574817b38647b48e4f036a3ee2039d01f009e01cc05e854d01c63f5223dc47b07e91cbe24793148e5b114c4ad4729809e05ea363c4b50d8d077605381dd006509ce1ba809f014e09cc01944ad895a0fd22b8c5710d264d4a06acd8f1b7e03546d5471f814e0df43b18031231d0df6053803321320df22d9c2670b65017ea12805e869313548e2820106911c4e73995ba8dab1ca438b871f18290c8e39686f70efe239c47886d3109a1b54433872706461c4a396c6d30daa1ca2395c59f0efe239c478884d114a219c39586d30daa1c9c3948323162e32a474a8ca0864710448ae901b086609941918b0a8e57213400386d30daa1ca438983e98b2a0fa48ae472998221c6c67a47279bbe1c6c63246f98df20622392c411195d1c566758b252a8633221d3c5bd074e059c0bc8714842b185c10a4715814e40b2389cbff0e3632ea37ec59f0e2e322c6928d3b1a3a03661c685b701b106262d286d30dfa1c6c67a8ddf031232ea37ecc1118ca06245ff46f98b4a1b4c38b86390e3e099c37c46fb8e3a336236ac7170e3e1b5437ccc152036301237bc7670ed632dc3b3876b0e2e32fa37acd370e32340a0fac08103e91bae5698acd275a2b3a23bd2f302f211dc1fa425f84be085a36ac6c904ca18e22d9c25f161116962d285b28da71b4c38d871f1a6d1b4e6148717184503263c780c887d30be40f283e88d9f3e94714464fa1f614241814261957a098459a450981e20c54578407583d2374a011c509004606d403a45ab95be36a46e88cf716be552469c450d8b5631fc38b8c72886f143421b8e2889af239c47688bf11021a6426b8b47094e2d62153cf951e760a9c83246398e3e1c5c63545998b32193c31c46cda13200ca2d2c5a50e2e2a9a247c48f0dd51b2638b871f161d1b1e34996088d8b4d5c8cd92e08d8729dc0e686408d7f1afc03546c1873201ac33b93990d7f030435dc0df23ed194e0db86528d5b19e42fa451dabde49fa174c68f03bb0ba428e4047808e0774115468b8d161ab233dcead2276134c89c4467aba60ce2232c46708ca36a2234c943134626621bec70b06fa1c12232c46508d23632233c46708d235da1c4c19d071206aa130c26104be34c233cc7190e2e36322bac5750e321c7456e4677872a0d34174862c88ef11dc146466f805e149ca974663aa1e4ac4203465395be1c7456444ad8a4e12b20bec17d1b51193e38d8717154e30446268c5b18ca18ec58545998b32169231ccaab161e30546288c6b0c763182316c75f0a3a0d32314cdf70e2237c22cdcdb1198a2d9c6ec859b19f9147628e870a8c1731bc301d53b014d17fe292865e8beb365438e8df08be7108c16245ef88e20d1428241b79d4641840db8fec8bb3176438d87190e2e30fa2ecc5d918e21c846c545d98e3a1c7c62245b38b4a2aaa2d7cb671b62376467e8ae50c76379a2d5c71b0e3e37c22d2c71b0e3e2b722ccc71b0e3e2d746ef8cf51b4e18ec6e7459789d618522c9c5fb07cd16462d082d68b1b16e415782b50b65162e79782108b1316f40b3919905fe57b415e457fa6b2029a0a6c14d03b515e637881c08ab7071430a44918ab6076a16bc49105ad00468658ec71e96401c8a6801122a50d4ea9882d486970d4c1a590e08acb16f494b455b8bc246e22a0cc3105922fda082c179020914f683a84d320e114ee2a4833b0e064052286cf5b0b25105e7568e3b1c52383c72f84172719134681694050af1126e5d787191771084634482c4802f005c7c140019e0a))))) (q (q (q (ReplayFast.packedGroup 6 0x19ec06884170a7a00d4094c7830d5900d601a88e711de213445d836521de05bc1fe8129041e1d44904416f82de19b21b2c6410e2e1192153c36519ed09b6037848f0ba2027406c85bf127a19bc37483cb07de06c430e8171001e0ec452a840d054a38e4230849503be07840198531094a22ac28f8125065e15ac32487870f1e15443b182a70b0219cc136815d0e2e1d5a136c59f0efe239c47788bf1176135c34c801704da19021e5c09d075a0abc0c7423f99ea33245cc87690f410366037848f01b209a41b2823f06831c5c662423f8682126c1c6841f0a7e08fc59a8b4916c616dc1e59012847f126c1a0841f03d2160c69e823f1a3d160e13286108a7f2fb45e98af9047f19d411f441f871a37545a68d2717ba0b242088265083d0d066988dcb17ca2d5c0f4834086cb1c5c67e42699ba22fac67b8b5f1bd632f40f4823b8c2634e206cc06f091e036411d41338e3a160a06cc31d01b204cc2cf877f11ce2294134871716360d946428e9519010d961b284e39d2a32921b2c3c1162509a638b8caa82671c5c65940d98b3e1bcc06c826902661bf480d815b0e2e09945b041338b3e09a41b281330e2e332a099c59f0efe239444e88ed118a0f045908b272392138c0998a8e8783099438b82a919c90d966638b2304ca1e8467442698b3e1dfc47388e5109a210c1348365078234ac68b86750cf90f062ca901303d22d421b2cd2120263722134c71719dd036606c8269172a2e345c9836515d109a61e0877f11ca23c442188670a7e104477e901b134210cc38b828b04d220f229fc53f275a2e8a1e0cba508da2bba06ccbd5172e2f3406c8be0847701bc24780ab8b3e08ec055865107820e3466487691e7119466438651195d0f0633b877f11ca210c1e082c91a663cf45ac46779a52376c0ad8cea8157167c32080ab190e194658b8ca906ca3282055c77f11ca210c32880ab1a32104467040ab91de22ec47388a50c9649dc38a8411015519466e68ce72026348a320c7251a5108ee5eb8af317322f3c11d8bde891f017415b83ef091e0eb224dc49b194e1db4660449b8ede1dc46e043d3953e2f145eb8f2315e501be1e9806f0936190415d81552baa19da320c75f0abb1a94291c6570d4d126e0aa849b00de0e643af95d50eaa0b5428385270aba148c2cf87ae8abb01bc3af849b07320e5c3aa83e12baa0aec1d48004893701bc258838987320e5c3af875b0ec238cc0ce8389090e1bba247d5d5091e06720eecbeb0e222fc2047c77f11ce225462f893f1c0101be1e9806f03ba126c6f68683011d126e26c81dd800e1a0c047859f01ae0f1c049854482231c846834093878e1dfc47288f11086219c29b927126d61f2c390809281af1e9c5bf87211785024e132875080df0f4c06b849b012604440b6815f03ba1574003806e8abb5754174871f05aa57720eec4d9012604440af816d01ae126c003859f0d06575438f95dd0eaa141c3d741118c42035e049817101ae1be428640d7812605e40b380d709ca57b415981dd02a9035e04985dd01ae120c0b884b10d0606743aa87630a0e1d9426c877f11ce2294088454b8f7630aa29bcc29182a31dc8098c048963001c924449b942a024e04983ae87a70c8c28643c78a961c6c38c8bf91816056c60c4343979206445e84341996a378c3098cf08127024c286872b0bb109b6aa18849175509065f1871717bd08ce30e8a5503c251dc98382e51cd1024e0498155800e37b2049c6b10d06024c047c51f011e1d5432c40fd8dde38ca049c4d92832024c30e80fd01fe0a940aa817596661c6c57f41558b3e1dfc476882911ce21341e987b881ff03fc719410395ee1c6c57340fd8b3e1ac4a0c80930c3a03f408185450efe239c42683d282071dfc4788867020609943d09271086a30142088c1482071dfc478886711ce21341e987ca81ff55c40ce40fd8b3e187426695d50d0606c43bf88e711de23c43ff88bb10ce03f432483b11c720acc15d875505d6086caba86410f0a07949e58feb05f250041a0817502aa040c9d88265078e4ebc7f78607029e19c421a80ff03c215741208e350a6e490c72b8e4d2c6239820aacb9f0e422db2081cbe316f22e143d98b9681fb03f45cf8bab1ca62e9a07ed54317c61c645de40938206575434194190d621bbc1e186a31c6638e415982bb0eaa0f8410d8a6d024a17440f081d10f0a1e1c3c48e351fd650041a081d103c2077c37783830362126c54e87c120aa42dc7c18093007e055407e82330fb21f7490487e3117a202c1a190772a121944136449b8b421bbc21f849a84c719d413144a7991a34f468f84a709611ac6358850d06461ac6a0c83b10f7e043435885238f9a3764291930b1bcd1f363e687cf8e3630aa3e6c7c70e361eee6038c79182e2c443dd8c628d630a94003859f0d061d54283877f11ce229435890f50e36347469791591a491ac62cf877f11e2219c476882911ce229435887b90f6a1f243e5826522b249c462b47cb98d611949b547c999563184a058dd28f6b2f445ed915917c51ac62cf877f11ce213444a88a50e361ed42cf87c90f420afc13287b718962ff460786b1127d1f265bc8b7716ea3a545b547bf8f7e13623e3c71b17011f161bc91088f83077c0f080168f7f001c2cf86830eaa141c3df87af8efe239c42688a507a61ea439087af18d6) (q (ReplayFast.packedGroup 6 0x1a243ba816b0c1240b41fb82bb091902ae39a957f2b7d024e260868920fe45dc8168661073205aca068e068087010c0f48043012602ac0ad814b0f29056e03a817d02c1052e00580930156010c1f9816f0e2e09a2055c0430cf202acaa04075856e01c437782b08087024c0058007029608fc191853107e605bc1a080431a76322c6658d371a4a344c3b391eb0cea15f2021c043197e320c4e28b1b139232cc65d8cab193a1d9c8f582650b62128c7f7943711de21441bb836f082a22ec32692a90ce1010e3b5877f11ce2394426884302b6010c809859500ea2d82021c76b0efe239c3ff870d11e2219c47788bb11da231444a8cef19f22cac4f08cdf19d2099425985b1218e3ce421d86710832010a0adcde902b633d2191c23f0296001c05582a7009b322c665804d1a6d0a9e06c876b0efe50ac2f59013009a37a206cc0d9197508fe0a5800700162eac5ce8b8b15ee08fc1f98be30c562f6a11fc14b000e02ac0998be88297001c049800b0bca08fc153832307e605bc1a08717095217a46648d23190e27e46998d0d1e9a0e343bf82c90b6247cc47388e511b2053c0a588430c8d0d060b786e90eea18642de861707de451c0f79359227a3c7c15a82af065e063c316813086470a9c00380ab03110a9e11f800701260a9c0b783790e2e17a43bf88f110ce10cc21d87250ed209942088b16854f08fc00382a1015702ac04942a18e321c5c2f38d8702b6324a11fc007012608fc38c8b9f02de1c5c5d4423f800e024c005823f07e605bc38b8b99170e2f5c5ef862b15e508fe38c8b91177a2bb42368b8283131c6438b8d0281270554049818903d305746fa8cc519fa2fcc6a185430c450626049800b0f8e136438d83f30a95024e005809307e6062411f82a1054e34ec3698d13191634945998ccb23d607a41c688e7109a22941fe93a705f2141c98f42a7854e32fc6028b1b19661d9c1b8907c854f1dac3bf88e511e2210c43385370f964dac93884110f350a8600582470645024e0c4823f04da024c2a2426d980a1c8464b40938ed6024a11fcbab173a2f8c5c5846d15ed0626005823f03120fcc1e34189847e002c2f2871b0e2e06241368bfd18022fd457d82650ece1e82136c76b22c2239c47288f1112a2294421886704da302460f8c21183630944c68aff071a07a431d85b1127e0b249d388d9029e052c22495c284db0de421d84330822303c1328afc831318641238188847f1c6c11f42478d06575439793370c2e1bba11fcb6d15ce2da45b5846d16f104463bf88e511e2210c433853726d60442005c2a1047e002c12387950ee61a2439a87072afe09b430f4247847e091c153800a847f0a841238035001608fc3ca42a7854e187a068c73501a20efc7e542fb9b5e375c36c893e854f1b94aa242a18016001c11fc7730d121cd4383957f047e1582136c56109d61b8a131cfeb121e1b94abf86da848f055400582470ee61a2439a87130e4e1b8c06886e50a19091e3b980070d121cd43898727047f1b8c27580d187021bc2037c71b0e2e2dea005c00b000e03440378795000e05840be95408477001caa0417d93e60ae40b6815f063e195c144416187de1aba068c00b01a201bc01a8794825b0b9471c95aa81a3002c003403593e6091c02e82b707de0bea00ac265286d002e00a800b00de00d405580d1068232f2068c6ad01aa0794045871717e637d43098d4281172fac11d8dea802b01bc00580ab054d002e037800b006a02ac04580150b3e1dfc4738895109a04b406884a501aa0be40f283fd0ea60e2c2e985d508c20524807856b0761034606c80d0825b326438b8c9c802b022c1c6859f00de002c01a80ab0efe239c426812d002a129417c80d503ca0ff206ac51f2ade190c3ae878b1c9100563bf88e7112a05840be871d01aa35e433a801482fb1dfc472884301f237a48098d3682c31dfc47288430e2e03e438c8d872026340a096c77f11ce213409683e91a1a1c5c689412d825a369c38e8d74825b1c5c38c8d708117167c03780ab01160584641408b801601bc01a859f01561dfc47388ed11de225446288bb025a05f45ce8cef19ca33e467a82c9237619d437d86b508c2147c391808b0eba1c120bec06f0156167c0b0c717047d04b61368cda81570adc07f4035801601bc0b0803502fa0a9c0558db5025a1c5c5b3412d825a211446183410936098c15083650e2e37121b2c49b04c607a432591d10d2e225a150c38d17ca378c6dc82c90cea1adc1e285ed23a1098e38b8dd8825b126c452877b0cea0ffc6538cad1d2a32d2055c49b1b6a36b46d28b45193e36641318d9c806b01bc0058161006a02ac2cf877f11ce229444a859f025a1c5c6d985d30d2e0ffc6598cab09c62c6a096c717025a2d0a0b0c16f02c100d6037803502de02ac38b8ce919de2cac1e08cca84db1c5c66f416f856e19640ce403580de00d40b0c9f3056e1a0c0ce8e330e661bbc1858321090e10e423a83ef02be0a8207ccbe90e322efa06cc71d0e2e325a068ccbb0e32324a026c71d0e2e04cc683815b1b1d00d601a8cd50e3233d201ac7170df5002e13687610eb6451c1cc8397071601bc247831d01b224f433784ad2a5e004c1a683a30e9a058400586e908e601641ee804d0b4206c419f833d001e077c0e886cf06ae0e1c17c80df01f212dc9ba842f0c92) (ReplayFast.packedGroup 6 0x24482886150c36074492e909f088e0702048d5bb278605aa02ec04700120084005800d0cc2475c2e286190eea05a409786e900ba414430a861b039e1642023c021001219842e28775008e3644add958d02d5011e00480210016003433091d70b8a18643ba816900ba414430a861b008e07442d086ef05ae49743af80ec80bb008400580090cc252c400685c50eea05a495782750bfe01748cc87790abe09dc1c880c10f320d84383875f03be497202ec02100160024006816904ea529484f875f0c361984a58877501224082004c05d0086002c010800d001202bc0b492af01b202aca52849f0e6a0e5c29295bf04e60c1c05a8558815f05a495780ae8157002402e86e901f2002c010800d02d24abc05580d9015f00bc0fd93b90b1902ae0b494a5213e02ac3af81df2a2e02bc1c340d9855e0ad406e405d80ba002c006800902d213ba02ec00b004200340048169255e187402e801324da4c1c06c80dd1b11036605a84448013002425840d3866e4e62004c0090bb102aea52909f1c7e078473440098012002c010800d003e02aa063c1fb01a5030639d873901ed02ae3418169255e029430f93b903f60c840ce82d50a4e1d5200fc3970d5500260058021070600340b482750c3a16fc0d685e303c207442d0850b00120384217801f0de2003c983872705ca08cc21f401f801600840d693b903f605a495780c7068e1ef41a9400d8042002c055801f0182003400581330c410036005800d0dd214741f780d90c41007e005802124fe0fbc2c68031005e007c06ec0dd0f1609ca006c00b001a02aa07ec08b0c41031e3b98735093e098c8cb81ba81831dd48eb86610e9d02ae05586ad00160fbc0d680210a3a0d5431087750cc216ec25a86268157002c1f780210a3a001c2ec80a58d060d5429385cb0e8a06aa026c4d107610026060874900a20022016c02d1aea1c84628402d8e361c6461b4021801600840b4802d009a1dcc05280ab018e02ec1098229073205143b186890f29031e052802d0a1902ae052802d0d590296016800b004205a405282b91bda002c0108169014a4abc15c804d1f461a040f38791015603f42b040a5805a013434095410ee60292045c347030612141d284f2809b00b400580210312013439b80c7011633f46628bf31bb237d46d88df120261dbc2d8867507fe2112045c1690a1a02ec11481e50e2e33dc0458cbc818f1ba408481c90cb901360058021031200b40be804d0f9e350a026c17d02d201343e3815d06f24abc6f6871b0f22305c60382a52026031c8ab4189805a1ab4016800b004205a426c812f949e0adc097875f01dd057638d8c78809b33f46628bf302ba37d463f936b23b61372016c00b004205a4003804d255e079c1d8802d0ee61a2439a80ab0ac21b8c3838293031207a43788513062613842da41898d123e8c07ec4d101a100b60058021000e01340c4802d0dd2072407e41e782d24abc1cc82130f0103f636980bb01fa1c5c6898d2503ce34ba07ecd0d1a52079c691402d801600840268169255e03f49dd8213005a006c01781df0791079e2d88ffc81fb002c0108007009a062437481c902d24abc3c88781054a0b641d7806b016e15ac053870b0a0e151c2a480fd0c360784227800e839305a4957861d0cfe042400783b105b2072403592d3016e15ac053870b0a8e15242274189801600840b4804d255e001c106817d0d0604343c88781054a1d5426885070b3e1dfc47388a501fa43d438d81359a2634bc68e807b09b503f62cf877f11e2219c472884311da20a447388a501fa04d43da85370f920dc48ac82f31b7e0b2465241358b3e1c6c08882bf0f421edc12c8c4923960892088cb7522b22dda07ec0fd0e361f2c3da40fd859e2ff2026c007009a1dcc34480a58e6a02ac09a86e2809b029407e80f90312013207ec0f903120a9a052c00b004205a400380a501fa035c1e3854481fb002c0108169000e029406b83c704da1dac088841119b21c8460a40a5856e04bc07e4093a10e364a010c0930016029401081ef0f2a002c09983ef1f464d640f341ef8016024c052954083cf0d5431080310912189a099c3ef035a05dc22889cd030651d42c6844d0af100860058093014a00843ca40d9835a05dc228858d089a16840f781e68043002c04980a507de00846f64093847e1dd41f7800b01261a2439a80ab03d21b8ca2d84bf06a9024e005823f07de024c93f82690d5a04cc286409387de002c096823f056209a437480930a3a04cc1c1913d25de4c5c27f409387de04b415882690dd242cc0c48093059203620c4c2a103110ac61f7800b047e09a407c851d0df204ce05d858d006200bc00f868f02621b7c035860f07520cfa07cc13301f109a6005823f0eea0fbc34195d5059a00841aa8763003e0e241d486c0847f002c11f8620804310e43778020847f0fbc228862482971264afe83b08127363c38e8de88087001c3ca400b8086002c0a580930f2a07a63448735015652a20b7c70f1a8105861b98c2a8127024c021800b02de07a40aa82b907be05820f4c681138628841d490dc82df052caa0809380861a0400587750e6a02ac7f5890f01261b8a0a5c04300161dd400386890e6a02ac37194a91fd6243c049c09302960d8421780df070e05bc2fc958c82df0adc35385492991052e25f873528b6))) (q (ReplayFast.packedGroup 6 0x7440ef81e109fa13ac71a811903ca008404b8195022104663ac8a47072a4bcc20381470f2604462d182d480f710143c987068043167c3bf88ed1052239c45288370ffe0e0c15282f9061e025c48785070a3203dc09180a300f604b409780210f924e9c628407b82221c6c196837104a6349403d8634812f0be42cf877f11da20a447388370ffe0a94298872309ea153c0518119025a04bc04b87b9275e31aa04bc12f0b3e1dfc47687ad11ce22941bc82bf0042434c3a387b706a21e8462480970c5d04be6108c1f275a3072096cb7916da4ebc573411982221c6c19683711a4a34749d68d2e82231c6c086cbdb17a24eb45f140c38016023423f861e811b002452386e72a220fbc005810d0c3a1acc03486e9001e131c2b589530916012c2aa85530326077c04685070836000408880c306b504462cf877f11ce22943648093969e2d2c8ac8b46801700240058093010608ea085ca15233903b61ca92f3013a059c2554035856e1a0401a81390ef9024e0058009072a024c16080e3037e00241ca82c12afe1dcc979919d0b0e0fbc0af816d07f61d8c8c7803126ae220c32740e38ee600241ca8681001a1d8c2c381431e82067432740938016002452380090dce0034034829301a2158404986f081a30e5407690fa81271dcc39a84eb0531003600486e70ee60e5434082b30ec6003439a856104c60342006d0fb0a12458a005c00b01c60034004839505820c3400382c30bae4bcc0af803301de024a084c9c12ba215ac73440ef856e0c7c3a5847501dd038e004800d0016175c11d8395149e291c18689a703662bc421382050f1a00bc384852901c60e1c2744103ad6a1c22076c5090835030e5a49261169902ae5848b072a662c12006c0090016003426c8395058255fcad7816d02be05c40a4838325e6001c1888033087a035c06183ab12a602ac0eb913c81571a54152838303621bbc35084cd015602bc2a240ab8b3e1dfc47388ed112a20a4076802d04da3c1c0558c5681db0de48728f2705ee03ec38c94a681874bcc0af816d014e46740ea8e690dd21bbc23a86a6801b17640068d908133001c0b78d4280d30e542058af10835017e0ed8505001d003600480990016017c26c86830d461184523909d1c720a941ca859f00d2103c21487890f1a1d8c48785ad22c6141ca81827f0019026602f86830d461184004800b072a1024241876307861d94523909d1c720a94a8884d90706035c04c87c102e902663bf88ed110220a42d08383013209b40558c6b188a315c63b9155186902ae390940b1b1d02661bc82bf0e361f1488082f709a61502034ca47213a38e4152951107e2387c0f28f9700d20e0c04c80af0f822cca04cc0690706026401681911af21c8462b40998efe23b441488e7114a0de415f80210e363f7c7c58f2d21e20bdc3db80991892049c1a883bb01f6195431740698efe0d0c47388950e362dd48dd8b7280bf002452383950dd21a7415980690ec6017c28491632369017e00492f3072a1ba41688a4705661a740348763050e16b484e8e39054a02ac20784290f1a458c48785072a0609fc26c800d8b3e1dfc02f88e7001a229405a90f502ea1c6c2e68c8b059234ea05ac59f0efe23c443388ed1052239c44a936b086610d4ad483790baa083c3dc40ab80124bcc1ca800b0dd21bbc52382d105661a7403487630de60a1c2d684cd0d2a427415281b11c3e07948b181451cee037c07982d50f32169c84c843d0e4613642cf877f11ce229405580af1a4a01ec31740af8e361c6460c40ab8b3e1dfc47388ed01ae20a4452889500be02ac3dc87c90c5e158c01685d50596053c0f594608157167c3bf88ed0f5a20a447388950e360de43a382f7005a1ec438c87a10216529c16540a5a796540420340698012291c152800b0f7a1e2470f8d9103ca1d943a2850709b2017e3bf88e711da2294414800d00be1ea40348d2500f618c2034c7c90c661c84624405f80421c6c87a4021857e1c6c3db8c490c65003647388a50f6a1c6c0888b78801700241f79511072a0b048ce800b056e0c346c4400b80120fbc8ce83952a220b04149805512a6193c341800b0ace10243b1400b80120fbc8ce9511072a0b0402a89530526193c005800d023204dc010400d80120fbc8ce83952a22015400682ad00431e24203400d80120fbc8ce83952a220b0414992f307ea09f402a89530d421d943ac864f00160c3c3418383018655b40a482a5025a13f4275850308be048c3c3878904ae141c0f284d904fa0e0c3bf88e711da1ffc4528829001a42c4010807b0f723c7412f8ad8804309f438d806921ea13ec19482bf0b660b24557400d91ce1ffc54c82170205002e149805525e61bbc23d813e8013002c05281690042003433094b10012475c28d8517284a17143ba80ab2332017c1f09435016e09dc2aa861b0b5102ae0b494a5213e0d340ef9434814b0024010800b001a475c28d83f3284a0fbc2c68154801b002c0048021001a02eca8c851d047e05a48f393bb05fa0abc15a86df039a00cc28d95550c7e11c48c1400d801a055202ed19926b50036004800b0042147c17484a501aa1d1428e81fb001a0fbc0b487910f020a4c16a856b008f0f94807400d8a3a129417480a50b72254c2b582ab201d00260058021001a00243ba85c523ae1984703804700ba) (q (ReplayFast.packedGroup 6 0x434c0e187b8808b03743c3907a805b28cc004400d848a350c1228160800b00140048395294a00340168043055e0024124839525e6269c14181b303f21e4c01980a721320332016c005005a0024a8883ef000a2a140068395294a1b9c979838300f601140309435016e0164a49839080c32a1415e83a10f1a041a022c00d0bb1008634487350ac2467c7d9401f888217d2006c009072a0014a5282b7003e1b9ca5092f3070600345428683004201ec02286ef0aae018203dc427061e0daa030c683072a4fa497986ef051215cc351951d077229ec3c6890e808b11fc1a2854d23da146407b400d800a0034016c17702d21882006c009072a0014a5282b70dce2a14010800d080a3fac2b6931f0f264262010c6830ee61cd4131826a801b00240028395294a0adc26c800500120e54a5282b72a220fbc979801f27d2003406b838300420024002820d072a529415b92f3003e4fa40068135056e02ba010c0090b3e1dfc478886711ce229415b8a850d060e549f492f30c3e008435184750772103c0304021aa2213342cf877f11ce4bf417c82b7150a1bcc34a82a503be078427e8021014601ec2078e1f03ca229444a8837005a53bc3d88c49099e18cc49f82cb0ac614e4022946080f7167c3bf88f110ce239c4528061a6d61ec4219837918ae31ac62295330a6a4562010c683072a5284979806102460b541d980f6801b1e8c0b2400b82be05b4019400580120e5400282c12afe002c979800d011a1dcc03d808305860c14076809300aa15ac310815f05b60fec1f2935721321a2c37180210de100460088260812700240858004811b00340048395000a0b04abf800b0dd201ec186800702160eac2b5832f03ba44f404681d70c4102360b8868709fd01ee0068009072a00141608c6f006b002450a95ce801b00140048395001a1dcc01a80e2801b0024002800b02b60e54160800d0526193c23b83ab00aa4bcc31083c908f20a32006d2f3233a0fbc0af816d05120f6c2914005800a0024a8883ef0016003404182a3008501be39e842080431e349b684070aa615441f281ff06890056203879903da429c1ea8668801b1dcc0048a470dce0e54006806905b212ec14980d10d121cd43b1826b0c3a173a008c3790c510016005801502b6010c004800b002a056c3748a47056a0abca8883ef0dce0e54979830d134e06cc578807b03ca3e5c20784270ce61a3c0428011000a008404682a508c2024c413885f012e0cec037836d1a7a455c646409781661524060870880df0cec1b68432804300845d6400580124bcc0059511148e1b9c00a815b055e0ad418681b3072a2bc44d381e51f2e109c03d86730d1e0044042840f0dd20fbc152861d000a003c3c6878f08c2078438491710a923b2c19d836d00de129c049885f0865024e45f88a50d3237846de92771ba101be5ee8bd30c962f92008c085081e1ba415283ef0b3e1dfc47388ed117e2294414801100de1184046c61f068a07842824085aaea040a037c59f0efe239c44a88bf0d3201bc042808d04a6174c686408d86f21eaa042cdbb2376369a037cbc505962f5a008c1b10c3a001400784c70f1a1e3c23081df03c21c2434c850722e21524328809306760db400882f305ee0b2429e8ddb04ca34ca008c011021a163c12040158012291c37382a52a220fbc00592f3011a005403486e909760a4c2b5895301a20164025830f0c3e140407984290996387c28281e50b0214341c1859f0efe23b4414806f0f821b4c055871b0f7101be037810c802b00540aa402197962be45ee8bd303a62f9200ac08d001600241c18a47054a54441f7839525e61a0c06186a30dde00546da809703ca3e5c9af807b05f20c3c01085a3121e0b5428385192aea077c0f681ff016a03dc0428123014602946368b111856318c132818a814b36d40528245065a20d441c91d510c618cc9388b4d04ca372a010c2d10042291a03dcaf100f6045a052c71b1a85025e004800b2a220fbc04680c30d061a8c37780150706291c37382a5072a4bcc205840705f20c3c2078429068a029448785192aea19a4170808503a2077c09180a3012d02d61c18af9175a2f4c5f281a701690296005868301861a8c3778009072a102c18792f3080e10a41a2840f05f254441f7808d002a291c15982d107061b9c152873909ea54143c9879725c2153c05280a32182025e04b8c7f18da2c446158c5917020de405ac2652099025e1c18097016a34f46a18c8d1a3e349c69882c906e6192c85240b5848a4daca33832c812f1c6c5f940158d060b445239511072a04443b1801522c639dc2148af10f32008627a8078802b4bcc1ca82b30d061d8c05285ad0b3e1dfc47788bb11ce229426682a50816101c187840f08520d1404b802f002a243c28385192aea0b840428e3503be00840968119016a43d2096c8f110ce239c096871b26d6349468e82e71a5d04b6452871b0f6900562cf877f11de22ec4738895099a0a94b5a8014812f1a0c3b185ad0b3e1dfc47788bb11ce225426682b3054a1b1416a85a3002b03040428e35012e005408c80b51842307c57f8c1d183609ec154411996f22dd45b68b7703322b9a00ac8f110ce239c44a80150e364dac6928d1d166634bc335820f0551005638d8af7175600545f14111872a1a0c03d8759099a1a8ca888a4725e6) (ReplayFast.packedGroup 6 0x42004c0090c4100468d7833a8013178c0008777002247d4312800907261d8c002847d03e21ddc1c982e329ae53ec07080f101ea0d643cc939b0cd20cec25783b0802300442f140178d1e021400b833b235e141400fc5152685005e97785850a09004688a862508c24c5c27b847d00020a9400483930eee1d8c339801106da1ab43c188e711e222fc43386990c6e10ec37a401584fa2a64823904b24024914087401184fa03e482a86370d32230447681288017033ca6b40098c42189424185e2800b0014000839307620ad4149809f001600041c9800507620024212877723c608dc1f591c507360c3415a8a4f0ad6027c09580cf040200546c44009800a00041c983b10526293c3bb80092a0e0c6c78b959f0f3203c407a83eb0cd24de401281a92abe00bc8e6803d0c4100260008393000a0ec414982b5013e0024005c2870c41002604f800500020e4c1d882b50eee1d8c0538293060e11ac1718a4f0dd204943108001072600141d8832f149e15ac18e85d104fa18942f1931708fa03e47c18a9d20aa005c01f8e8f263a0562002c0010eee0e4c002839b084a4714a8a83eb0f86001e344860d02d5001600295132229001673980010eee0e4c002875d222a0a4ca0091c701e210c2002ce730eee56343b1829f07d6166c38193790c89000600492f3072a00143ba8001001605a430c925d294a1b9c008840b080a07e4213801f0492293c15783e5073a518c2e3813128924d5c00395550eea186c0ef81d103c2003c37680eb0c2a076c0ee90bd21b23fe47ce8eb520d645148a180890f2e048408a8a9d06960a2c093803701f608c4032401f80124bcc1ca80050002002c92e8a8500221014a5281df003e1d743c68706803f102c0fc87750ec6157c0534011800a00040058009072a4974a5286e70c3205a4106877525e60a4c008831d0492293c186832f06660e7400394632892114caaa81b10c36078407586ed217a43dc75a82ef0dc100460008009000a002c1ca925d294a05a49798a85005a15aca23400b800a00240008775072a4bcc01081630cc6004420594a507de087400f82b7055e16341f2946302625124aaa86e9000e077432991af0015007e0048001072a529401083ef02e6058c002877525e60bfc1668060802300d4000800925e600143ba802106120e54033944908a65554a02868528c60c34a528007065e0774005c00707de1ba400f8098800300143ba8009072a4bcc00080110b8a1984005840b0402010c02281d90ab64d5c18c40458bae291c157804480870e5497983ef2a1e4674a88861526ae0dea005c009000a1dd400886610b8a00041ca92f30612010c2eb80450ab64d5c00540458cc217143ba839525e6544405f803326ae074430a404386120c341ca92f307de4674a8882b70cc618549ab83f5293a0172008c009072a000400882c1149e010c0048011072a0b04a8883ef081600045788205005e006c0029163149e10142138f9725e6020c0f086e90c32186c3ba800f092e01a430a81db011204549a1833a80230004002877500120e549798309008a00442eb800b02764d5c2ad90a706060132008c009008a0e54331800106120c34002877525e60fbc003919d056e0ad4197813b002203b4a4e82ad009b1e3c203401184fa1ba487681dd00224182022c009072a0004527830d0085008600483ef2a2100060aa8009072a0004202842708160114002877525e604c402685c504020fcc93487630042029c34180cb02da052c52385110dd2186c1f9800f0b42076c034d45d00f901361ca92f3058200b4034400182aa01e403d87972afe01140028009072a4bcc1888131001600b40008689295100b6341804c8003002452382a5062201ec03c8403081e01140028775005a0e54979861b0bee18040ef81e10bfa1d8c0a3868307ca003c2b5800080f701e40048045000a1dd4016807b236606e203dd57f008a0014004839525e60c4403d86890e6a0844a54816d05a101ee00492f3072a00140228775005a01e409883110806103c30d81df03c2076452382a5011a1d742e485f907b201341f28051001e0006000850d0f0623b441486f700f61b4a046c009000a1dd4016804503b2291c30d81d125e60e5403c81310622100c3b181470c2a1a0c1f295390bb101e6002877500120e5403c85c50cc249ec3cc40798012387c0028775072a023485386651cee0c0c102841b0ec6291c00d86830d3e3f54003807909b102360048e1f008a00143ba802d072a1e641b18e7524f602349d981b8811b00142e48009072a50143ba92f30622024438083d902da291c026804b07ca014437485530c3617e422e4045800a1dd4004839525e600d420583ef233a544402a82c1026e0ab42df82fe806b00143ba800907de00b61ca92f3233a544402a82930276254c3b182ff0d0614ca002c009072a001401694a5291207f48db83370f1e1b0a016c02d008600b40028009072a00d418689a7080a0804064808d056a0112046c2d3148d00d6016800500124bcc04680c901aa4ed41008311006a0374523805900a2403a046c02d0bb10116004839525e656f405384050e160dd43c990ac805b0014004839525e600b415b82bb008a46d410082d5011a146c23c8078811b00b415b84b1008b002401682bb05660014979839505d61a0c022876280f7)))) (q (q (ReplayFast.packedGroup 6 0x17c41e88375005b10dc2bd401d8726139c1a781a3254a17c200ac0090022005420e852a802b00540048011000a445400e94fb29ae4e943308598802b00040048011000a1ddc88a824f003a013417194fb29ae03849d291670cc246546c88551203e11fc8c140098022508c00280010eee0e4ca1682150b7a0a7400582e329f64e9407380e101e20d6410380150082002403a84e90dd2185c00791830c02113c2f08453047100260008005072650b414e85bd00124b54015c17900c900260008005072650b434283f500110056000877707260014a16829d05c6039c88a852b1fae05e41fa83db26ae185c01886e900850046008800500021ddc1c983b5005a0c74019805507560abc15b83e307ce1ba421581a3020250b401f95070d264214015935708a6185c993800f008605349a1878d227a021c00a4043a64e003c2d08490807f29c4053403380020e4c0028011007e0074034824f00661a4c3bb84c3009e00b4a7183eb2a0e0cf2019c02d007e01a400095e9002200141c9862700661aa41de8057055a01b2019c27d003a093c9a38777072652f427586a70eba08b453f806d00860cf405c803307b610ac28740438eee0e4ca83850f008501b600e806d0ade541c1ab94ea80db0074a64833905e2541c225403f80d200040168011000a00fc374817902ce16f42f0861700864c9c00784670672055c2274069800200b49a395e9002200141c983a700f200442098001005a57a49a38005074e09f400e83930262189c034807b067a02e4019842b00d901ee034802d000257a4002934700220e9c3bb804d0dd2189c209827d003a0e4c098830700660cfc1b692fb268601f403d85ab0e2e16ba03ec5050662582203dc01d00ae01b420789cf0f3e1c5c3ce4033817202cc0198463011212e47ab4069805a0004af48005268e00441d38777009a1ba41c9869b00f60cfc034833880f7189c374836d25f6007c282860507d6103c35689cf0e621e72034c04f021203e2016c011000a00043bb8393005a01541d583e307ce025430085fb03461814a71810112564c1417f869d0c2e162412382f5264e01a2016c02d18de00b40008011000a1ddc1c9807b0c4e01f49a985c50cc209341eb8597077901f6008802d00f605246f68521011d01ee0028001072650b410a816702f2185c27283db09024c9c37782f500d308bc248402d800200440028393005a1ba4034859900f34d4c22c824c80d30e4c098942d02ce05e430b8691014e466c2bf9327001e131406d85a7092100b600280010eee091c0264011805a00041c983b1055e293c03480050eee189c03c86c700224d4c2e2857108de080caaf4011805a00041c983b1055e00140348627149e01e436386e904fa478c03d842d08560f3ca83807d002200ac2f781b480fb1b4415782b5147200ca03dc07900d200b4000839307620abc0028627149e1b1c36886e90eee0fac30085fb034a4e9402e80430056114c008850500ee01ec3c1879480f7239c44a807b0e221c5c17d407b84fa18dc82a83d280f301a43138001072600b452786e904fa0ec415782b523c60014098806d08560f3c538803300e2172433083f313fa13b40da4071806601e40d7406d8eee0fac30081a3274a00cc39d8a70805b44540348001000a0e4c016806d0b324d4c1f982970ae101b62ec802da22a00040348005072600b4313807126a61714330869d07ae27f4276827d086e01b417640718002445400289b10726139c03c834e805b57540164069800a00041c9942d042a01a403c8001000a0e4ca1683b1052e1ddc30b807102fe4d641f240798eee17c40d18207085a0faa039c0db01ce0e1caf54071949e16f430b85df0bc501a600285bd00020e4ca169115052e002415e8065853651f2004c0050b7a00041c9942d0d3e178a002c0010eee001400492f307260e6c1808425238a54541f582dd07ea1882030c689093e046c0b5405b862e1a9a026c683062e0672022c339002f044c19e40098c420014000839302ce05e40048017060201141d582af093a063c16f8a70808b0024002800102f2059c00b95e90bba0c9200bc0050012000400b817902ce1ddc1c985e10bba54ec3b180a7008601143bb8393268e0ce419e84df02260e1c078842b2861005e002816700021ddc1c985dd002e01161d5849d04de5074078803a802f00041c98777000a059c0bc8009007e1ba42f086250bba1d8c00b846700871ddc1c9829f2846541cacf8799250a0faa00bc0a7013e005caf4403f82f2059c0008777072601d43a582b700e20c7c2648492806f016c73489668013000400285dd00120e4c0b381790eee17642f0860b0ec500c62f085dd0ec6180c03980310d99002600083930eee00142ee876302f2059c01b83da800b000400291a50011009e013802b0b9d00f610c8000801300240008393007a18842ed803f149e276c009403f80121d7401e8625007e3e8c00295b918dd00fe002803d2b7631bc310911508d21e9201ed115001200043bb83930c4218942e085db0b8600f452782b5055e004c362919b0136028406d86e90aa6169c89b403d800a002488a86210b7e00f42e182090dd2143413e86d30c721b542d28267018a50e201ec7a5006f57b423440358eba0e4c1b3819705c5009621681a107d500863bb81a9068a10ac1f54011a5de) (q (ReplayFast.packedGroup 6 0x1ddc013801505fa01fc031815101760d5c11393430c7a531a00ac005004e00743748019001200041c983b1277e0eb473d87770d360054aaf8221067e4bec00f86210c4e475c8288504804f007400c8009000a362403f815106ae0e1c9a18fa7298d0066002800900020e4c1d8817302c657a40538019000a00041c983b102c605cc00495e9014e003c09881af061605442b4401d801200140008393076205cc0b183ad071e52f418f4015800200141c993bf1cf60052006c00d034d00260048c6f000200141c983b102e6058c73d801d24fe0f6a00ec55d0012364200cd353001d00569a98620801300041c1800507260ec40b98e7b01fe1ba400480ff0a1a03fc0008393000a0ec40b18173014e1e0c47388f1112a219c000800507260ec41d693bf1cf61ddc36986390b4a08d4133860724e2314438b8c4c80130394004400f8002001473d8393277e1882004c09f01b6039c074942f242e0052002c0010eee00141f6800925e610948e2919d2a2213548d28e4504020a440b6839f284500260008005072600cc004827128c60b7c0078a7106b9003e002803300120004138819f05ba0fb41c98019005a010415e816d00b2078c30d827f1f0a003c37881db0bf21b5a00cc001072600cc002800904e239ccadd938f003a0a12004c0330002001401680090032438c15782b502be01cc1cf4019805a00cc000800500620b7401384bb25aa00642004027805a00c4739800100660b740048393057606f419589b0801300041c98777000a00b400490e302e2057c019802700560b7c157823d093e0c6c01e82b5007201041f6819b0c3e141401f8a39068900fe0008005006600b4004802700560b7c1c98777055e0ad4871817102be00e4020861f047a127c18d803d0a0a4d0c2c2833a807b28e40c0403988b600e2015c0010056438a013c005000200248718171005a0adc01982af047a057c1c983ed03361ddc378803105be127c35e87630e5a009c19a8d8880570fb41c981c5216900260008393000a00b40198777006200f4015817102be05b400492d4807b00b40188001006600140c290e302da4b54372861e806f4e3c98240098d0200243514033800200141f68777072600c401688d3052a07141d74031800200141f6877707260f9c0e2802a805b00041428004805700041c99557000900461ed821a80131a7c3964007abaa0df2002c0090002469497991c5084a00143bb8393002204dc0158007020a0d240bd83ab009e00b41af83d10f8600c410293530cc2108a018c0df070e0cfa016c011001200048e28137000a0e4c979802b020a05ec02b804f00920d241d58777084a0fac7cb824b26a617143308fcd0c4e49ec36586b90a0a01dc19f402ba34a471421287770726508c1f58f9726a619847e683630dfe384432f87408023000400492f3000a09f452391a507261ddc8e2842500220faca11800705260d7c18a8041056a518c1ec86bd056e00b2008d1a5238a10943bb83931f2e04f42e286611f9a49ec15a91d707f23842004c01100020e4c002800905ba00c401b82b50b163c5c01583ab008200cc3bb803d0ace040435e827d036e15ea01ec2dd05be0e4ca318a3907e900de0188001000a0024008802b00660e4caf4934707a200dc01f82dd05be17cc0228088806f00049a383cd2bd20b7416f877707260c6c2358735042205ac03094f308aa022405686f0806300040028009002200ac01880338eee0e4c34082510ace0c5c15d86a680570004004801105ba00141c9802b23c644541e882b5006e17cc3308032806f00440008393000a002416e802b222a0ad42c58f1705be28e2019c2dd0be606bc0e58667040d00ae0158009002200c673995bb18dd00ae0008011001200141c9938f149e39cc1959115003b26c41c24011802200240008393005600741d5810121690076008801d056a00240028001072600c425e803326a61984a128368806700140048001003a004415782b50726518c03980708063189c015c0050012004400e82af00020e4ca31802b00e60fd2015c001000a0e4c0048011003a0adc01882b5055e518c13e8073095601c40d18a550c2e1bc4a9f802c803b00140048033000a0024008801704b6189a00bc0010eee0e4c12885bd00564c12008c037000257a4008801d222a001400480310c4e015403784bd00861d7411686dd0e7e03dc1c9841d007a005c026405580861d7400e8001000a002401b9115002200c431384bd0726107401e95e9268e1ae40268055250618049d240558eee0fac4fe842b002e0222026c01d000200140048037222a00440188393083a00f419c4043803a00040028009006e445400880310726107401e87770ace00fe027833c807b1ddca83831b07d6038407880f503461ca4aec4037800a0024008803398de00c63448735295100760008009000a0e4ca16868d003a02747eb95e909550076000800500120e4ca16868d0b7a115c00894630eee095401e817907ea036ca8d9217002a185c3784015813600da008c00500020e4c00482510d021ddc02d803c8013001400087770022002400a8291283a234ca6b80e701e24e943308207003a166401883ab049e0a3a018c011002a50740738291000a00041c9800911a6535c9d286610eee03c4103801d0b320ad40d786e901c209e40209423075e) (ReplayFast.packedGroup 5 0x1ddc0058009000a00340b9930507560e4c0b18e7b25aa0052006c0050052001c00480011cf6003415780bb277608a4121828101c2047418d8f6c801b0004002800b000e002473d8777072612ec16c805d001a18842e2802d01e203cc216866700a5003616c8777095e01ac02892d5001a03c40798030801b54ac882400b800a00a400480011cf63d9400581630025002e01480050002002415b8f6505661ddc04580071cf60e4c008802f0042009c8828145027a07ec3b1869d0d3e0c9c058821f001a10dc015802507d6507400580f5274a14bc324854d0b021e0c47788bb0cda2a9456c402588561e3c07b8f570972189a010c0f1283a0092008c0050002478c00480291eca0acc1c993e9000e39ec3bb828909ce0b541ed80110dde42643b184f10b3a0084a0e83cd29ae03c40e340218b3a1ddc01080f1006310b43a083eb0e8655e2012c777004900a600380291b1100b68fb910480270eac15982b70eee0e4c27382ff093a061c009400d8706003405e8aad0e362b92014c009056e001c6c84013807600d2003c0090002001473d87770726001c9798425238a52848d2839b062207e4a11813107ca139c1f583b900ce1594374856b009608ac1408627023e14b2003c00700e6002400382af000a004c0b9817702c6029c0144007800200140048007002605dc3bb8393075605cc15e92d500560a5ca7183e6802700040028009000e39ec3bb8393002649fc00f84a501aa0a4c2b581fb008d007e73d87770726007c9dd80bb00d608a40f9814505021d8c96e811d023e14eca63401fa4fe1ddc16c806b0162014496a83a10f1a03041f5824b2af1004e0008005001239ec1c9801f00e6004c06c81fb2af202a2015c001000a008e73d8620802700040028009000e007c00982af056a39ec1c9927f00521d7434780a7029653dc88280270d5a082c37487770045009e97795770455008e2ba843704b252e4140821f023e14a40708023283a0fac2078027286e1c5c68340298002001473d8393035e1882009c009055e0ad400086e9000a39ec3bb8393139a004c14384610bbe0f9427c87630c2e53dc339910504161ab40f282a51cf61ddc1c9878311ce22fc34c86eb086e096414080e1283a0fac2078027a86e1bd200fc0050002002400385d8803b0b6400cc0d300d6014435f40079cf61ddc1c993e9056e0acc3418007031a1d8c0b1814107d605142169104802b0f9c2fd94fe801300043bb8393000a0ec400491c5043a4bcc11091a51cf60e6c00a8a850612110c229935725fa05cc0b193bf075a0cfc07792fb26861ba40144015a5e60c440988442801300640048001000a))) (q (ReplayFast.packedGroup 4 0x1e6408f800c801f1ddc035802d00a210b40d2800e801700040028e7b07261ddc00580130c41002e00280011cf6054c00080051cf61ddc1c9911503ee002c16c806b005a0144216800fa5aa0faa005c005000239ec3bb80fc801300040028e7b24fe003c0038005002a0dfc000800900160e4ca31806705ba16341d5865b1b1100560078001000a39ec1c980070012445415a82af04223624005c39327d20adc005400f8002001473d800f139a1882007c001000a39ec3108009001e0adc003800107261ddc15a82af050e07c43b140098002001473d87770726002406380130c42001400380011cf61ddc1c983f90b8a4d4c8eb866102e650cc9d2949d079e478a009d3bf011612ba004c0090002001473d927e80174e3c34086a72836430a004c00b001200460008007000a39ec3bb83930036058c2e480372229002600080070726002ca318777000a0024008837f00ce176416e839328c61ddc16a825b298a1a9a008c001000a39ec00c9114801b281c9ae805e801700041c98777000a008c004c177277e022c00e40078002001473d877707260024003800b25e610948e291a5073607e4a1184e707c60fac97e856b075608aca5c96670e823f32005c0090002001473d8777072600a4006816300160abc93f806707ca4264aaa400b8002) (q (ReplayFast.packedGroup 3 0x110c0fa82c6801300040028e7b24fe0014004800700021ddc1c9800b017600340b181730256004417e807f02a2003c1138357070e0fe435d401182c60e4c157806707ca088caaa400f81760bf403f8151044e0d5c9a185b5298e18f40a1400d8012001400580bb000239ec3bb8393222a293c9dd8229055e090c14080e101020474a8c81451eda007c7f9400b800a000400387770726002ca318011001a05cc1bf806702560b7400783ab0b25003e000800705ba51ac12e85f9205100360058011000e00041c99463000a002473d877723c644542738017001e17148eb866109420fe4892851107c25274a1a83cf0502) (ReplayFast.packedGroup 1 0x8393000a39ec003800925e647148d281f90006092418483fb09560b143104003a38a07e41db842525e62a14083849f02d6088c2bb955b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42044 : (runProg 6 (evenMask 217) (s42044,get4 s42044 0) p42044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h52 h54 h64 h84 h90 h94 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have good : Claims4 f s42044 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3454,(R Z7276 u52 52),(R u1 Z4 1)⟩,⟨Z644,(R Z4456 u96 96),Z644,Z644⟩,⟨Z1485,Z5217,Z1485,Z1485⟩,⟨(R u108 Z2222 108),Z6720,(R u108 Z2222 108),(R u108 Z2222 108)⟩⟩,⟨⟨Z164,Z3656,(R Z7510 u52 52),Z164⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4702 u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1751,(R Z5418 u96 96),Z1751,Z1751⟩,⟨(R u121 Z2535 121),Z6821,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3915,(R Z7716 u52 52),(R u7 Z338 7)⟩,⟨Z1047,Z4926,Z1047,Z1047⟩,⟨Z1863,(R (R Z5595 u96 96) u120 120),Z1863,Z1863⟩,⟨Z2761,Z6923,Z2761,Z2761⟩⟩,⟨⟨Z499,(R Z4172 u84 84),Z499,Z499⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5071 u84 84) u124 124),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2030,(R Z5729 u120 120),Z2030,Z2030⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7102,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3505,(R Z7353 u28 28),(R u65 Z25 65)⟩,⟨Z683,Z4495,Z683,Z683⟩,⟨(R Z1579 u63 63),(R (R Z5240 u96 96) u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R u108 Z2291 108) u112 112) u124 124),Z6741,(R (R (R u108 Z2291 108) u112 112) u124 124),(R (R (R u108 Z2291 108) u112 112) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3722,Z7581,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z856 65),(R Z4764 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1768,Z5475,Z1768,Z1768⟩,⟨Z2602,(R Z6845 u28 28),Z2602,Z2602⟩⟩,⟨⟨(R u71 Z370 71),Z4002,(R Z7748 u28 28),(R u71 Z370 71)⟩,⟨Z1079,Z4970,Z1079,Z1079⟩,⟨Z1908,(R (R Z5625 u96 96) u112 112),Z1908,Z1908⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6975,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z531,(R Z4226 u112 112),Z531,Z531⟩,⟨(R u121 Z1279 121),(R (R Z5117 u84 84) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5770 u112 112),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3321,Z7153,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3550,Z7415,(R u1 Z42 1)⟩,⟨(R u7 Z725 7),(R Z4562 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),Z5263,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6766,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨Z296,Z3780,Z7613,Z296⟩,⟨Z919,(R Z4846 u120 120),Z919,Z919⟩,⟨Z1808,(R Z5501 u124 124),Z1808,Z1808⟩,⟨Z2645,Z6869,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z428 65),(R Z4070 u96 96),Z7800,(R u65 Z428 65)⟩,⟨Z1129,Z5017,Z1129,Z1129⟩,⟨(R u54 Z1940 54),(R (R Z5648 u96 96) u124 124),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R Z2874 u120 120),(R Z7014 u52 52),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z574,(R Z4342 u112 112),Z574,Z574⟩,⟨(R Z1363 u28 28),(R Z5144 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2117 121),(R Z5809 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3372,Z7195,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3616,(R (R Z7451 u28 28) u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z771,(R Z4655 u112 112),Z771,Z771⟩,⟨Z1712,(R Z5289 u120 120),Z1712,Z1712⟩,⟨(R u127 Z2439 127),Z6792,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 Z321 71),Z3841,(R Z7687 u52 52),(R u71 Z321 71)⟩,⟨(R Z964 u84 84),(R Z4896 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1847,Z5553,Z1847,Z1847⟩,⟨Z2664,Z6893,Z2664,Z2664⟩⟩,⟨⟨Z470,(R Z4114 u124 124),Z470,Z470⟩,⟨(R u71 Z1169 71),(R Z5048 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),Z5693,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z7059,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u108 Z592 108),(R Z4409 u120 120),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1388,(R (R Z5173 u84 84) u112 112),Z1388,Z1388⟩,⟨(R u108 Z2177 108),(R (R Z5841 u112 112) u124 124),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3418,Z7247,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3470,Z7286,(R u1 Z12 1)⟩,⟨Z650,Z4470,Z650,Z650⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5222 u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2226,Z6725,Z2226,Z2226⟩⟩,⟨⟨Z189,Z3665,(R Z7520 u52 52),Z189⟩,⟨(R u1 Z817 1),(R Z4714 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1755,(R Z5439 u96 96),Z1755,Z1755⟩,⟨(R u121 Z2544 121),(R Z6829 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3935,(R Z7725 u52 52),(R u7 Z342 7)⟩,⟨Z1054,(R Z4930 u112 112),Z1054,Z1054⟩,⟨Z1873,(R Z5608 u96 96),Z1873,Z1873⟩,⟨(R (R Z2769 u118 118) u125 125),Z6933,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z509,Z4194,Z509,Z509⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5098 u84 84),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2041,Z5739,Z2041,Z2041⟩,⟨(R u128 (R u127 Z3244 127) 128),Z7123,(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3512,Z7370,(R u65 Z29 65)⟩,⟨(R (R Z703 u94 94) u110 110),(R Z4502 u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u127 Z1595 127),(R (R Z5244 u96 96) u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2295,(R Z6746 u52 52),Z2295,Z2295⟩⟩,⟨⟨Z269,Z3739,Z7587,Z269⟩,⟨(R Z885 u26 26),Z4780,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1779,Z5482,Z1779,Z1779⟩,⟨(R (R Z2612 u118 118) u122 122),Z6849,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),Z4018,(R Z7754 u28 28),(R u1 Z392 1)⟩,⟨Z1088,Z4975,Z1088,Z1088⟩,⟨Z1919,(R (R Z5632 u96 96) u112 112),Z1919,Z1919⟩,⟨Z2831,Z6985,Z2831,Z2831⟩⟩,⟨⟨Z541,Z4237,Z541,Z541⟩,⟨(R u90 Z1322 90),(R (R Z5121 u84 84) u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5777 u124 124),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3328,Z7158,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3579,Z7427,(R u65 Z63 65)⟩,⟨(R u71 Z740 71),(R Z4578 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1678 1),Z5268,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2401,(R Z6777 u52 52),Z2401,Z2401⟩⟩,⟨⟨(R u7 Z305 7),Z3821,Z7624,(R u7 Z305 7)⟩,⟨Z926,(R Z4857 u124 124),Z926,Z926⟩,⟨Z1816,(R Z5515 u96 96),Z1816,Z1816⟩,⟨Z2649,Z6877,Z2649,Z2649⟩⟩,⟨⟨Z440,Z4078,(R Z7817 u52 52),Z440⟩,⟨(R u7 Z1139 7),(R Z5027 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,Z5659,Z1957,Z1957⟩,⟨(R u57 Z2939 57),Z7028,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z578,(R Z4359 u120 120),Z578,Z578⟩,⟨Z1369,(R (R Z5154 u84 84) u120 120),Z1369,Z1369⟩,⟨(R u121 Z2125 121),(R Z5818 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3378,Z7201,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3620,Z7463,(R u71 (R u65 Z125 65) 71)⟩,⟨Z778,(R (R Z4663 u112 112) u120 120),Z778,Z778⟩,⟨Z1726,(R Z5294 u112 112),Z1726,Z1726⟩,⟨(R Z2449 u112 112),(R Z6804 u52 52),(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u71 Z326 71),Z3860,(R Z7692 u28 28),(R u71 Z326 71)⟩,⟨Z969,(R Z4907 u84 84),Z969,Z969⟩,⟨Z1851,(R Z5563 u120 120),Z1851,Z1851⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z6898,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u90 Z478 90),(R Z4130 u84 84),(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R u71 Z1175 71),(R Z5058 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),(R Z5699 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3021 57),Z7071,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z609,(R Z4426 u96 96),Z609,Z609⟩,⟨Z1392,(R (R Z5180 u84 84) u120 120),Z1392,Z1392⟩,⟨Z2204,(R Z5854 u120 120),Z2204,Z2204⟩,⟨Z3427,(R Z7252 u28 28),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,Z7298,(R u1 Z16 1)⟩,⟨Z654,Z4482,Z654,Z654⟩,⟨Z1554,Z5229,Z1554,Z1554⟩,⟨Z2234,Z6731,Z2234,Z2234⟩⟩,⟨⟨Z194,Z3691,Z7532,Z194⟩,⟨(R u65 Z840 65),Z4745,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1759,(R Z5451 u120 120),Z1759,Z1759⟩,⟨(R u121 Z2551 121),Z6836,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z3963 u120 120),(R Z7734 u28 28),(R u71 Z362 71)⟩,⟨Z1067,(R Z4935 u124 124),Z1067,Z1067⟩,⟨Z1894,(R Z5613 u96 96),Z1894,Z1894⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6939,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z518,Z4206,Z518,Z518⟩,⟨(R u57 Z1254 57),(R Z5104 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2048,(R Z5747 u120 120),Z2048,Z2048⟩,⟨(R u127 Z3254 127),(R (R Z7135 u28 28) u52 52),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3522,Z7398,(R u65 Z33 65)⟩,⟨(R u7 Z710 7),Z4518,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,Z5253,Z1614,Z1614⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6754 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨Z288,Z3756,(R Z7594 u28 28),Z288⟩,⟨Z897,Z4809,Z897,Z897⟩,⟨Z1790,(R Z5490 u112 112),Z1790,Z1790⟩,⟨Z2633,Z6858,Z2633,Z2633⟩⟩,⟨⟨(R u1 Z402 1),Z4033,(R Z7762 u28 28),(R u1 Z402 1)⟩,⟨Z1105,(R Z4987 u96 96),Z1105,Z1105⟩,⟨Z1924,(R (R (R Z5636 u96 96) u112 112) u124 124),Z1924,Z1924⟩,⟨(R Z2850 u63 63),(R Z6994 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z546,(R Z4244 u120 120),Z546,Z546⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5129 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u57 Z2089 57),(R (R Z5786 u120 120) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3339,Z7179,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3595,Z7439,(R u65 Z67 65)⟩,⟨(R u71 Z748 71),(R Z4610 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),(R Z5274 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2406,(R Z6783 u28 28),Z2406,Z2406⟩⟩,⟨⟨(R u7 Z312 7),Z3825,Z7642,(R u7 Z312 7)⟩,⟨Z938,Z4879,Z938,Z938⟩,⟨Z1822,(R Z5529 u120 120),Z1822,Z1822⟩,⟨Z2656,Z6885,Z2656,Z2656⟩⟩,⟨⟨(R Z461 u26 26),Z4092,(R Z7832 u52 52),(R Z461 u26 26)⟩,⟨(R u7 Z1146 7),(R Z5037 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5669 u120 120),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2946 57),Z7042,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u108 Z582 108),Z4374,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1375,(R (R Z5162 u84 84) u120 120),Z1375,Z1375⟩,⟨Z2136,(R Z5826 u124 124),Z2136,Z2136⟩,⟨Z3385,(R Z7217 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z155,Z3635,(R Z7472 u52 52),Z155⟩,⟨Z783,Z4680,Z783,Z783⟩,⟨Z1739,(R Z5300 u120 120),Z1739,Z1739⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6809,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z3864,(R Z7703 u52 52),(R u71 Z330 71)⟩,⟨Z982,(R (R Z4914 u84 84) u112 112),Z982,Z982⟩,⟨(R u108 Z1855 108),(R (R Z5570 u112 112) u124 124),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),Z6909,(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u90 Z482 90),(R (R Z4138 u84 84) u96 96),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1193,(R Z5062 u84 84),Z1193,Z1193⟩,⟨(R u71 Z2012 71),Z5711,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3034 57),Z7075,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z625,(R Z4438 u96 96),Z625,Z625⟩,⟨Z1447,(R (R Z5188 u84 84) u124 124),Z1447,Z1447⟩,⟨Z2209,(R (R Z5860 u120 120) u124 124),Z2209,Z2209⟩,⟨Z3441,(R Z7263 u52 52),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R Z7305 u52 52),(R u65 Z20 65)⟩,⟨(R (R Z676 u30 30) u46 46),Z4490,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1559,(R Z5236 u96 96),Z1559,Z1559⟩,⟨(R u108 Z2272 108),Z6737,(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3713,Z7547,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z849 65),(R (R Z4755 u84 84) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,Z5467,Z1763,Z1763⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6840 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z366 71),Z3982,(R Z7741 u28 28),(R u71 Z366 71)⟩,⟨Z1074,Z4962,Z1074,Z1074⟩,⟨Z1900,(R Z5619 u96 96),Z1900,Z1900⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z6957 u52 52),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z523,Z4212,Z523,Z523⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5109 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2054,(R Z5759 u124 124),Z2054,Z2054⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7146,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3531,Z7406,(R u1 Z37 1)⟩,⟨(R u7 Z719 7),Z4540,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5259,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2334,Z6761,Z2334,Z2334⟩⟩,⟨⟨Z292,Z3760,Z7605,Z292⟩,⟨Z909,(R Z4834 u96 96),Z909,Z909⟩,⟨Z1796,Z5495,Z1796,Z1796⟩,⟨Z2640,Z6864,Z2640,Z2640⟩⟩,⟨⟨(R u65 Z421 65),(R Z4050 u84 84),(R Z7780 u52 52),(R u65 Z421 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z4999 u120 120),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u54 Z1930 54),(R (R Z5641 u96 96) u124 124),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u127 Z2865 127),Z7004,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z557,Z4326,Z557,Z557⟩,⟨Z1355,(R (R Z5135 u84 84) u120 120),Z1355,Z1355⟩,⟨(R u57 Z2097 57),(R (R Z5800 u112 112) u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3353,Z7191,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3611,(R Z7445 u28 28),(R u65 Z71 65)⟩,⟨Z758,(R Z4642 u124 124),Z758,Z758⟩,⟨(R u65 Z1701 65),(R Z5283 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2425 u63 63),Z6787,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u7 Z317 7),Z3835,(R Z7665 u52 52),(R u7 Z317 7)⟩,⟨Z943,(R (R Z4886 u112 112) u120 120),Z943,Z943⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5539 u120 120),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2660,Z6889,Z2660,Z2660⟩⟩,⟨⟨(R Z465 u26 26),Z4106,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u71 Z1161 71),Z5042,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1981 7),Z5681,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z7050,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4394 u112 112),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1381,(R Z5168 u84 84),Z1381,Z1381⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5835 u120 120) u124 124),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3412,Z7240,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z160,Z3645,(R Z7491 u28 28),Z160⟩,⟨(R Z805 u96 96),(R Z4686 u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1744,(R Z5305 u124 124),Z1744,Z1744⟩,⟨(R u57 Z2518 57),Z6813,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z334,Z3881,Z7711,Z334⟩,⟨Z1023,(R (R Z4919 u84 84) u124 124),Z1023,Z1023⟩,⟨(R u108 Z1859 108),(R Z5578 u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2735,(R Z6915 u52 52),Z2735,Z2735⟩⟩,⟨⟨(R u90 Z486 90),(R Z4154 u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1200,(R (R Z5066 u84 84) u112 112),Z1200,Z1200⟩,⟨(R u71 Z2019 71),(R Z5722 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3058 121),Z7088,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z631,(R Z4447 u96 96),Z631,Z631⟩,⟨(R (R Z1470 u30 30) u61 61),Z5211,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2217 108),Z6713,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3447,(R Z7270 u52 52),Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,Z7278,(R u1 Z5 1)⟩,⟨Z646,(R (R Z4458 u96 96) u120 120),Z646,Z646⟩,⟨Z1487,Z5218,Z1487,Z1487⟩,⟨(R u108 Z2223 108),(R Z6721 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩⟩,⟨⟨Z166,Z3658,(R Z7512 u28 28),Z166⟩,⟨(R (R Z810 u96 96) u112 112),(R Z4703 u124 124),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1752,(R Z5428 u120 120),Z1752,Z1752⟩,⟨(R u121 Z2538 121),Z6822,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z3923 u96 96),Z7717,(R u7 Z339 7)⟩,⟨Z1049,Z4927,Z1049,Z1049⟩,⟨(R u108 Z1864 108),(R Z5602 u96 96),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2764,Z6924,Z2764,Z2764⟩⟩,⟨⟨Z500,(R Z4176 u84 84),Z500,Z500⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5091 u84 84),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2035,(R Z5734 u112 112),Z2035,Z2035⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7105 u52 52),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3506,(R Z7355 u28 28),(R u65 Z26 65)⟩,⟨(R Z699 u94 94),Z4498,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1591,(R Z5241 u96 96),Z1591,Z1591⟩,⟨(R (R u108 Z2292 108) u124 124),Z6742,(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩⟩,⟨⟨Z247,Z3733,Z7583,Z247⟩,⟨Z859,Z4773,Z859,Z859⟩,⟨Z1770,Z5476,Z1770,Z1770⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R Z6846 u28 28) u52 52),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨Z386,Z4006,(R Z7749 u28 28),Z386⟩,⟨(R u54 Z1080 54),Z4971,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1909,(R Z5626 u96 96),Z1909,Z1909⟩,⟨Z2825,Z6976,Z2825,Z2825⟩⟩,⟨⟨Z535,Z4232,Z535,Z535⟩,⟨(R u121 Z1280 121),(R (R Z5118 u84 84) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2078 u112 112),(R (R Z5771 u112 112) u120 120),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3323,Z7155,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,Z7416,(R u1 Z43 1)⟩,⟨(R u71 Z733 71),Z4566,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),Z5264,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6771,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨Z298,Z3786,Z7615,Z298⟩,⟨Z921,Z4853,Z921,Z921⟩,⟨Z1813,(R Z5503 u120 120),Z1813,Z1813⟩,⟨Z2646,(R Z6872 u52 52),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z430 65),(R Z4072 u96 96),(R Z7801 u52 52),(R u65 Z430 65)⟩,⟨(R u7 Z1132 7),(R Z5018 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u54 Z1943 54),(R (R (R Z5650 u96 96) u120 120) u124 124),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2888,Z7017,Z2888,Z2888⟩⟩,⟨⟨Z575,Z4351,Z575,Z575⟩,⟨(R Z1364 u28 28),(R (R Z5145 u84 84) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2119 121),(R Z5811 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3373,Z7197,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3617,Z7454,(R u7 (R u1 Z100 1) 7)⟩,⟨Z773,(R Z4658 u112 112),Z773,Z773⟩,⟨Z1713,(R Z5290 u124 124),Z1713,Z1713⟩,⟨Z2440,(R Z6796 u28 28),Z2440,Z2440⟩⟩,⟨⟨(R u71 Z322 71),Z3854,(R Z7688 u28 28),(R u71 Z322 71)⟩,⟨(R Z966 u84 84),(R Z4898 u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1848,Z5555,Z1848,Z1848⟩,⟨Z2665,Z6894,Z2665,Z2665⟩⟩,⟨⟨(R u90 Z472 90),(R Z4116 u124 124),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u71 Z1171 71),(R Z5049 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),Z5694,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7060,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z593,(R Z4410 u120 120),Z593,Z593⟩,⟨Z1389,(R (R (R Z5175 u84 84) u112 112) u120 120),Z1389,Z1389⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5845 u112 112) u124 124),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3422,(R Z7248 u28 28),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3471,(R Z7292 u52 52),(R u1 Z13 1)⟩,⟨Z651,Z4472,Z651,Z651⟩,⟨(R (R Z1498 u94 94) u125 125),Z5224,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2230,Z6726,Z2230,Z2230⟩⟩,⟨⟨(R Z190 u84 84),Z3666,(R Z7524 u28 28),(R Z190 u84 84)⟩,⟨(R u1 Z823 1),(R (R Z4722 u120 120) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1756,(R (R Z5440 u96 96) u120 120),Z1756,Z1756⟩,⟨(R u121 Z2547 121),Z6831,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3939,(R Z7730 u52 52),(R u7 Z343 7)⟩,⟨Z1056,Z4931,Z1056,Z1056⟩,⟨Z1879,(R Z5609 u96 96),Z1879,Z1879⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6936 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z512,(R Z4202 u96 96),Z512,Z512⟩,⟨Z1235,(R (R Z5099 u84 84) u120 120),Z1235,Z1235⟩,⟨Z2042,(R Z5740 u120 120),Z2042,Z2042⟩,⟨(R u128 (R u127 Z3245 127) 128),(R Z7126 u52 52),(R u128 (R u127 Z3245 127) 128),(R u128 (R u127 Z3245 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,Z7377,(R u65 Z30 65)⟩,⟨(R (R Z704 u94 94) u110 110),(R Z4503 u120 120),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u127 Z1597 127),(R (R Z5245 u96 96) u124 124),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2310,Z6747,Z2310,Z2310⟩⟩,⟨⟨Z270,Z3741,(R Z7589 u28 28),Z270⟩,⟨Z887,(R Z4781 u120 120),Z887,Z887⟩,⟨Z1787,(R Z5485 u120 120),Z1787,Z1787⟩,⟨Z2613,Z6851,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z395 1),(R Z4022 u112 112),(R (R Z7757 u28 28) u52 52),(R u1 Z395 1)⟩,⟨(R u54 Z1092 54),(R Z4976 u120 120),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1920,(R (R Z5633 u96 96) u112 112),Z1920,Z1920⟩,⟨Z2832,Z6987,Z2832,Z2832⟩⟩,⟨⟨Z543,Z4238,Z543,Z543⟩,⟨(R u90 Z1328 90),(R (R (R Z5124 u84 84) u96 96) u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5780 u120 120),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3333,(R Z7165 u52 52),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R Z7432 u52 52),(R u65 Z64 65)⟩,⟨(R u71 Z742 71),(R Z4582 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1680,(R Z5270 u112 112),Z1680,Z1680⟩,⟨Z2402,Z6779,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z306 7),Z3822,(R Z7625 u52 52),(R u7 Z306 7)⟩,⟨Z928,Z4864,Z928,Z928⟩,⟨Z1817,(R (R Z5518 u96 96) u120 120),Z1817,Z1817⟩,⟨Z2651,(R Z6881 u52 52),Z2651,Z2651⟩⟩,⟨⟨Z447,Z4082,(R Z7821 u52 52),Z447⟩,⟨(R u7 Z1141 7),Z5030,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1963,(R Z5660 u120 120),Z1963,Z1963⟩,⟨(R u57 Z2940 57),(R Z7029 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u108 Z579 108),(R Z4362 u124 124),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1370,(R (R Z5155 u84 84) u124 124),Z1370,Z1370⟩,⟨(R u121 Z2126 121),(R (R Z5821 u112 112) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3380,Z7208,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3627,(R Z7466 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z779,(R (R Z4666 u112 112) u124 124),Z779,Z779⟩,⟨Z1729,(R (R Z5295 u112 112) u120 120),Z1729,Z1729⟩,⟨Z2463,Z6806,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z327 71),Z3861,(R Z7694 u28 28),(R u71 Z327 71)⟩,⟨Z971,(R (R Z4908 u84 84) u96 96),Z971,Z971⟩,⟨(R u108 Z1852 108),(R Z5566 u112 112),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6899 u52 52),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z479,(R Z4131 u84 84),Z479,Z479⟩,⟨Z1177,(R Z5059 u84 84),Z1177,Z1177⟩,⟨(R u7 Z1997 7),(R Z5702 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),(R Z7072 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z615,(R Z4430 u96 96),Z615,Z615⟩,⟨Z1393,(R (R Z5181 u84 84) u124 124),Z1393,Z1393⟩,⟨Z2206,(R Z5855 u124 124),Z2206,Z2206⟩,⟨Z3428,(R Z7254 u28 28),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3491,Z7299,(R u1 Z17 1)⟩,⟨Z657,Z4484,Z657,Z657⟩,⟨Z1555,Z5231,Z1555,Z1555⟩,⟨Z2235,Z6732,Z2235,Z2235⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3696,Z7539,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z843 65),Z4746,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1760,Z5458,Z1760,Z1760⟩,⟨Z2556,(R Z6837 u52 52),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z363 71),(R Z3967 u124 124),(R Z7736 u28 28),(R u71 Z363 71)⟩,⟨Z1070,Z4952,Z1070,Z1070⟩,⟨Z1895,(R (R Z5614 u96 96) u120 120),Z1895,Z1895⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6941,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z519,Z4208,Z519,Z519⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5106 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2049,(R Z5748 u124 124),Z2049,Z2049⟩,⟨(R u127 Z3255 127),Z7138,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3524,Z7400,(R u65 Z34 65)⟩,⟨(R u7 Z713 7),(R Z4526 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5254,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6756,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z289,Z3757,(R (R Z7595 u28 28) u52 52),Z289⟩,⟨(R u90 Z899 90),Z4821,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1791,(R (R Z5491 u112 112) u120 120),Z1791,Z1791⟩,⟨(R Z2634 u52 52),Z6860,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u1 Z405 1),Z4036,(R (R Z7766 u28 28) u52 52),(R u1 Z405 1)⟩,⟨Z1108,(R (R Z4988 u96 96) u120 120),Z1108,Z1108⟩,⟨Z1925,(R Z5638 u96 96),Z1925,Z1925⟩,⟨(R Z2851 u63 63),(R Z6996 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z547,(R Z4246 u124 124),Z547,Z547⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5130 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u57 Z2091 57),(R Z5793 u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3341,Z7181,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3606,Z7441,(R u65 Z68 65)⟩,⟨(R u71 Z749 71),(R Z4614 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),(R Z5278 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2408,Z6784,Z2408,Z2408⟩⟩,⟨⟨(R u7 Z314 7),Z3829,(R Z7645 u28 28),(R u7 Z314 7)⟩,⟨Z940,(R Z4883 u112 112),Z940,Z940⟩,⟨Z1825,(R Z5535 u112 112),Z1825,Z1825⟩,⟨Z2657,Z6886,Z2657,Z2657⟩⟩,⟨⟨Z462,(R Z4094 u112 112),(R Z7846 u52 52),Z462⟩,⟨(R u7 Z1148 7),(R Z5038 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5670 u124 124),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2947 57),(R Z7043 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 Z585 108),Z4376,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1376,(R (R Z5163 u84 84) u124 124),Z1376,Z1376⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5829 u120 120),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3386,Z7220,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z156,Z3639,Z7474,Z156⟩,⟨Z784,(R Z4681 u120 120),Z784,Z784⟩,⟨Z1740,(R Z5301 u124 124),Z1740,Z1740⟩,⟨Z2507,Z6810,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z331 71),Z3866,Z7705,(R u71 Z331 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4915 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1856,Z5573,Z1856,Z1856⟩,⟨Z2719,Z6910,Z2719,Z2719⟩⟩,⟨⟨(R u90 Z483 90),(R Z4142 u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1195,(R Z5063 u84 84),Z1195,Z1195⟩,⟨(R u71 Z2013 71),Z5713,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7077,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z626,(R Z4440 u96 96),Z626,Z626⟩,⟨Z1458,(R (R (R Z5190 u84 84) u120 120) u124 124),Z1458,Z1458⟩,⟨(R Z2210 u44 44),(R Z5863 u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3443,Z7265,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,Z7325,(R u65 Z21 65)⟩,⟨(R (R Z678 u30 30) u46 46),Z4491,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1564,(R Z5237 u96 96),Z1564,Z1564⟩,⟨(R u108 Z2277 108),(R Z6738 u28 28),(R u108 Z2277 108),(R u108 Z2277 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3715,Z7549,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z851 65),(R Z4756 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1764,Z5469,Z1764,Z1764⟩,⟨Z2589,(R Z6841 u28 28),Z2589,Z2589⟩⟩,⟨⟨(R u71 Z367 71),Z3990,(R Z7743 u28 28),(R u71 Z367 71)⟩,⟨Z1075,(R Z4963 u120 120),Z1075,Z1075⟩,⟨Z1902,(R Z5620 u96 96),Z1902,Z1902⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6964,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z525,Z4214,Z525,Z525⟩,⟨(R u121 Z1274 121),(R Z5111 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2055,(R Z5765 u120 120),Z2055,Z2055⟩,⟨Z3317,Z7147,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R Z7409 u52 52),(R u1 Z38 1)⟩,⟨(R u7 Z720 7),(R Z4542 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5260,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2336,(R Z6762 u52 52),Z2336,Z2336⟩⟩,⟨⟨Z293,Z3762,Z7607,Z293⟩,⟨(R u90 Z910 90),(R (R Z4835 u96 96) u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1797,(R Z5496 u120 120),Z1797,Z1797⟩,⟨Z2642,Z6866,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z422 65),Z4062,(R Z7789 u52 52),(R u65 Z422 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5002,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1931,(R (R Z5644 u96 96) u120 120),Z1931,Z1931⟩,⟨(R u127 Z2866 127),(R Z7007 u52 52),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4330,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1358,(R (R Z5136 u84 84) u124 124),Z1358,Z1358⟩,⟨(R u57 Z2099 57),(R Z5804 u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3355,(R Z7192 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z87,Z3613,(R Z7446 u28 28),Z87⟩,⟨Z761,(R Z4644 u124 124),Z761,Z761⟩,⟨(R u65 Z1703 65),Z5286,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2426 u63 63),Z6788,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 Z318 71),Z3837,Z7667,(R u71 Z318 71)⟩,⟨Z956,Z4890,Z956,Z956⟩,⟨(R (R Z1844 u44 44) u52 52),Z5545,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2661,Z6890,Z2661,Z2661⟩⟩,⟨⟨(R Z466 u26 26),Z4108,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u71 Z1163 71),Z5043,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1984 7),(R Z5684 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),(R Z7051 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z589,(R Z4396 u112 112),Z589,Z589⟩,⟨Z1384,(R (R Z5169 u84 84) u120 120),Z1384,Z1384⟩,⟨(R u108 Z2164 108),(R Z5838 u112 112),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3413,Z7241,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z161,Z3647,Z7494,Z161⟩,⟨(R Z806 u112 112),Z4695,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1746,(R Z5307 u120 120),Z1746,Z1746⟩,⟨(R u57 Z2521 57),Z6815,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z335 7),Z3895,Z7712,(R u7 Z335 7)⟩,⟨Z1032,Z4922,Z1032,Z1032⟩,⟨Z1860,(R Z5581 u120 120),Z1860,Z1860⟩,⟨Z2738,Z6919,Z2738,Z2738⟩⟩,⟨⟨Z488,(R (R Z4162 u84 84) u112 112),Z488,Z488⟩,⟨Z1203,(R Z5067 u84 84),Z1203,Z1203⟩,⟨(R u71 Z2021 71),(R Z5723 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3059 121),Z7090,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z632,(R Z4450 u96 96),Z632,Z632⟩,⟨(R (R Z1471 u30 30) u61 61),Z5214,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2219 108),Z6715,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3449,Z7272,Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3458,Z7284,(R u1 Z6 1)⟩,⟨Z647,(R (R Z4462 u96 96) u124 124),Z647,Z647⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5219 u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u108 Z2224 108),Z6723,(R u108 Z2224 108),(R u108 Z2224 108)⟩⟩,⟨⟨Z185,Z3661,Z7515,Z185⟩,⟨Z811,(R Z4710 u120 120),Z811,Z811⟩,⟨Z1753,(R Z5434 u96 96),Z1753,Z1753⟩,⟨(R u121 Z2541 121),Z6824,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3927,Z7718,(R u7 Z340 7)⟩,⟨Z1051,Z4928,Z1051,Z1051⟩,⟨Z1867,(R Z5604 u96 96),Z1867,Z1867⟩,⟨(R (R Z2766 u118 118) u125 125),Z6925,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z503,(R (R Z4178 u84 84) u120 120),Z503,Z503⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5095 u84 84) u112 112),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2036,(R (R Z5735 u112 112) u120 120),Z2036,Z2036⟩,⟨(R u128 (R u127 Z3242 127) 128),Z7111,(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3508,(R Z7357 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z701 u94 94) u110 110),Z4500,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u127 Z1592 127),(R Z5242 u96 96),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R (R u108 Z2293 108) u112 112) u124 124),Z6743,(R (R (R u108 Z2293 108) u112 112) u124 124),(R (R (R u108 Z2293 108) u112 112) u124 124)⟩⟩,⟨⟨Z267,Z3735,Z7585,Z267⟩,⟨Z864,(R Z4777 u112 112),Z864,Z864⟩,⟨Z1771,(R Z5478 u120 120),Z1771,Z1771⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6847 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨Z387,Z4010,(R Z7751 u28 28),Z387⟩,⟨Z1082,Z4973,Z1082,Z1082⟩,⟨Z1911,(R (R Z5629 u96 96) u120 120),Z1911,Z1911⟩,⟨Z2826,(R Z6980 u52 52),Z2826,Z2826⟩⟩,⟨⟨Z538,Z4234,Z538,Z538⟩,⟨(R u90 Z1316 90),(R (R Z5119 u84 84) u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2079 u120 120),(R (R Z5772 u112 112) u124 124),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3326,(R Z7156 u52 52),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,Z7418,(R u1 Z44 1)⟩,⟨(R u71 Z736 71),Z4570,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1674 1),(R Z5265 u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6772,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z3789,(R Z7616 u52 52),(R u7 Z302 7)⟩,⟨Z922,Z4855,Z922,Z922⟩,⟨Z1814,(R (R Z5506 u120 120) u124 124),Z1814,Z1814⟩,⟨Z2647,Z6875,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z431 65),Z4074,(R Z7806 u52 52),(R u65 Z431 65)⟩,⟨(R u7 Z1135 7),(R Z5019 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1951,Z5655,Z1951,Z1951⟩,⟨(R u54 Z2894 54),Z7019,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R u108 Z576 108),(R Z4357 u120 120),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1365 u28 28),(R Z5151 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2121 121),(R (R Z5814 u120 120) u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3375,Z7199,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3618,(R Z7459 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨Z774,(R Z4660 u112 112),Z774,Z774⟩,⟨Z1723,(R Z5292 u112 112),Z1723,Z1723⟩,⟨(R u127 Z2444 127),Z6799,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 Z324 71),Z3858,(R Z7689 u28 28),(R u71 Z324 71)⟩,⟨(R Z967 u84 84),(R (R Z4901 u120 120) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z1849 108),(R Z5556 u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2695,Z6895,Z2695,Z2695⟩⟩,⟨⟨Z473,(R Z4122 u84 84),Z473,Z473⟩,⟨(R u71 Z1172 71),(R Z5051 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),(R Z5695 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z7061,Z3018,Z3018⟩⟩,⟨⟨Z599,(R Z4414 u124 124),Z599,Z599⟩,⟨Z1390,(R (R (R Z5176 u84 84) u112 112) u124 124),Z1390,Z1390⟩,⟨Z2189,(R (R Z5847 u112 112) u120 120),Z2189,Z2189⟩,⟨Z3424,(R Z7249 u28 28),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3472,Z7294,(R u1 Z14 1)⟩,⟨Z652,Z4474,Z652,Z652⟩,⟨(R Z1499 u125 125),Z5225,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2232,Z6728,Z2232,Z2232⟩⟩,⟨⟨(R Z191 u84 84),Z3670,(R Z7526 u28 28),(R Z191 u84 84)⟩,⟨(R u1 Z825 1),(R Z4733 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1757,(R (R Z5441 u96 96) u124 124),Z1757,Z1757⟩,⟨(R u121 Z2548 121),Z6832,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z3947 u112 112),(R Z7732 u52 52),(R u7 Z344 7)⟩,⟨Z1058,Z4933,Z1058,Z1058⟩,⟨Z1883,(R Z5611 u96 96),Z1883,Z1883⟩,⟨(R Z2771 u125 125),Z6937,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z514,(R Z4203 u96 96),Z514,Z514⟩,⟨(R u57 Z1248 57),(R (R Z5102 u84 84) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2044,(R Z5741 u124 124),Z2044,Z2044⟩,⟨(R u128 (R u127 Z3246 127) 128),(R Z7130 u28 28),(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3519,Z7378,(R u65 Z31 65)⟩,⟨Z705,(R Z4504 u120 120),Z705,Z705⟩,⟨(R u127 Z1598 127),Z5247,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6749,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨Z286,Z3750,(R Z7590 u28 28),Z286⟩,⟨(R Z888 u26 26),(R Z4782 u124 124),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1788,(R Z5486 u124 124),Z1788,Z1788⟩,⟨Z2629,(R Z6854 u52 52),Z2629,Z2629⟩⟩,⟨⟨(R u1 Z398 1),Z4026,(R Z7760 u28 28),(R u1 Z398 1)⟩,⟨(R Z1097 u30 30),(R Z4985 u96 96),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1921,(R (R Z5634 u96 96) u112 112),Z1921,Z1921⟩,⟨Z2848,(R Z6990 u52 52),Z2848,Z2848⟩⟩,⟨⟨Z544,Z4240,Z544,Z544⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R Z5125 u84 84) u96 96) u124 124),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2083,(R Z5781 u124 124),Z2083,Z2083⟩,⟨Z3335,Z7173,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,(R Z7434 u28 28),(R u65 Z65 65)⟩,⟨(R u71 Z745 71),(R Z4594 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),Z5271,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2403,Z6780,Z2403,Z2403⟩⟩,⟨⟨(R u7 Z308 7),Z3823,Z7636,(R u7 Z308 7)⟩,⟨Z932,Z4870,Z932,Z932⟩,⟨Z1818,Z5521,Z1818,Z1818⟩,⟨Z2652,(R Z6883 u52 52),Z2652,Z2652⟩⟩,⟨⟨Z453,Z4084,(R Z7825 u52 52),Z453⟩,⟨(R u7 Z1143 7),(R Z5034 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5661 u124 124),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2941 57),Z7030,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z580,(R Z4364 u124 124),Z580,Z580⟩,⟨Z1372,(R (R Z5158 u84 84) u112 112),Z1372,Z1372⟩,⟨(R u121 Z2128 121),Z5823,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3382,Z7210,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3632,Z7469,(R u71 (R u65 Z127 65) 71)⟩,⟨Z780,Z4675,Z780,Z780⟩,⟨Z1735,(R (R Z5296 u112 112) u124 124),Z1735,Z1735⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6807,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z3862,(R (R Z7695 u28 28) u52 52),(R u71 Z328 71)⟩,⟨Z973,(R Z4910 u84 84),Z973,Z973⟩,⟨(R u108 Z1853 108),(R Z5568 u112 112),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2716 u84 84) u124 124),Z6900,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨(R u90 Z480 90),(R Z4134 u84 84),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1182,(R (R Z5060 u84 84) u96 96),Z1182,Z1182⟩,⟨(R u71 Z2007 71),(R (R Z5705 u120 120) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3032 57),Z7073,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z620,(R Z4432 u96 96),Z620,Z620⟩,⟨(R u90 Z1423 90),(R (R Z5185 u84 84) u124 124),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2207,(R Z5857 u120 120),Z2207,Z2207⟩,⟨Z3430,(R (R Z7255 u28 28) u52 52),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,Z7300,(R u1 Z18 1)⟩,⟨Z663,(R Z4486 u112 112),Z663,Z663⟩,⟨Z1556,(R Z5232 u120 120),Z1556,Z1556⟩,⟨Z2241,Z6733,Z2241,Z2241⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3708,Z7541,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z845 65),Z4747,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,Z5460,Z1761,Z1761⟩,⟨Z2560,Z6838,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z364 71),Z3974,(R Z7738 u28 28),(R u71 Z364 71)⟩,⟨Z1072,Z4955,Z1072,Z1072⟩,⟨Z1897,(R Z5617 u96 96),Z1897,Z1897⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6952,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z520,Z4209,Z520,Z520⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5107 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2052,(R (R Z5750 u120 120) u124 124),Z2052,Z2052⟩,⟨(R u127 Z3256 127),(R Z7143 u52 52),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z35,Z3527,Z7403,Z35⟩,⟨(R u7 Z714 7),Z4532,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5255 u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2321 u61 61),Z6757,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨Z290,Z3758,Z7598,Z290⟩,⟨(R u90 Z907 90),Z4822,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1793,(R (R Z5492 u112 112) u124 124),Z1793,Z1793⟩,⟨(R Z2635 u52 52),(R Z6861 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4038 u120 120),Z7776,(R u65 Z415 65)⟩,⟨Z1114,(R (R Z4989 u96 96) u124 124),Z1114,Z1114⟩,⟨(R u54 Z1927 54),(R Z5639 u96 96),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u127 Z2862 127),(R (R Z6999 u28 28) u52 52),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z548,Z4316,Z548,Z548⟩,⟨Z1341,(R (R Z5131 u84 84) u112 112),Z1341,Z1341⟩,⟨(R u57 Z2093 57),(R Z5794 u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3351,(R Z7186 u52 52),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3609,(R Z7442 u52 52),(R u65 Z69 65)⟩,⟨(R u71 Z751 71),Z4631,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),Z5281,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2412,Z6785,Z2412,Z2412⟩⟩,⟨⟨(R u7 Z315 7),Z3830,(R Z7647 u28 28),(R u7 Z315 7)⟩,⟨Z941,(R Z4884 u112 112),Z941,Z941⟩,⟨Z1831,Z5536,Z1831,Z1831⟩,⟨Z2658,Z6887,Z2658,Z2658⟩⟩,⟨⟨(R Z463 u26 26),Z4098,(R Z463 u26 26),(R Z463 u26 26)⟩,⟨(R u7 Z1149 7),(R (R Z5039 u112 112) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5674,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7046,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z586,Z4382,Z586,Z586⟩,⟨Z1377,(R (R Z5165 u84 84) u112 112),Z1377,Z1377⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5830 u124 124),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3388,Z7222,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z157,Z3642,(R Z7481 u52 52),Z157⟩,⟨Z785,(R Z4682 u120 120),Z785,Z785⟩,⟨Z1741,Z5303,Z1741,Z1741⟩,⟨(R u57 Z2509 57),Z6811,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z332 71),Z3868,Z7707,(R u71 Z332 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4917 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1857,(R Z5574 u120 120),Z1857,Z1857⟩,⟨(R u54 Z2726 54),Z6911,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨Z484,(R Z4143 u84 84),Z484,Z484⟩,⟨Z1197,(R Z5064 u84 84),Z1197,Z1197⟩,⟨(R u71 Z2016 71),(R Z5714 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7079,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z628,(R (R Z4442 u96 96) u112 112),Z628,Z628⟩,⟨Z1461,(R Z5209 u96 96),Z1461,Z1461⟩,⟨(R Z2212 u44 44),(R (R Z5866 u120 120) u124 124),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3445,Z7266,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R Z7341 u52 52),(R u65 Z22 65)⟩,⟨Z679,Z4492,Z679,Z679⟩,⟨Z1574,(R Z5238 u96 96),Z1574,Z1574⟩,⟨(R u108 Z2283 108),Z6739,(R u108 Z2283 108),(R u108 Z2283 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3716,(R Z7550 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z853 65),(R (R Z4761 u84 84) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,(R Z5470 u120 120),Z1765,Z1765⟩,⟨Z2590,(R Z6842 u28 28),Z2590,Z2590⟩⟩,⟨⟨(R u71 Z368 71),Z3994,(R Z7745 u28 28),(R u71 Z368 71)⟩,⟨Z1076,(R Z4966 u96 96),Z1076,Z1076⟩,⟨Z1903,(R (R Z5622 u96 96) u120 120),Z1903,Z1903⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6966,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z526,Z4217,Z526,Z526⟩,⟨(R u121 Z1276 121),(R (R Z5112 u84 84) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2057,(R Z5766 u124 124),Z2057,Z2057⟩,⟨Z3318,(R Z7150 u52 52),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,Z7412,(R u1 Z39 1)⟩,⟨(R u7 Z722 7),Z4554,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R Z5261 u112 112),Z1659,Z1659⟩,⟨Z2339,Z6763,Z2339,Z2339⟩⟩,⟨⟨Z294,Z3763,(R Z7610 u52 52),Z294⟩,⟨(R Z913 u84 84),(R (R Z4836 u96 96) u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1799,(R Z5497 u124 124),Z1799,Z1799⟩,⟨Z2643,(R Z6867 u52 52),Z2643,Z2643⟩⟩,⟨⟨(R u65 Z424 65),Z4064,(R Z7794 u52 52),(R u65 Z424 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5006,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u54 Z1936 54),(R (R Z5645 u96 96) u124 124),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u127 Z2868 127),Z7009,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4334,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1359,(R (R Z5141 u84 84) u112 112),Z1359,Z1359⟩,⟨(R u121 Z2112 121),(R Z5805 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3357,Z7193,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3614,(R Z7448 u28 28),Z88⟩,⟨Z768,(R Z4650 u112 112),Z768,Z768⟩,⟨(R u65 Z1704 65),Z5287,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2427 u63 63),Z6790,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 Z319 71),Z3839,Z7668,(R u71 Z319 71)⟩,⟨Z958,(R Z4891 u120 120),Z958,Z958⟩,⟨Z1845,Z5547,Z1845,Z1845⟩,⟨Z2662,(R Z6891 u28 28),Z2662,Z2662⟩⟩,⟨⟨Z467,(R Z4110 u120 120),Z467,Z467⟩,⟨(R u71 Z1165 71),(R Z5044 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1986 7),(R Z5687 u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),Z7055,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u108 Z590 108),Z4403,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1385,(R (R Z5170 u84 84) u124 124),Z1385,Z1385⟩,⟨(R u108 Z2166 108),(R Z5839 u112 112),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3415,Z7243,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z162,Z3649,Z7496,Z162⟩,⟨(R (R Z807 u96 96) u112 112),(R Z4698 u120 120),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1749,(R Z5308 u124 124),Z1749,Z1749⟩,⟨(R u57 Z2522 57),(R Z6816 u52 52),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z336 7),Z3899,Z7713,(R u7 Z336 7)⟩,⟨Z1044,Z4923,Z1044,Z1044⟩,⟨(R u108 Z1861 108),(R (R Z5584 u120 120) u124 124),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2757,Z6920,Z2757,Z2757⟩⟩,⟨⟨Z493,(R Z4166 u84 84),Z493,Z493⟩,⟨Z1205,(R Z5069 u84 84),Z1205,Z1205⟩,⟨(R u71 Z2022 71),Z5726,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3060 121),Z7096,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z635,(R Z4451 u96 96),Z635,Z635⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5215 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2220 108),Z6716,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3451,Z7273,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3469,(R Z7285 u52 52),(R u1 Z7 1)⟩,⟨Z649,(R (R Z4464 u96 96) u124 124),Z649,Z649⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5220 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u108 Z2225 108),Z6724,(R u108 Z2225 108),(R u108 Z2225 108)⟩⟩,⟨⟨(R Z188 u84 84),Z3663,Z7517,(R Z188 u84 84)⟩,⟨(R u1 Z814 1),(R Z4712 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1754,(R Z5437 u96 96),Z1754,Z1754⟩,⟨(R u121 Z2542 121),(R Z6827 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3931,Z7724,(R u7 Z341 7)⟩,⟨Z1053,Z4929,Z1053,Z1053⟩,⟨Z1871,(R (R Z5605 u96 96) u120 120),Z1871,Z1871⟩,⟨(R (R Z2767 u118 118) u125 125),Z6926,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z506,(R (R Z4182 u84 84) u124 124),Z506,Z506⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5096 u84 84),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2038,Z5738,Z2038,Z2038⟩,⟨(R u128 (R u127 Z3243 127) 128),Z7121,(R u128 (R u127 Z3243 127) 128),(R u128 (R u127 Z3243 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3509,(R (R Z7360 u28 28) u52 52),(R u65 Z28 65)⟩,⟨(R (R Z702 u94 94) u110 110),(R Z4501 u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u127 Z1594 127),(R Z5243 u96 96),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R (R u108 Z2294 108) u112 112) u124 124),Z6745,(R (R (R u108 Z2294 108) u112 112) u124 124),(R (R (R u108 Z2294 108) u112 112) u124 124)⟩⟩,⟨⟨Z268,Z3737,(R Z7586 u52 52),Z268⟩,⟨Z877,Z4778,Z877,Z877⟩,⟨Z1773,(R Z5479 u124 124),Z1773,Z1773⟩,⟨(R (R Z2611 u118 118) u122 122),Z6848,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z389 1),Z4014,(R (R Z7752 u28 28) u52 52),(R u1 Z389 1)⟩,⟨(R u54 Z1083 54),Z4974,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1914,(R (R Z5630 u96 96) u124 124),Z1914,Z1914⟩,⟨Z2828,(R Z6982 u28 28),Z2828,Z2828⟩⟩,⟨⟨Z540,Z4235,Z540,Z540⟩,⟨(R u90 Z1317 90),(R (R (R Z5120 u84 84) u96 96) u112 112),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5776 u120 120),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3327,Z7157,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3577,(R Z7421 u52 52),(R u65 Z62 65)⟩,⟨(R u71 Z739 71),Z4571,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1675 1),(R Z5266 u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2347 u125 125),Z6774,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z3818,Z7618,(R u7 Z304 7)⟩,⟨Z924,(R Z4856 u120 120),Z924,Z924⟩,⟨Z1815,(R Z5513 u96 96),Z1815,Z1815⟩,⟨Z2648,(R Z6876 u52 52),Z2648,Z2648⟩⟩,⟨⟨Z436,Z4076,(R Z7810 u52 52),Z436⟩,⟨(R u7 Z1137 7),Z5023,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1954,Z5657,Z1954,Z1954⟩,⟨(R (R Z2903 u52 52) u64 64),Z7022,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z577,(R Z4358 u120 120),Z577,Z577⟩,⟨Z1368,(R Z5153 u84 84),Z1368,Z1368⟩,⟨(R u121 Z2123 121),(R Z5817 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3376,(R Z7200 u52 52),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3619,Z7461,(R u71 (R u65 Z115 65) 71)⟩,⟨Z777,(R (R Z4662 u112 112) u120 120),Z777,Z777⟩,⟨Z1724,(R Z5293 u112 112),Z1724,Z1724⟩,⟨(R u127 Z2446 127),Z6801,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 Z325 71),Z3859,(R Z7690 u28 28),(R u71 Z325 71)⟩,⟨(R Z968 u84 84),(R Z4904 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1850,Z5560,Z1850,Z1850⟩,⟨(R (R Z2713 u120 120) u124 124),Z6896,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4124 u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u71 Z1174 71),(R (R Z5054 u120 120) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),(R Z5696 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),Z7069,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z605,(R Z4422 u96 96),Z605,Z605⟩,⟨Z1391,(R Z5179 u84 84),Z1391,Z1391⟩,⟨Z2200,(R (R (R Z5850 u112 112) u120 120) u124 124),Z2200,Z2200⟩,⟨Z3425,(R Z7250 u28 28),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3488,(R Z7297 u28 28),(R u1 Z15 1)⟩,⟨Z653,Z4478,Z653,Z653⟩,⟨Z1553,(R Z5228 u112 112),Z1553,Z1553⟩,⟨Z2233,(R Z6729 u52 52),Z2233,Z2233⟩⟩,⟨⟨(R Z192 u84 84),Z3689,(R (R Z7529 u28 28) u52 52),(R Z192 u84 84)⟩,⟨(R u1 Z827 1),Z4737,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1758,Z5448,Z1758,Z1758⟩,⟨(R u121 Z2550 121),Z6834,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3955,(R Z7733 u28 28),(R u71 Z361 71)⟩,⟨Z1064,(R Z4934 u120 120),Z1064,Z1064⟩,⟨Z1893,(R Z5612 u96 96),Z1893,Z1893⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6938,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨Z515,(R Z4204 u96 96),Z515,Z515⟩,⟨(R u57 Z1253 57),(R Z5103 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2047,(R Z5744 u120 120),Z2047,Z2047⟩,⟨(R u128 (R u127 Z3247 127) 128),(R Z7132 u28 28),(R u128 (R u127 Z3247 127) 128),(R u128 (R u127 Z3247 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,Z7380,(R u65 Z32 65)⟩,⟨(R u7 Z707 7),(R Z4506 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1600 u96 96),Z5252,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6753,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨Z287,Z3754,(R Z7592 u28 28),Z287⟩,⟨(R u90 Z895 90),(R Z4806 u112 112),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1789,(R Z5488 u112 112),Z1789,Z1789⟩,⟨Z2632,Z6857,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z401 1),Z4030,(R (R Z7761 u28 28) u52 52),(R u1 Z401 1)⟩,⟨Z1103,(R Z4986 u96 96),Z1103,Z1103⟩,⟨Z1923,(R (R (R Z5635 u96 96) u112 112) u120 120),Z1923,Z1923⟩,⟨(R Z2849 u63 63),(R Z6992 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z545,(R Z4242 u120 120),Z545,Z545⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5127 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u57 Z2086 57),(R Z5783 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3337,(R Z7178 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3593,Z7437,(R u65 Z66 65)⟩,⟨(R u71 Z746 71),Z4603,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),Z5273,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2405,Z6782,Z2405,Z2405⟩⟩,⟨⟨(R u7 Z309 7),Z3824,(R Z7641 u52 52),(R u7 Z309 7)⟩,⟨Z935,Z4877,Z935,Z935⟩,⟨Z1819,Z5526,Z1819,Z1819⟩,⟨Z2655,Z6884,Z2655,Z2655⟩⟩,⟨⟨Z458,Z4086,(R Z7830 u52 52),Z458⟩,⟨(R u7 Z1145 7),(R Z5036 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1973 u118 118),Z5666,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2945 57),Z7038,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4372 u96 96),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1373,(R Z5159 u84 84),Z1373,Z1373⟩,⟨Z2131,(R Z5825 u120 120),Z2131,Z2131⟩,⟨Z3384,Z7216,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z7471,Z141⟩,⟨Z782,Z4678,Z782,Z782⟩,⟨Z1736,Z5299,Z1736,Z1736⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6808 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z3863,Z7698,(R u71 Z329 71)⟩,⟨Z976,(R Z4913 u84 84),Z976,Z976⟩,⟨Z1854,(R (R Z5569 u112 112) u120 120),Z1854,Z1854⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z6907 u28 28),(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z481,(R Z4136 u84 84),Z481,Z481⟩,⟨Z1187,(R Z5061 u84 84),Z1187,Z1187⟩,⟨(R u71 Z2010 71),(R Z5710 u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3033 57),Z7074,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z621,(R Z4434 u96 96),Z621,Z621⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5187 u84 84) u120 120),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨Z2208,(R Z5858 u124 124),Z2208,Z2208⟩,⟨Z3437,Z7260,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,Z7302,(R u65 Z19 65)⟩,⟨(R (R Z675 u30 30) u46 46),Z4489,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1558,(R Z5233 u124 124),Z1558,Z1558⟩,⟨(R u108 Z2270 108),Z6735,(R u108 Z2270 108),(R u108 Z2270 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3710,Z7546,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z847 65),(R Z4754 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1762,(R Z5461 u120 120),Z1762,Z1762⟩,⟨(R u54 Z2566 54),(R Z6839 u28 28),(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u71 Z365 71),(R Z3978 u84 84),(R (R Z7739 u28 28) u52 52),(R u71 Z365 71)⟩,⟨Z1073,Z4960,Z1073,Z1073⟩,⟨Z1899,(R (R Z5618 u96 96) u112 112),Z1899,Z1899⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6954,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z522,Z4210,Z522,Z522⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5108 u84 84) u112 112),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2053,(R Z5758 u120 120),Z2053,Z2053⟩,⟨(R u127 Z3257 127),Z7145,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3528,Z7404,(R u1 Z36 1)⟩,⟨(R u7 Z716 7),Z4535,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5258,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2332,Z6759,Z2332,Z2332⟩⟩,⟨⟨Z291,Z3759,(R Z7603 u52 52),Z291⟩,⟨(R u90 Z908 90),(R Z4832 u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1794,Z5494,Z1794,Z1794⟩,⟨(R Z2637 u52 52),Z6863,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4042 u124 124),Z7777,(R u65 Z418 65)⟩,⟨(R Z1123 u94 94),Z4996,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1928,(R (R Z5640 u96 96) u120 120),Z1928,Z1928⟩,⟨Z2864,Z7002,Z2864,Z2864⟩⟩,⟨⟨Z551,Z4322,Z551,Z551⟩,⟨Z1352,(R Z5134 u84 84),Z1352,Z1352⟩,⟨(R u57 Z2095 57),(R Z5796 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3352,Z7189,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3610,(R Z7444 u28 28),(R u65 Z70 65)⟩,⟨Z754,(R Z4638 u120 120),Z754,Z754⟩,⟨(R u65 Z1700 65),(R Z5282 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2423,Z6786,Z2423,Z2423⟩⟩,⟨⟨(R u7 Z316 7),Z3833,(R (R Z7650 u28 28) u52 52),(R u7 Z316 7)⟩,⟨Z942,(R Z4885 u112 112),Z942,Z942⟩,⟨(R (R Z1839 u44 44) u52 52),Z5538,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2659,Z6888,Z2659,Z2659⟩⟩,⟨⟨(R Z464 u26 26),Z4103,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u71 Z1158 71),(R (R Z5040 u112 112) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,(R Z5677 u120 120),Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z7048,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u108 Z587 108),Z4386,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1379,(R Z5166 u84 84),Z1379,Z1379⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5832 u120 120),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3390,(R Z7238 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z158,Z3644,(R Z7486 u52 52),Z158⟩,⟨Z795,(R Z4684 u120 120),Z795,Z795⟩,⟨Z1743,(R Z5304 u120 120),Z1743,Z1743⟩,⟨(R u57 Z2512 57),Z6812,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z333 71),Z3875,(R Z7710 u52 52),(R u71 Z333 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4918 u84 84) u120 120),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u108 Z1858 108),(R Z5575 u124 124),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u54 Z2729 54),Z6912,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4150 u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1199,(R Z5065 u84 84),Z1199,Z1199⟩,⟨(R u71 Z2018 71),(R Z5715 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7080 u52 52),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z629,(R Z4446 u96 96),Z629,Z629⟩,⟨(R (R Z1469 u30 30) u61 61),Z5210,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2216 108),(R (R Z5869 u120 120) u124 124),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3446,Z7267,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3503,Z7346,(R u65 Z23 65)⟩,⟨Z680,Z4494,Z680,Z680⟩,⟨(R Z1578 u63 63),(R Z5239 u96 96),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R (R u108 Z2289 108) u112 112) u124 124),Z6740,(R (R (R u108 Z2289 108) u112 112) u124 124),(R (R (R u108 Z2289 108) u112 112) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3719,(R Z7578 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z854 65),(R Z4762 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1767,(R Z5471 u124 124),Z1767,Z1767⟩,⟨Z2596,(R Z6843 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z369 71),(R Z3998 u96 96),(R (R Z7746 u28 28) u52 52),(R u71 Z369 71)⟩,⟨Z1077,Z4968,Z1077,Z1077⟩,⟨Z1905,(R (R Z5623 u96 96) u124 124),Z1905,Z1905⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6969 u52 52),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z529,Z4218,Z529,Z529⟩,⟨(R u121 Z1277 121),(R (R Z5116 u84 84) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2069,(R Z5768 u112 112),Z2069,Z2069⟩,⟨Z3319,Z7152,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,(R Z7413 u28 28),(R u1 Z40 1)⟩,⟨(R u7 Z723 7),Z4558,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),Z5262,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6764,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨Z295,Z3776,Z7612,Z295⟩,⟨Z917,Z4843,Z917,Z917⟩,⟨Z1805,(R Z5500 u120 120),Z1805,Z1805⟩,⟨Z2644,Z6868,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z427 65),Z4068,Z7798,(R u65 Z427 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5008,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1937,(R (R Z5647 u96 96) u120 120),Z1937,Z1937⟩,⟨(R u127 Z2869 127),Z7011,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4340,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1361,(R Z5142 u84 84),Z1361,Z1361⟩,⟨(R u121 Z2115 121),(R Z5808 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3359,Z7194,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3615,(R Z7450 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z770,(R Z4654 u112 112),Z770,Z770⟩,⟨Z1706,Z5288,Z1706,Z1706⟩,⟨Z2438,(R Z6791 u52 52),Z2438,Z2438⟩⟩,⟨⟨(R u71 Z320 71),Z3840,(R Z7671 u52 52),(R u71 Z320 71)⟩,⟨Z961,(R Z4892 u124 124),Z961,Z961⟩,⟨(R u108 Z1846 108),(R Z5548 u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2663,Z6892,Z2663,Z2663⟩⟩,⟨⟨(R u90 Z469 90),(R Z4111 u120 120),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u71 Z1167 71),(R Z5045 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1987 7),(R (R Z5690 u112 112) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),(R Z7058 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u108 Z591 108),Z4408,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1387,(R (R Z5172 u84 84) u112 112),Z1387,Z1387⟩,⟨Z2171,(R (R Z5840 u112 112) u120 120),Z2171,Z2171⟩,⟨Z3417,(R Z7246 u52 52),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z163,Z3651,(R Z7499 u52 52),Z163⟩,⟨(R (R Z808 u96 96) u112 112),(R Z4699 u120 120),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1750,(R (R Z5310 u120 120) u124 124),Z1750,Z1750⟩,⟨(R u57 Z2524 57),Z6817,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z3903 u84 84),Z7715,(R u7 Z337 7)⟩,⟨Z1046,(R Z4924 u96 96),Z1046,Z1046⟩,⟨(R u108 Z1862 108),(R Z5592 u96 96),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2758,(R Z6922 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z496,(R Z4170 u84 84),Z496,Z496⟩,⟨Z1207,(R (R Z5070 u84 84) u120 120),Z1207,Z1207⟩,⟨(R u71 Z2023 71),Z5728,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7100,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z637,(R Z4454 u96 96),Z637,Z637⟩,⟨Z1484,Z5216,Z1484,Z1484⟩,⟨(R u108 Z2221 108),Z6718,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3452,Z7275,Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42044 ok42044)
