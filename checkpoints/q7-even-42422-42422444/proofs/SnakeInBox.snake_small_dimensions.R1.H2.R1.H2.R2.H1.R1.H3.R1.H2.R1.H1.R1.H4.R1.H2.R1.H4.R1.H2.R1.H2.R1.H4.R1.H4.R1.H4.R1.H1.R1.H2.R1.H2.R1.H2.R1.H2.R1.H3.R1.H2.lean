import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s37040 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391851) (lf 7453340374375221149722) (lf 90117)) (node (lf 53328528793629) (lf 1080989264223535204) (lf 53328528793629) (lf 53328528793629)) (node (lf 58829979623499) (lf 981896874993221676) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857656139978) (lf 7010438362724686807048) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 352267) (lf 83568655269899) (lf 7453340383171314171946) (lf 352267)) (node (lf 128104984289417) (lf 1026904284635545624) (lf 128104984289417) (lf 128104984289417)) (node (lf 132506252353743) (lf 9371900852629469298742) (lf 132506252353743) (lf 132506252353743)) (node (lf 1007735) (lf 7010429357724455305228) (lf 1007735) (lf 1007735))) (node (node (lf 11879587985) (lf 136350717272184) (lf 11879587985) (lf 11879587985)) (node (lf 16174686353) (lf 1008906378532012060) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769369) (lf 1117004865827684428) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178761) (lf 8560226075896518934540) (lf 3178761) (lf 3178761))) (node (node (lf 1677910025) (lf 139646432919563) (lf 1677910025) (lf 1677910025)) (node (lf 1597507) (lf 131952670539834) (lf 1597507) (lf 1597507)) (node (lf 13134568226422340206660) (lf 9150612001129799385178) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3178809) (lf 891794096388620308) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1335431) (lf 3424627) (lf 7453340377673756033056) (lf 1335431)) (node (lf 2617548835) (lf 1144050654123114616) (lf 2617548835) (lf 2617548835)) (node (lf 8634058124478159274122) (lf 125351037157420) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826572574827) (lf 7305631303900850290696) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 81000834017446539126980612) (lf 11274518539) (lf 7969903263730184568880) (lf 81000834017446539126980612)) (node (lf 90068884532267569981440010) (lf 981868287690981400) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916691) (lf 9150593966940080570422) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 7674521151578461880332) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 128652189450284) (lf 12013723795) (lf 12013723795)) (node (lf 3691405335) (lf 1144030862041055260) (lf 3691405335) (lf 3691405335)) (node (lf 12765696388194831515674) (lf 981901273039814740) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162391) (lf 8559964871516177481748) (lf 3162391) (lf 3162391))) (node (node (lf 88520954912905) (lf 981901276328181844) (lf 88520954912905) (lf 88520954912905)) (node (lf 5704884293) (lf 1117009267095699540) (lf 5704884293) (lf 5704884293)) (node (lf 15638225063) (lf 9372063007504822370404) (lf 15638225063) (lf 15638225063)) (node (lf 3326271) (lf 7674566193072293806102) (lf 3326271) (lf 3326271)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 8560081973902582349860) (lf 4630683653)) (node (lf 125905424130211) (lf 954855490180513816) (lf 125905424130211) (lf 125905424130211)) (node (lf 114362968260748) (lf 1144039658134208556) (lf 114362968260748) (lf 114362968260748)) (node (lf 140203907735759) (lf 765686709752250376) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1187975) (lf 125351036682251) (lf 7969903274725300846660) (lf 1187975)) (node (lf 1433647) (lf 9150611964845915668504) (lf 1433647) (lf 1433647)) (node (lf 118761551708308) (lf 1008922871206674490) (lf 118761551708308) (lf 118761551708308)) (node (lf 8121147481) (lf 7231844329804901122060) (lf 8121147481) (lf 8121147481))) (node (node (lf 83418980732527781374738436) (lf 1008906381149601846) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1107989974220161174) (lf 1117021358502264860) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 105784551419033653416149022) (lf 9371954912317672259668) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178785) (lf 7231844334202947633172) (lf 3178785) (lf 3178785))) (node (node (lf 85232590957989897410068490) (lf 125353654517846) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026937276964839556) (lf 1117015864165466208) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1108013066850189478) (lf 909818392448942118) (lf 1108013066850189478) (lf 1108013066850189478)) (node (lf 3375445) (lf 855766398881218582) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1237127) (lf 92369177477131) (lf 792724800190939174) (lf 1237127)) (node (lf 100617059377319) (lf 1026904284635430936) (lf 100617059377319) (lf 100617059377319)) (node (lf 16040730831) (lf 1144014369366425654) (lf 16040730831) (lf 16040730831)) (node (lf 62129722695761) (lf 7969903241739952013320) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2214731789) (lf 116559507521547) (lf 972891875030270032) (lf 2214731789)) (node (lf 12819226795) (lf 131952670539804) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882133) (lf 1117018059967332410) (lf 66526426882133) (lf 66526426882133)) (node (lf 14093884496544902398014) (lf 7453277316283856453644) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 84023517546408279848181766) (lf 116557561364538) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11732412989545260630046) (lf 100066832891958) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1859683) (lf 1117015860944044118) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 7453250299084138692628) (lf 3309867) (lf 3309867))) (node (node (lf 2214846487) (lf 1117012563415990362) (lf 2214846487) (lf 2214846487)) (node (lf 7047159879) (lf 1008906378532012076) (lf 7047159879) (lf 7047159879)) (node (lf 132506789388457) (lf 5534689829625983565832) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162463) (lf 6272613645666841002010) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 286731) (lf 3539307) (lf 891797394923503642) (lf 286731)) (node (lf 87046200935750735069642768) (lf 1144039658134208523) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99740291233317385788735498) (lf 1080976068271767596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071985919098699946) (lf 7674521149379438624776) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1400971) (lf 981868290979348504) (lf 7969903260431649685546) (lf 1400971)) (node (lf 1044928033423917192) (lf 8265060162915189489688) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 132506252353681) (lf 1053942375477067830) (lf 132506252353681) (lf 132506252353681)) (node (lf 1007715) (lf 7674512144379207122956) (lf 1007715) (lf 1007715))) (node (node (lf 1204243) (lf 100064886702124) (lf 1204243) (lf 1204243)) (node (lf 483379) (lf 1116992771199516700) (lf 483379) (lf 483379)) (node (lf 136903762026649) (lf 8412724216084984234060) (lf 136903762026649) (lf 136903762026649)) (node (lf 3293449) (lf 5903633724897170210836) (lf 3293449) (lf 3293449))) (node (node (lf 2214797333) (lf 981896878281670732) (lf 2214797333) (lf 2214797333)) (node (lf 6644392003) (lf 112161461026892) (lf 6644392003) (lf 6644392003)) (node (lf 13134568226422339960868) (lf 9372063002007264231514) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3326265) (lf 972858889681436692) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1597579) (lf 3408249) (lf 7674755349754201849888) (lf 1597579)) (node (lf 11208532131) (lf 83566776254488) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 139646433148972) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574767) (lf 6272631650169745866760) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112159850864778) (lf 9328492572) (lf 8560262124484747264048) (lf 112159850864778)) (node (lf 128654337392778) (lf 1116976278525362200) (lf 128654337392778) (lf 128654337392778)) (node (lf 1744981) (lf 9150611981338590085174) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 6272586616372495335436) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 136347495268363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691307031) (lf 1008926169741606940) (lf 3691307031) (lf 3691307031)) (node (lf 120410617757850) (lf 1080980466318360660) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326231) (lf 6272586620770541846548) (lf 3326231) (lf 3326231))) (node (node (lf 720660063086346376) (lf 1080980468130512980) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 117111747289283) (lf 128654135607382) (lf 117111747289283) (lf 117111747289283)) (node (lf 16577798343) (lf 9372063014101892137072) (lf 16577798343) (lf 16577798343)) (node (lf 3227975) (lf 7453223278585886048278) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 7969876235535350530084) (lf 13221568645)) (node (lf 1026913085091496068) (lf 1026913084218572824) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436465227) (lf 1117024657037197356) (lf 5436465227) (lf 5436465227)) (node (lf 16040943791) (lf 7453367386077380771848) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302667) (lf 136347495137287) (lf 972885277960503364) (lf 1302667)) (node (lf 7449485359) (lf 9372026936926361485336) (lf 7449485359) (lf 7449485359)) (node (lf 48934106587159) (lf 125351037157434) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712122600) (lf 7231862344203410636812) (lf 16712122600) (lf 16712122600))) (node (node (lf 954846693886673028) (lf 1026920779927552054) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 991287) (lf 100066832859180) (lf 991287) (lf 991287)) (node (lf 53332690018337) (lf 9371972926716181774420) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293473) (lf 7969714097152671875092) (lf 3293473) (lf 3293473))) (node (node (lf 119857170497674) (lf 131948912230411) (lf 119857170497674) (lf 119857170497674)) (node (lf 5839118407) (lf 1117018063188721764) (lf 5839118407) (lf 5839118407)) (node (lf 66528037642341) (lf 5460866824533992112136) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490133) (lf 7453376400973216923670) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9739988966106397196292) (lf 83572212203544) (lf 7453367402570055188518) (lf 9739988966106397196292)) (node (lf 12282290339) (lf 1143997876691894296) (lf 12282290339) (lf 12282290339)) (node (lf 1712209) (lf 8412634131997808754742) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 8560226073697495678984) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288473609) (lf 119858042855514) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 3892674588) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348761) (lf 1144042956669141050) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204243271870) (lf 7305793435686459179020) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 100615985488019) (lf 119852807700491) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292335) (lf 981884785599922230) (lf 12819292335) (lf 12819292335)) (node (lf 1876195) (lf 1117018059967332438) (lf 1876195) (lf 1876195)) (node (lf 3522861) (lf 7305766418486741418004) (lf 3522861) (lf 3522861))) (node (node (lf 4228112411) (lf 1144034161448697946) (lf 4228112411) (lf 4228112411)) (node (lf 7047094341) (lf 1116992771199516716) (lf 7047094341) (lf 7047094341)) (node (lf 1925227) (lf 6124985639985762959368) (lf 1925227) (lf 1925227)) (node (lf 3408225) (lf 7453205266386399789082) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548899) (lf 3309935) (lf 8560199061995336056858) (lf 548899)) (node (lf 10805829785) (lf 1144042956669141003) (lf 10805829785) (lf 10805829785)) (node (lf 129206375243971) (lf 1008922871206674476) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315742765) (lf 6125012661583527231496) (lf 7315742765) (lf 7315742765))) (node (node (lf 42333143965709) (lf 1026904287253135384) (lf 972870984309342250) (lf 42333143965709)) (node (lf 32438747504683) (lf 9371864807339775852568) (lf 32438747504683) (lf 32438747504683)) (node (lf 1080987069898670224) (lf 8412697182392592056374) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 811059) (lf 8781316788803793485836) (lf 811059) (lf 811059))) (node (node (lf 3422740499) (lf 116553870049291) (lf 3422740499) (lf 3422740499)) (node (lf 12282388643) (lf 136347495383068) (lf 12282388643) (lf 12282388643)) (node (lf 1117015867454554264) (lf 8634103159368411021388) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3162383) (lf 6493929535256949604372) (lf 3162383) (lf 3162383))) (node (node (lf 5972959257) (lf 1080976070084001868) (lf 5972959257) (lf 5972959257)) (node (lf 15235326147) (lf 1117004869049188428) (lf 15235326147) (lf 15235326147)) (node (lf 128108474179749) (lf 9150639026026098540640) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473723) (lf 6272586621870053474326) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 936836689732173856) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 1026904284635299864) (lf 11476983971) (lf 11476983971)) (node (lf 12249124496039062568972) (lf 1026943867054456876) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13503584176538449985582) (lf 738665111987978248) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 385041) (lf 116557292929052) (lf 7674755366246876266558) (lf 385041)) (node (lf 24741897609229) (lf 8634058094784834912280) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531272257522515988) (lf 9371999931821271629878) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 7986667575) (lf 7453178237092054122508) (lf 7986667575) (lf 7986667575))) (node (node (lf 5704425491) (lf 100064886734902) (lf 5704425491) (lf 5704425491)) (node (lf 105015642841239) (lf 1026943867054456860) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701915) (lf 8412697198885266473044) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277083) (lf 7453178241490100633620) (lf 3277083) (lf 3277083))) (node (node (lf 972865490711117960) (lf 1117009265149542484) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 117111747289221) (lf 1008926174573494362) (lf 117111747289221) (lf 117111747289221)) (node (lf 15235342503) (lf 936825696562053132) (lf 15235342503) (lf 15235342503)) (node (lf 3195211) (lf 6494019608349008805910) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 936838888755429412) (lf 11074183301)) (node (lf 1368103) (lf 1144006674530418712) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 954863182198292534) (lf 5302214727) (lf 5302214727)) (node (lf 17114718383) (lf 8560172030501967134728) (lf 17114718383) (lf 17114718383))) (node (node (lf 1433735) (lf 139647037456412) (lf 7969903275824812474438) (lf 1433735)) (node (lf 4228243495) (lf 11274764316) (lf 4228243495) (lf 4228243495)) (node (lf 47834326425623) (lf 1053962166686400570) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007723) (lf 7231871351402665394188) (lf 1007723) (lf 1007723))) (node (node (lf 116558434312324) (lf 1080963975187660854) (lf 116558434312324) (lf 116558434312324)) (node (lf 11585104751532957909034) (lf 11274993708) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1585320401457315872) (lf 9372026969911710318676) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227943) (lf 7305649324896429572116) (lf 3227943) (lf 3227943))) (node (node (lf 15944730714125) (lf 139647037456470) (lf 15944730714125) (lf 15944730714125)) (node (lf 113263053914246) (lf 1117024660258488432) (lf 113263053914246) (lf 113263053914246)) (node (lf 1621361844068098148) (lf 6051162634893771505672) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3424599) (lf 7969903249436533407766) (lf 3424599) (lf 3424599)))) (node (node (node (lf 6198790635083801870468) (lf 83566776221707) (lf 7969903258232626429990) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 819738700836945944) (lf 92919941079177) (lf 92919941079177)) (node (lf 6510223437) (lf 9371864823832450269238) (lf 6510223437) (lf 6510223437)) (node (lf 132507192074417) (lf 1071931485487611912) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5436219409) (lf 125355600961636) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 123151745122332) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510288981) (lf 954875276960628812) (lf 6510288981) (lf 6510288981)) (node (lf 3187075) (lf 8560172032700990390284) (lf 3187075) (lf 3187075))) (node (node (lf 819742003801809030) (lf 125353654517818) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 17114325151) (lf 1080963977402253366) (lf 17114325151) (lf 17114325151)) (node (lf 1925347) (lf 1117024657037197398) (lf 1925347) (lf 1925347)) (node (lf 3260721) (lf 7305793440084505690132) (lf 3260721) (lf 3260721))) (node (node (lf 6375858207) (lf 1117015860944044039) (lf 6375858207) (lf 6375858207)) (node (lf 7046995977) (lf 123151745237036) (lf 7046995977) (lf 7046995977)) (node (lf 109412288176133265261609034) (lf 7453151213295266594824) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375461) (lf 738675007592628250) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 738678306127511584) (lf 1204357)) (node (lf 15100813465) (lf 1117024658312331376) (lf 15100813465) (lf 15100813465)) (node (lf 8043708269824413548682) (lf 1117009263874179116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693645) (lf 693629115714191368) (lf 7315693645) (lf 7315693645))) (node (node (lf 42334217674757) (lf 1116976279532273688) (lf 7453367408067613327408) (lf 42334217674757)) (node (lf 58827831861283) (lf 8634031073187070640152) (lf 58827831861283) (lf 58827831861283)) (node (lf 6107603027) (lf 9371927874227233570870) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 6272568601973985820684) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 123151745122315) (lf 10403094675) (lf 10403094675)) (node (lf 303125) (lf 1117004865827602460) (lf 303125) (lf 303125)) (node (lf 1794139) (lf 8855491109851092566092) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 7453160227091591118868) (lf 3293455) (lf 3293455))) (node (node (lf 119307280507029) (lf 116557292945492) (lf 119307280507029) (lf 119307280507029)) (node (lf 14161633475) (lf 1008922876038611028) (lf 14161633475) (lf 14161633475)) (node (lf 125909249589412) (lf 8855491123045232099428) (lf 125909249589412) (lf 125909249589412)) (node (lf 3211583) (lf 693636812295585814) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 7969759141945038684196) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 92369177640984) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724033677) (lf 1144037459110920236) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192090799) (lf 747672311242735624) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 647199) (lf 119852807454731) (lf 7674737355146901635140) (lf 647199)) (node (lf 59926672416781) (lf 8855446045267516456984) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311307530389) (lf 1053954470104891450) (lf 119311307530389) (lf 119311307530389)) (node (lf 2089207) (lf 6051252709085342334988) (lf 2089207) (lf 2089207))) (node (node (lf 1946329093) (lf 100064618528822) (lf 1946329093) (lf 1946329093)) (node (lf 135802505322647) (lf 1144037459110920220) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690001951) (lf 8412724220483030745172) (lf 53332690001951) (lf 53332690001951)) (node (lf 3440925) (lf 6051252713483388846100) (lf 3440925) (lf 3440925))) (node (node (lf 50031738740763) (lf 123154362794070) (lf 50031738740763) (lf 50031738740763)) (node (lf 954875284410613892) (lf 1144034163394855002) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16577519783) (lf 972858891627593748) (lf 16577519783) (lf 16577519783)) (node (lf 3440973) (lf 765694406333644822) (lf 3440973) (lf 3440973)))) (node (node (node (lf 188423) (lf 83571943637016) (lf 7010528451209908797478) (lf 188423)) (node (lf 1324087980348203014) (lf 954846689523761176) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 7449731143) (lf 1026920777309962294) (lf 7449731143) (lf 7449731143)) (node (lf 62129856946257) (lf 891787499318853640) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1695919) (lf 100066832859147) (lf 972886377472131142) (lf 1695919)) (node (lf 11879702695) (lf 119858042454044) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151126) (lf 1117015860944044090) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089087) (lf 7674611223571009454092) (lf 2089087) (lf 2089087))) (node (node (lf 47832447000599) (lf 1116992772475125814) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564735) (lf 128654135607340) (lf 1564735) (lf 1564735)) (node (lf 15101264080) (lf 1080983764853276758) (lf 15101264080) (lf 15101264080)) (node (lf 3162411) (lf 738671709057744916) (lf 3162411) (lf 3162411))) (node (node (lf 1279038238836817932) (lf 1026940571136852058) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4765294601) (lf 918834384642424876) (lf 4765294601) (lf 4765294601)) (node (lf 16712081641) (lf 7453115184498247565320) (lf 16712081641) (lf 16712081641)) (node (lf 3440987) (lf 936831192174034966) (lf 3440987) (lf 3440987)))) (node (node (node (lf 756688309946753158) (lf 954846692946640920) (lf 972868785286086694) (lf 756688309946753158)) (node (lf 128104447402121) (lf 8633895965198249279512) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965201) (lf 8412670160794827784246) (lf 7583965201) (lf 7583965201)) (node (lf 132507124957360) (lf 6051198665889813790732) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 14026940557) (lf 131952670539787) (lf 14026940557) (lf 14026940557)) (node (lf 16174686383) (lf 100059450884124) (lf 16174686383) (lf 16174686383)) (node (lf 5973385241) (lf 8855392030659290234956) (lf 5973385241) (lf 5973385241)) (node (lf 3293443) (lf 909804096851623948) (lf 3293443) (lf 3293443))) (node (node (lf 13745439023113) (lf 136348502523962) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564833) (lf 11274993722) (lf 1564833) (lf 1564833)) (node (lf 15772442787) (lf 9150593986731289870426) (lf 15772442787) (lf 15772442787)) (node (lf 3424565) (lf 882786897133862932) (lf 3424565) (lf 3424565))) (node (node (lf 10671579287) (lf 1144037459715145824) (lf 10671579287) (lf 10671579287)) (node (lf 7047159817) (lf 136347495383084) (lf 7047159817) (lf 7047159817)) (node (lf 131407411962059) (lf 8781316786604770230280) (lf 131407411962059) (lf 131407411962059)) (node (lf 3506533) (lf 7010528444612839030810) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 155653) (lf 3441003) (lf 7453367395972985421850) (lf 155653)) (node (lf 53328528777241) (lf 1117018060974129252) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829979607107) (lf 1008918473160097836) (lf 58829979607107) (lf 58829979607107)) (node (lf 130857656139946) (lf 7231799291609604079624) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 614411) (lf 83572212547608) (lf 7674728333653995716650) (lf 614411)) (node (lf 792726454291169416) (lf 1053925882802421784) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 132506252353741) (lf 981884780365398070) (lf 132506252353741) (lf 132506252353741)) (node (lf 974947) (lf 7231790286609372577804) (lf 974947) (lf 974947))) (node (node (lf 14027071633) (lf 139649252122750) (lf 14027071633) (lf 14027071633)) (node (lf 1080961229026295952) (lf 1026920777309929500) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8120901657) (lf 1144026463994560588) (lf 8120901657) (lf 8120901657)) (node (lf 3211529) (lf 972854491634925580) (lf 3211529) (lf 3211529))) (node (node (lf 48929945346057) (lf 139647305891898) (lf 48929945346057) (lf 48929945346057)) (node (lf 4765294659) (lf 136350717116474) (lf 4765294659) (lf 4765294659)) (node (lf 13134568226422340206628) (lf 9150639022727563657306) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3211577) (lf 7674755343157132083220) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597575) (lf 3506547) (lf 7305793446681575456800) (lf 1597575)) (node (lf 2885984291) (lf 92369177509912) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 128649974693932) (lf 1679437) (lf 1679437)) (node (lf 62129856929871) (lf 7453205256490795139080) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 112709673787525) (lf 11275427868) (lf 909823888060923952) (lf 112709673787525)) (node (lf 95668988559498) (lf 1008889885857857560) (lf 95668988559498) (lf 95668988559498)) (node (lf 14698569923) (lf 9371954895824997842998) (lf 14698569923) (lf 14698569923)) (node (lf 135255098540210) (lf 675616916227932172) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14161207443) (lf 131950724382764) (lf 14161207443) (lf 14161207443)) (node (lf 4228309031) (lf 119852807929884) (lf 4228309031) (lf 4228309031)) (node (lf 14698561738) (lf 1008922871206690900) (lf 14698561738) (lf 14698561738)) (node (lf 3227927) (lf 8781325800401094754324) (lf 3227927) (lf 3227927))) (node (node (lf 119307817394325) (lf 1008922874092453972) (lf 119307817394325) (lf 119307817394325)) (node (lf 6778626117) (lf 1144030864859971668) (lf 6778626117) (lf 6778626117)) (node (lf 16577847529) (lf 9150666053121420951658) (lf 16577847529) (lf 16577847529)) (node (lf 3350935) (lf 720658410059857942) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3539325) (lf 7453340379872779288612) (lf 9463472261)) (node (lf 125905424130181) (lf 92369177985048) (lf 125905424130181) (lf 125905424130181)) (node (lf 112713499443340) (lf 1080992560946429996) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203907735727) (lf 7453277314084833198088) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1302673) (lf 125353654517788) (lf 7969930296323065118788) (lf 1302673)) (node (lf 3288719403) (lf 9371972893730832941080) (lf 3288719403) (lf 3288719403)) (node (lf 972894631594852500) (lf 1053958868151468090) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121032793) (lf 7305631306099873546252) (lf 8121032793) (lf 8121032793))) (node (node (lf 117108257235091) (lf 1008906381418037302) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107986125593821334) (lf 1117024657037197340) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 105785658228184424664121374) (lf 8634103163766457532500) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211553) (lf 7305631310497920057364) (lf 3211553) (lf 3211553))) (node (node (lf 120407194820755) (lf 128649974693899) (lf 120407194820755) (lf 120407194820755)) (node (lf 1630279) (lf 1144037461929738336) (lf 1630279) (lf 1630279)) (node (lf 1108016365787725990) (lf 909820591472197674) (lf 1108016365787725990) (lf 1108016365787725990)) (node (lf 3391829) (lf 7305793441184017317910) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1368199) (lf 92369178419224) (lf 7453340380972290916390) (lf 1368199)) (node (lf 11745435815) (lf 1053925882802307096) (lf 11745435815) (lf 11745435815)) (node (lf 13893198023) (lf 7822338321638029361206) (lf 13893198023) (lf 13893198023)) (node (lf 62129454063665) (lf 909801897828368392) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 116559507972180) (lf 8560262142076933308496) (lf 3288473613)) (node (lf 16040452267) (lf 136350717116444) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603545) (lf 1144039658134208570) (lf 48934106603545) (lf 48934106603545)) (node (lf 14093884496544365527102) (lf 7969786150348663422988) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 84023517546408279781031942) (lf 9060401210) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732696719070832476190) (lf 918834390816620598) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 7181475939) (lf 1144037459110920278) (lf 7181475939) (lf 7181475939)) (node (lf 3375405) (lf 7969759133148945661972) (lf 3375405) (lf 3375405))) (node (node (lf 4228128799) (lf 1117012562409111563) (lf 4228128799) (lf 4228128799)) (node (lf 5973270537) (lf 1026920777309929516) (lf 5973270537) (lf 5973270537)) (node (lf 136904835899561) (lf 5682263782215928414216) (lf 136904835899561) (lf 136904835899561)) (node (lf 3277151) (lf 7010483408616565243930) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548875) (lf 3162479) (lf 7674755346455666966554) (lf 548875)) (node (lf 10625756950164884652048) (lf 1080992562758418538) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 120410416455883) (lf 1117004865827602476) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584194667) (lf 7969669054559328321544) (lf 7584194667) (lf 7584194667))) (node (node (lf 1663115) (lf 1008889885857349643) (lf 909820589526040618) (lf 1663115)) (node (lf 1044931881915957384) (lf 8412634115505134338072) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1080987069898670284) (lf 1116992771199778870) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1007699) (lf 7969660049559096819724) (lf 1007699) (lf 1007699))) (node (node (lf 1543675923) (lf 3892674571) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 1144014369366392860) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930329) (lf 8634085144969901506636) (lf 136904298930329) (lf 136904298930329)) (node (lf 3195149) (lf 6051207677487115059220) (lf 3195149) (lf 3195149))) (node (node (lf 1677893641) (lf 1008918476045942860) (lf 1677893641) (lf 1677893641)) (node (lf 13356277955) (lf 1008918477992099916) (lf 13356277955) (lf 13356277955)) (node (lf 128108474425541) (lf 8855464099248444571744) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359035) (lf 8560262109091584475156) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3424633) (lf 7969903254934091546656) (lf 1335443)) (node (lf 11476967587) (lf 83568655302680) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 1008926169741606956) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324303) (lf 6493992579054663139336) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112159649513604) (lf 100064886702108) (lf 7453367415764194721854) (lf 112159649513604)) (node (lf 26941055131685) (lf 1143997876692238360) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734814781461) (lf 9371972910223507357750) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 7010456379322219577356) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 136348770959404) (lf 1220629) (lf 1220629)) (node (lf 7986405399) (lf 1080983764853276700) (lf 7986405399) (lf 7986405399)) (node (lf 120410617757850) (lf 1117009263874195540) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162395) (lf 7010456383720266088468) (lf 3162395) (lf 3162395))) (node (node (lf 972865490711134356) (lf 1117009263874179079) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 125907840311491) (lf 131952670539862) (lf 125907840311491) (lf 125907840311491)) (node (lf 15637995687) (lf 909801899774525448) (lf 15637995687) (lf 15637995687)) (node (lf 3260743) (lf 738672808569372694) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 8560172045895129923620) (lf 10000375941)) (node (lf 1026913085091496068) (lf 1053934681982844952) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436465223) (lf 1144046255204073516) (lf 5436465223) (lf 5436465223)) (node (lf 140203773485263) (lf 7674728314962298044424) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1433739) (lf 136348502523932) (lf 8560262135479863541828) (lf 1433739)) (node (lf 3154468903) (lf 9372062965723380514840) (lf 3154468903) (lf 3154468903)) (node (lf 52232775721031) (lf 131948912230458) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712122584) (lf 7453223273088327909388) (lf 16712122584) (lf 16712122584))) (node (node (lf 116558434312338) (lf 1053942377423388726) (lf 116558434312338) (lf 116558434312338)) (node (lf 991257) (lf 11274764332) (lf 991257) (lf 991257)) (node (lf 53332689952801) (lf 8855491114249139077204) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195173) (lf 6272631656766815633428) (lf 3195173) (lf 3195173))) (node (node (lf 981871590588432522) (lf 136348502523990) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 47834057990211) (lf 1144039660952993892) (lf 47834057990211) (lf 47834057990211)) (node (lf 7584161893) (lf 5534653800828964536328) (lf 7584161893) (lf 7584161893)) (node (lf 3539285) (lf 7674737329858134196246) (lf 3539285) (lf 3539285)))) (node (node (node (lf 92918464454789) (lf 819738704125280280) (lf 7453376409769309945894) (lf 92918464454789)) (node (lf 12282355879) (lf 819738698957897752) (lf 12282355879) (lf 12282355879)) (node (lf 62127843434573) (lf 8633995060882726027318) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488242360368) (lf 972852292611670024) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5435957257) (lf 123156577706080) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 112155286667292) (lf 1450033) (lf 1450033)) (node (lf 8120901719) (lf 1117024657037197370) (lf 8120901719) (lf 8120901719)) (node (lf 17114775742) (lf 7453367388276404027404) (lf 17114775742) (lf 17114775742))) (node (node (lf 6715326495144419672198) (lf 119856096297018) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819292319) (lf 1008906383364194358) (lf 12819292319) (lf 12819292319)) (node (lf 15772459235) (lf 1144039658134208598) (lf 15772459235) (lf 15772459235)) (node (lf 3178801) (lf 7453340371076686266388) (lf 3178801) (lf 3178801))) (node (node (lf 6375596059) (lf 1026943867054456843) (lf 6375596059) (lf 6375596059)) (node (lf 5436383241) (lf 1144014369366392876) (lf 5436383241) (lf 5436383241)) (node (lf 59930564976683) (lf 7010429355525432049672) (lf 59930564976683) (lf 59930564976683)) (node (lf 3440993) (lf 7969714100451206758426) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 936833391197290522) (lf 77978150488493595035746308)) (node (lf 15100813471) (lf 1144042957541720170) (lf 15100813471) (lf 15100813471)) (node (lf 129207314784459) (lf 1026937269984591916) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584194661) (lf 6272586614173472079880) (lf 7584194661) (lf 7584194661))) (node (node (lf 42334217707533) (lf 1053925885017407512) (lf 1044928579018407978) (lf 42334217707533)) (node (lf 32438613270563) (lf 954846689658306584) (lf 32438613270563) (lf 32438613270563)) (node (lf 1080987069898653840) (lf 8634058111277509328950) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 679987) (lf 5682272791614206427148) (lf 679987) (lf 679987))) (node (node (lf 3422773267) (lf 116557561364524) (lf 3422773267) (lf 3422773267)) (node (lf 12282388627) (lf 139646432919580) (lf 12282388627) (lf 12282388627)) (node (lf 136354006204568) (lf 8855464088253328293964) (lf 136354006204568) (lf 136354006204568)) (node (lf 3211535) (lf 7010438369321756573716) (lf 3211535) (lf 3211535))) (node (node (lf 5972893705) (lf 1117004865827602443) (lf 5972893705) (lf 5972893705)) (node (lf 13624729795) (lf 1144026466813460556) (lf 13624729795) (lf 13624729795)) (node (lf 127558718603460) (lf 9150666047623862812768) (lf 127558718603460) (lf 127558718603460)) (node (lf 3506491) (lf 7231817313704694988822) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3187075) (lf 7453232293481722200100) (lf 1089541)) (node (lf 12013854883) (lf 1080947480969052184) (lf 12013854883) (lf 12013854883)) (node (lf 12249124497688531337228) (lf 1053965465221333036) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175194347) (lf 7231871349203642138632) (lf 16175194347) (lf 16175194347))) (node (node (lf 647185) (lf 116557561364508) (lf 7969903271426765963326) (lf 647185)) (node (lf 59926403964965) (lf 8855419023669752184856) (lf 59926403964965) (lf 59926403964965)) (node (lf 1531270608053633044) (lf 9150666024534118629430) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114800375) (lf 7674539165976971395084) (lf 17114800375) (lf 17114800375))) (node (node (lf 1946361877) (lf 918834388870463542) (lf 1946361877) (lf 1946361877)) (node (lf 100617327796375) (lf 1053965465221333020) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034719) (lf 8634058127770183745620) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293467) (lf 7969687075554907602964) (lf 3293467) (lf 3293467))) (node (node (lf 1269787) (lf 1144030862041055243) (lf 1269787) (lf 1269787)) (node (lf 125907840311429) (lf 1026940573083009114) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577847495) (lf 1044912087619141644) (lf 16577847495) (lf 16577847495)) (node (lf 3244363) (lf 7010528442413815775254) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221666949) (lf 100064886702087) (lf 8560226089090658467876) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 819738698689380376) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6375989323) (lf 100061329965110) (lf 6375989323) (lf 6375989323)) (node (lf 9372026984762365821102) (lf 7453376393276635529224) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1695879) (lf 139647305891868) (lf 7969930297422576746566) (lf 1695879)) (node (lf 7449468967) (lf 112161460944924) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 1117012562409111610) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007707) (lf 7453232280287582666764) (lf 1007707) (lf 1007707))) (node (node (lf 1237015) (lf 1080963973643681803) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909018) (lf 119858042454060) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401457250336) (lf 9372062998708729348180) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260711) (lf 7453223277486374420500) (lf 3260711) (lf 3260711))) (node (node (lf 18143888187405) (lf 139647305891926) (lf 18143888187405) (lf 18143888187405)) (node (lf 5436399685) (lf 1144046258022760560) (lf 5436399685) (lf 5436399685)) (node (lf 16175145189) (lf 6272523563778688778248) (lf 16175145189) (lf 16175145189)) (node (lf 3490135) (lf 909809594409762838) (lf 3490135) (lf 3490135)))) (node (node (node (lf 684626317392527492) (lf 83572212318232) (lf 909818390502785062) (lf 684626317392527492)) (node (lf 128104447402149) (lf 8043600154838469885976) (lf 128104447402149) (lf 128104447402149)) (node (lf 7583965261) (lf 954863182332723254) (lf 7583965261) (lf 7583965261)) (node (lf 132507191877809) (lf 5534689831825006821388) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9731940489) (lf 125355600994404) (lf 9731940489) (lf 9731940489)) (node (lf 1369155862660497424) (lf 125351036813340) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 66526963769429) (lf 8265096220299510841420) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195139) (lf 7453376395475658784780) (lf 3195139) (lf 3195139))) (node (node (lf 819742003734659206) (lf 128652189450298) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200551833759) (lf 1116992774421282870) (lf 140200551833759) (lf 140200551833759)) (node (lf 1859779) (lf 1144046255204073558) (lf 1859779) (lf 1859779)) (node (lf 3309873) (lf 7453367392674450538516) (lf 3309873) (lf 3309873))) (node (node (lf 10805829787) (lf 1117015861950873696) (lf 10805829787) (lf 10805829787)) (node (lf 7047159889) (lf 125351036928044) (lf 7047159889) (lf 7047159889)) (node (lf 109412288176133265261609002) (lf 7674512142180183867400) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391845) (lf 6272640667264605274138) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 7453232291282698944544) (lf 1335429)) (node (lf 15100813457) (lf 1144046255204073483) (lf 15100813457) (lf 15100813457)) (node (lf 8634004080183119200394) (lf 1144030862041055276) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315693613) (lf 8781343808202534502408) (lf 7315693613) (lf 7315693613))) (node (node (lf 42334217805837) (lf 1116976279800709144) (lf 7969876242132420296752) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 8855392002071987912728) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107619411) (lf 8412724203990356328502) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 6493929530858903093260) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 123154631229484) (lf 12013707411) (lf 12013707411)) (node (lf 169328146415636) (lf 1008922871206674460) (lf 169328146415636) (lf 169328146415636)) (node (lf 52232909840411) (lf 9150639015030982262860) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 7674521155976508391444) (lf 3326223) (lf 3326223))) (node (node (lf 88520954929289) (lf 116554004594699) (lf 88520954929289) (lf 88520954929289)) (node (lf 15235375299) (lf 1026937274548125780) (lf 15235375299) (lf 15235375299)) (node (lf 127558718357668) (lf 9150639028225121796196) (lf 127558718357668) (lf 127558718357668)) (node (lf 3244351) (lf 6272613643467817746454) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 8560054952304818077732) (lf 4630585349)) (node (lf 1351717) (lf 819747501359153176) (lf 1351717) (lf 1351717)) (node (lf 114362968260804) (lf 1053967664244621356) (lf 114362968260804) (lf 114362968260804)) (node (lf 17114734831) (lf 6494019600652427411464) (lf 17114734831) (lf 17114734831))) (node (node (lf 647215) (lf 119856096296988) (lf 7969885260326791331908) (lf 647215)) (node (lf 11068532859376786292772) (lf 9150593950447406153752) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 117112149942421) (lf 1080976068271767610) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783927) (lf 6125039685380314759180) (lf 17114783927) (lf 17114783927))) (node (node (lf 46731190509573) (lf 100064886964278) (lf 46731190509573) (lf 46731190509573)) (node (lf 135801968320663) (lf 1080989262411497500) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909938767) (lf 8634085149367948017748) (lf 52232909938767) (lf 52232909938767)) (node (lf 3473693) (lf 6125039689778361270292) (lf 3473693) (lf 3473693))) (node (node (lf 85231410240267290920763402) (lf 123151745466379) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1026932878448541828) (lf 1026943871617892448) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1108016365787955398) (lf 909811795379175450) (lf 1108016365787955398) (lf 1108016365787955398)) (node (lf 3457357) (lf 7453277321781414592534) (lf 3457357) (lf 3457357)))) (node (node (node (lf 319495) (lf 83564762955787) (lf 7453250308979743342630) (lf 319495)) (node (lf 10846928735012479320070) (lf 83568655433752) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449862223) (lf 1053942375476838454) (lf 7449862223) (lf 7449862223)) (node (lf 62129856913489) (lf 8560181037701221892104) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7600842271574581133446) (lf 11275427898) (lf 8560262136579375169606) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 123156577386524) (lf 12819243183) (lf 12819243183)) (node (lf 1777753) (lf 1144037459110920250) (lf 1777753) (lf 1777753)) (node (lf 69826438225983) (lf 7969759128750899150860) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84022336846697872777953286) (lf 1144014369970962486) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823216705591) (lf 131952670539820) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101264032) (lf 1117012562409111638) (lf 15101264032) (lf 15101264032)) (node (lf 3195179) (lf 7453232284685629177876) (lf 3195179) (lf 3195179))) (node (node (lf 1279039888305586188) (lf 1053962166686400523) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5973352519) (lf 954863182198259756) (lf 5973352519) (lf 5973352519)) (node (lf 16175145129) (lf 7674476113383164837896) (lf 16175145129) (lf 16175145129)) (node (lf 3473755) (lf 972859989193064470) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1138699) (lf 954846689523597323) (lf 7453277332776530870314) (lf 1138699)) (node (lf 97318121808009) (lf 8855256894083166552088) (lf 97318121808009) (lf 97318121808009)) (node (lf 101553901350691461298487312) (lf 8634031089679745056822) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1085498367650955440) (lf 6124985642184786214924) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10805715081) (lf 136350717116423) (lf 10805715081) (lf 10805715081)) (node (lf 11879653521) (lf 918834384642424860) (lf 11879653521) (lf 11879653521)) (node (lf 66526426865689) (lf 9150539935839179931724) (lf 66526426865689) (lf 66526426865689)) (node (lf 3318163) (lf 8560199054298754662412) (lf 3318163) (lf 3318163))) (node (node (lf 1677910037) (lf 136347495383051) (lf 1677910037) (lf 1677910037)) (node (lf 12819243169) (lf 123156577386554) (lf 12819243169) (lf 12819243169)) (node (lf 1876069) (lf 9371954915616207143002) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 7453376399873705295892) (lf 3473717) (lf 3473717))) (node (node (lf 12819095707) (lf 1144037459110920203) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 139646432919596) (lf 1663051) (lf 1663051)) (node (lf 131407411962027) (lf 5682272789415183171592) (lf 131407411962027) (lf 131407411962027)) (node (lf 3539301) (lf 7453250302382673575962) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 286725) (lf 3457387) (lf 7674728324857902694426) (lf 286725)) (node (lf 53328528777233) (lf 1117018059967332363) (lf 53328528777233) (lf 53328528777233)) (node (lf 99739700883462732043010058) (lf 1026932871938015276) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857655943338) (lf 7305586267904576503816) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1155211) (lf 981868290710913048) (lf 7453376411968333201450) (lf 1155211)) (node (lf 1044931881915957412) (lf 1116976278525132824) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 123709085556881) (lf 1008906378532274230) (lf 123709085556881) (lf 123709085556881)) (node (lf 974931) (lf 7305577262904345001996) (lf 974931) (lf 974931))) (node (node (lf 14027202705) (lf 139649252155518) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 1053942375476805660) (lf 1466419) (lf 1466419)) (node (lf 136904298930389) (lf 8855419052257054507084) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227913) (lf 8560262104693537964044) (lf 3227913) (lf 3227913))) (node (node (lf 5972893719) (lf 954875276826345483) (lf 5972893719) (lf 5972893719)) (node (lf 5033730115) (lf 139649252048954) (lf 5033730115) (lf 5033730115)) (node (lf 13134550210374361710628) (lf 9150666044325327929434) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3227961) (lf 8560199058696801173524) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1204363) (lf 3252619) (lf 7453367399271520305184) (lf 1204363)) (node (lf 2886000675) (lf 83565836730392) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 131948912230444) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929839) (lf 7674566185375712411656) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 79174300680324) (lf 2953019399) (lf 8560199074089963962416) (lf 79174300680324)) (node (lf 1053937981793255562) (lf 1026904284635775000) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698569875) (lf 8634103147273783115830) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 6051225687487578062860) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 136347495268359) (lf 12013756563) (lf 12013756563)) (node (lf 4228309015) (lf 123151745466396) (lf 4228309015) (lf 4228309015)) (node (lf 14698561690) (lf 1026937269984608340) (lf 14698561690) (lf 14698561690)) (node (lf 3277079) (lf 6051225691885624573972) (lf 3277079) (lf 3277079))) (node (node (lf 119307280490633) (lf 1026937269984591883) (lf 119307280490633) (lf 119307280490633)) (node (lf 6778691653) (lf 123156577386582) (lf 6778691653) (lf 6778691653)) (node (lf 16040927431) (lf 9372026982006338224234) (lf 16040927431) (lf 16040927431)) (node (lf 3547567) (lf 6272631657866327261206) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 7969849213937586257956) (lf 10000343173)) (node (lf 92370051022980) (lf 981877087944785944) (lf 92370051022980) (lf 92370051022980)) (node (lf 114362968211596) (lf 1117021358502264876) (lf 114362968211596) (lf 114362968211596)) (node (lf 17114718443) (lf 7453340364479616499720) (lf 17114718443) (lf 17114718443))) (node (node (lf 1433745) (lf 128652189450268) (lf 936856480941473860) (lf 1433745)) (node (lf 3288719399) (lf 9150638986443679940632) (lf 3288719399) (lf 3288719399)) (node (lf 117112082825364) (lf 1117009263874179130) (lf 117112082825364) (lf 117112082825364)) (node (lf 1693419988264484952) (lf 7453205258689818394636) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 117108257235077) (lf 1026920779659116598) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220062870) (lf 1144046255204073500) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 105785658223678075989245982) (lf 8855464092651374805076) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244321) (lf 7453205263087864905748) (lf 3244321) (lf 3244321))) (node (node (lf 86871821664394) (lf 128652189450326) (lf 86871821664394) (lf 86871821664394)) (node (lf 5302181955) (lf 1053967668405420132) (lf 5302181955) (lf 5302181955)) (node (lf 1108016365385072806) (lf 118755510960216) (lf 1108016365385072806) (lf 1108016365385072806)) (node (lf 3424597) (lf 7453367393773962166294) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1630343) (lf 83571943768088) (lf 855775194974240806) (lf 1630343)) (node (lf 12282306727) (lf 1080947480969183256) (lf 12282306727) (lf 12282306727)) (node (lf 16040714443) (lf 8043699250522946633782) (lf 16040714443) (lf 16040714443)) (node (lf 13577312605488510992464) (lf 7969930263337716285448) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957261) (lf 11275395158) (lf 1044953867785846872) (lf 5435957261)) (node (lf 12819226791) (lf 139649252048924) (lf 12819226791) (lf 12819226791)) (node (lf 6510288983) (lf 1080992560946430010) (lf 6510288983) (lf 6510288983)) (node (lf 140204310388927) (lf 8560081960708442816524) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 100615582834835) (lf 5771837451) (lf 100615582834835) (lf 100615582834835)) (node (lf 11732696719070564040734) (lf 954863187835650102) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6778806339) (lf 1053967664244621398) (lf 6778806339) (lf 6778806339)) (node (lf 3440941) (lf 7453277320681902964756) (lf 3440941) (lf 3440941))) (node (node (lf 6375612447) (lf 1117012563684425818) (lf 6375612447) (lf 6375612447)) (node (lf 7047012361) (lf 1053942375476805676) (lf 7047012361) (lf 7047012361)) (node (lf 136905372803241) (lf 5903624711100845686792) (lf 136905372803241) (lf 136905372803241)) (node (lf 3318163) (lf 7231844337501482516506) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3260783) (lf 7969903251635556663322) (lf 286739)) (node (lf 10625756950164884619280) (lf 1117021358502264843) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 129206509478091) (lf 1144026463994478636) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315742821) (lf 675614717204676616) (lf 7315742821) (lf 7315742821))) (node (node (lf 1155085) (lf 1008889888743620632) (lf 8560199070791429079082) (lf 1155085)) (node (lf 1044931881915941000) (lf 8855355973274968883224) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1008921229322190992) (lf 1144014369366655030) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007667) (lf 666609716973174796) (lf 1007667) (lf 1007667))) (node (node (lf 1812111379) (lf 9328607276) (lf 1812111379) (lf 1812111379)) (node (lf 3959840803) (lf 123151745237020) (lf 3959840803) (lf 3959840803)) (node (lf 136354476007636) (lf 8855446073854818779212) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260685) (lf 6124994653782087483412) (lf 3260685) (lf 3260685))) (node (node (lf 5972893717) (lf 1026932874555457612) (lf 5972893717) (lf 5972893717)) (node (lf 13624713411) (lf 1026932876501614668) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425509) (lf 9150612004428334268512) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391803) (lf 1044916484390502420) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3449251) (lf 909815091967901728) (lf 1597587)) (node (lf 12013838499) (lf 981868287690506264) (lf 12013838499) (lf 12013838499)) (node (lf 12249124497688531386436) (lf 1080983764853276716) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13503521126143666798638) (lf 7453223270889304653832) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 139275) (lf 3892543499) (lf 7969876249829001691198) (lf 139275)) (node (lf 26941055131661) (lf 8265123213309972791320) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972254741) (lf 8855491097756464660534) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 7231817308207136849932) (lf 8523800663) (lf 8523800663))) (node (node (lf 1946329107) (lf 139647305891884) (lf 1946329107) (lf 1946329107)) (node (lf 34638307581975) (lf 1117012562409111580) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034775) (lf 1144030862041071700) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 7231817312605183361044) (lf 3195163) (lf 3195163))) (node (node (lf 972861642219094152) (lf 1117009264881107028) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 125908377182403) (lf 136350717116502) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040878279) (lf 666609718919331852) (lf 16040878279) (lf 16040878279)) (node (lf 3293511) (lf 7453232285785140805654) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 3473791) (lf 8560181053094384680996) (lf 11074117765)) (node (lf 125355399856260) (lf 1080956279747117080) (lf 125355399856260) (lf 125355399856260)) (node (lf 6376005711) (lf 1144050653250650156) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485231) (lf 7969876220142187741192) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1695883) (lf 136347495137291) (lf 8781623064364780814404) (lf 1695883)) (node (lf 4228243499) (lf 11274649628) (lf 4228243499) (lf 4228243499)) (node (lf 52232775720983) (lf 136347495612474) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712007896) (lf 7969732107153134878732) (lf 16712007896) (lf 16712007896))) (node (node (lf 954846693886673028) (lf 1053942375476805643) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 171531867439128) (lf 112161460944940) (lf 171531867439128) (lf 171531867439128)) (node (lf 53332287299617) (lf 9150639019429028773972) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162407) (lf 6493992585651732906004) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236565) (lf 136347495612427) (lf 18143888236565) (lf 18143888236565)) (node (lf 12027664488512300269574) (lf 1080992564704575594) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8121032805) (lf 5682227753418909384712) (lf 8121032805) (lf 8121032805)) (node (lf 3359063) (lf 891795195900248086) (lf 3359063) (lf 3359063)))) (node (node (node (lf 92919001325701) (lf 819738698689216523) (lf 891803991993270310) (lf 92919001325701)) (node (lf 6715398561535624495238) (lf 7527091320773662916632) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7583965263) (lf 8855355989767643299894) (lf 7583965263) (lf 7583965263)) (node (lf 13577312604388730732592) (lf 8560262102494514708488) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3288604689) (lf 123156577386507) (lf 3288604689) (lf 3288604689)) (node (lf 1369121227842879504) (lf 116553870049308) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5973401625) (lf 1144046255204073530) (lf 5973401625) (lf 5973401625)) (node (lf 17114710206) (lf 7674728317161321299980) (lf 17114710206) (lf 17114710206))) (node (node (lf 711652314142883974) (lf 123154631229498) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 17114325175) (lf 1026920781873709110) (lf 17114325175) (lf 17114325175)) (node (lf 15369789635) (lf 1080992560946430038) (lf 15369789635) (lf 15369789635)) (node (lf 3211569) (lf 855765299369590804) (lf 3211569) (lf 3211569))) (node (node (lf 4228112407) (lf 1053965465221333003) (lf 4228112407) (lf 4228112407)) (node (lf 7047159877) (lf 112155286781996) (lf 7047159877) (lf 7047159877)) (node (lf 61030076801099) (lf 7231790284410349322248) (lf 61030076801099) (lf 61030076801099)) (node (lf 3490145) (lf 7453223280784909303834) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 972862188216320026) (lf 1106053)) (node (lf 10805780625) (lf 1117024658043895920) (lf 10805780625) (lf 10805780625)) (node (lf 129207314800843) (lf 1053958868151468076) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194637) (lf 7231817306008113594376) (lf 7584194637) (lf 7584194637))) (node (node (lf 24740957888517) (lf 1080947482781679640) (lf 7453340386469849055280) (lf 24740957888517)) (node (lf 58827831877675) (lf 8043735262827291246616) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 8855419040162426601526) (lf 1728595) (lf 1728595)) (node (lf 13651140118577370775602) (lf 5903633720499123699724) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 5570256915) (lf 9328836652) (lf 5570256915) (lf 5570256915)) (node (lf 100067571941522) (lf 1008918473160097820) (lf 100067571941522) (lf 100067571941522)) (node (lf 136354476007576) (lf 9150611993433217990732) (lf 136354476007576) (lf 136354476007576)) (node (lf 3244303) (lf 7231799298206673846292) (lf 3244303) (lf 3244303))) (node (node (lf 88520954929301) (lf 1117004867103031372) (lf 88520954929301) (lf 88520954929301)) (node (lf 14161600707) (lf 116559507538004) (lf 14161600707) (lf 14161600707)) (node (lf 127558718603428) (lf 9372026976508780085344) (lf 127558718603428) (lf 127558718603428)) (node (lf 3522875) (lf 7453178242589612261398) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 3219847) (lf 747687704405524516) (lf 872488965)) (node (lf 12013887651) (lf 1116976278524887064) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082885) (lf 1080987063388209196) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203907735787) (lf 7453232278088559411208) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 253963) (lf 9060401180) (lf 909831584642318398) (lf 253963)) (node (lf 59926403964941) (lf 9150566928849641881624) (lf 59926403964941) (lf 59926403964941)) (node (lf 1531272257522401300) (lf 9372026953419035902006) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2040055) (lf 7969687071156861091852) (lf 2040055) (lf 2040055))) (node (node (lf 46731190542357) (lf 954863182198259723) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642742935) (lf 1080987063388209180) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690001999) (lf 8855419056655101018196) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375389) (lf 693635712783958036) (lf 3375389) (lf 3375389))) (node (node (lf 32437539397651) (lf 119855827861590) (lf 32437539397651) (lf 32437539397651)) (node (lf 125908377182341) (lf 1080983768611553370) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577847463) (lf 738671711003901972) (lf 16577847463) (lf 16577847463)) (node (lf 3260747) (lf 7453250300183650320406) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221798021) (lf 119856096296967) (lf 972867685774458916) (lf 13221798021)) (node (lf 1324083581831888902) (lf 83566776385560) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 7449731147) (lf 981884780365168694) (lf 7449731147) (lf 7449731147)) (node (lf 1974385) (lf 7674737322161552801800) (lf 1974385) (lf 1974385))) (node (node (lf 1433759) (lf 11275427884) (lf 936857580453101638) (lf 1433759)) (node (lf 7449600047) (lf 116559507521564) (lf 7449600047) (lf 7449600047)) (node (lf 65426780905495) (lf 1144034160575987770) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007675) (lf 747674510265991180) (lf 1007675) (lf 1007675))) (node (node (lf 30238247673875) (lf 1080963975456096310) (lf 30238247673875) (lf 30238247673875)) (node (lf 11585104749883086422042) (lf 123156577386540) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401054597152) (lf 1008926169741606998) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309863) (lf 7674584206371291693076) (lf 3309863) (lf 3309863))) (node (node (lf 1279039888305635348) (lf 1008926169741606923) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5973270597) (lf 1144050656069271672) (lf 5973270597) (lf 5973270597)) (node (lf 16712016101) (lf 6493884492663606050824) (lf 16712016101) (lf 16712016101)) (node (lf 3359067) (lf 8560199059796312801302) (lf 3359067) (lf 3359067)))) (node (node (node (lf 756683911430455428) (lf 918817891967762443) (lf 8560199068592405823526) (lf 756683911430455428)) (node (lf 97318121824393) (lf 8264961083723387158552) (lf 97318121824393) (lf 97318121824393)) (node (lf 62128917192781) (lf 8043735279319965663286) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789224625) (lf 5682263784414951669772) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805715085) (lf 128654135877738) (lf 10805715085) (lf 10805715085)) (node (lf 11879702697) (lf 131948911886364) (lf 11879702697) (lf 11879702697)) (node (lf 53332287332377) (lf 8412670172889455689804) (lf 53332287332377) (lf 53332287332377)) (node (lf 3252619) (lf 7674755338759085572108) (lf 3252619) (lf 3252619))) (node (node (lf 1253401) (lf 131948912001035) (lf 1253401) (lf 1253401)) (node (lf 1144019320927797406) (lf 1144014372185554998) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1859747) (lf 1144050653250650198) (lf 1859747) (lf 1859747)) (node (lf 3375413) (lf 7674728321559367811092) (lf 3375413) (lf 3375413))) (node (node (lf 10805829783) (lf 1117015860944044043) (lf 10805829783) (lf 10805829783)) (node (lf 5973352457) (lf 128649974464556) (lf 5973352457) (lf 5973352457)) (node (lf 109412288176133265261412394) (lf 7969660047360073564168) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3424613) (lf 7453232287984164061210) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 7453250305681208459296) (lf 1597573)) (node (lf 1008894837821472912) (lf 1144050653854679160) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8634058124478226456714) (lf 119852807929900) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7315497005) (lf 6051252706886319079432) (lf 7315497005) (lf 7315497005))) (node (node (lf 80999653353768227677749252) (lf 1143997877296545816) (lf 7453376415266868084784) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 9150539907251877609496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698586323) (lf 8634085132875273601078) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 7231799293808627335180) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 125351036813323) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 1026937269984591900) (lf 1499191) (lf 1499191)) (node (lf 12765696389844703002698) (lf 9150666036628746534988) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195157) (lf 7969669061156398088212) (lf 3195157) (lf 3195157))) (node (node (lf 119307817394327) (lf 116557561380948) (lf 119307817394327) (lf 119307817394327)) (node (lf 1613893) (lf 1053958872312397908) (lf 1613893) (lf 1613893)) (node (lf 16040927459) (lf 9150666049822886068324) (lf 16040927459) (lf 16040927459)) (node (lf 3277119) (lf 7305631311597431685142) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409392645) (lf 3441021) (lf 7453277329477995986980) (lf 1409392645)) (node (lf 6778363941) (lf 92369177755672) (lf 6778363941) (lf 6778363941)) (node (lf 936861435992506508) (lf 1080989262411497516) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175194319) (lf 7305676339897124077576) (lf 16175194319) (lf 16175194319))) (node (node (lf 81605370723245044590002182) (lf 123151744991243) (lf 8560181070686570725444) (lf 81605370723245044590002182)) (node (lf 11068532857727317475340) (lf 9371954879332323426328) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311307415701) (lf 1117004865827602490) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023607) (lf 6272613637970259607564) (lf 2023607) (lf 2023607))) (node (node (lf 5704491029) (lf 981884783385329718) (lf 5704491029) (lf 5704491029)) (node (lf 855784546461073558) (lf 1117018059967332380) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 69825364451415) (lf 8855446078252865290324) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490077) (lf 6272613642368306118676) (lf 3490077) (lf 3490077))) (node (node (lf 85232590831888008332066826) (lf 123154631229526) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1026937276495052932) (lf 1053965469382164576) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1108016365787955366) (lf 936838890701586468) (lf 1108016365787955366) (lf 1108016365787955366)) (node (lf 3490125) (lf 792716004097916950) (lf 3490125) (lf 3490125)))) (node (node (node (lf 581639) (lf 83572212072472) (lf 765703202426667046) (lf 581639)) (node (lf 100616656707747) (lf 981868287690637336) (lf 100616656707747) (lf 100616656707747)) (node (lf 14027448523) (lf 1080963973643714614) (lf 14027448523) (lf 14027448523)) (node (lf 62129856913457) (lf 8781541966586139164680) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1187857) (lf 112161461461068) (lf 1044943972181196870) (lf 1187857)) (node (lf 16040468655) (lf 125355600674844) (lf 16040468655) (lf 16040468655)) (node (lf 53332287348821) (lf 1053967664244621370) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902529118) (lf 8560054939110678544396) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 84023517438318590189256710) (lf 1144014370239397942) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823216705583) (lf 136350717116460) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101198496) (lf 1026943867054456918) (lf 15101198496) (lf 15101198496)) (node (lf 3244331) (lf 8781397857995132813332) (lf 3244331) (lf 3244331))) (node (node (lf 1302559) (lf 1053962168901124186) (lf 1302559) (lf 1302559)) (node (lf 7047094343) (lf 100061329932332) (lf 7047094343) (lf 7047094343)) (node (lf 16712016041) (lf 630578720930889736) (lf 16712016041) (lf 16712016041)) (node (lf 3490139) (lf 6051252716781923729434) (lf 3490139) (lf 3490139)))) (node (node (node (lf 106507) (lf 954846693215076376) (lf 7969786166841337839658) (lf 106507)) (node (lf 128104984289445) (lf 9150404799263056248856) (lf 128104984289445) (lf 128104984289445)) (node (lf 123709085573325) (lf 8855392018564662329398) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507124760752) (lf 6272559594774731063308) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 11879456905) (lf 136350717239416) (lf 11879456905) (lf 11879456905)) (node (lf 16174686377) (lf 954863182198259740) (lf 16174686377) (lf 16174686377)) (node (lf 8120967257) (lf 1008918473160179788) (lf 8120967257) (lf 8120967257)) (node (lf 3482023) (lf 7969930265536739541004) (lf 3482023) (lf 3482023))) (node (node (lf 18143619768329) (lf 136348770959418) (lf 18143619768329) (lf 18143619768329)) (node (lf 1450145) (lf 125355600674874) (lf 1450145) (lf 1450145)) (node (lf 59930162520101) (lf 8634103167064992415834) (lf 59930162520101) (lf 59930162520101)) (node (lf 3506485) (lf 7674737328758622568468) (lf 3506485) (lf 3506485))) (node (node (lf 12819095703) (lf 1144037459983581280) (lf 12819095703) (lf 12819095703)) (node (lf 50033081294923) (lf 954875276826345516) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407411765419) (lf 5903633718300100444168) (lf 131407411765419) (lf 131407411765419)) (node (lf 3342697) (lf 765696605356900378) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 155659) (lf 3506539) (lf 7453376403172240179226) (lf 155659)) (node (lf 10625473221738958618640) (lf 1117018061242564708) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 99740291233317385855918090) (lf 1053954470104891436) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 129207784521898) (lf 7453160220494521352200) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1269899) (lf 981868287690473483) (lf 7674755355251759988778) (lf 1269899)) (node (lf 8560081976655523119240) (lf 7822338305145354944536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 132505178579089) (lf 1026920777310191670) (lf 132505178579089) (lf 132505178579089)) (node (lf 974899) (lf 7453151215494289850380) (lf 974899) (lf 974899))) (node (node (lf 7674638256168252833928) (lf 100059182366731) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 450611) (lf 1080963973643681820) (lf 450611) (lf 450611)) (node (lf 123709622493337) (lf 9150566957436944203852) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260681) (lf 5682272796012252938260) (lf 3260681) (lf 3260681))) (node (node (lf 18143619751945) (lf 112159514869836) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033746499) (lf 954875282463555660) (lf 5033746499) (lf 5033746499)) (node (lf 13134568224772871192612) (lf 9372026973210245202010) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3277113) (lf 7969930269934786052116) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335435) (lf 3375481) (lf 7453376406470775062560) (lf 1335435)) (node (lf 6644129827) (lf 819738698689249304) (lf 6644129827) (lf 6644129827)) (node (lf 44535388921869) (lf 136347495612460) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574799) (lf 720650713478463496) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 918813498284261508) (lf 2953019403) (lf 8781560002974881234992) (lf 918813498284261508)) (node (lf 128654538793098) (lf 1080947480969527320) (lf 128654538793098) (lf 128654538793098)) (node (lf 981901281160872082) (lf 8855464076158700388406) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8523817079) (lf 6125012663782550487052) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161240211) (lf 136348502523948) (lf 14161240211) (lf 14161240211)) (node (lf 7986470967) (lf 136347495612444) (lf 7986470967) (lf 7986470967)) (node (lf 14698496154) (lf 1053958868151484500) (lf 14698496154) (lf 14698496154)) (node (lf 3293463) (lf 6125012668180596998164) (lf 3293463) (lf 3293463))) (node (node (lf 119307817394313) (lf 1053958868151468043) (lf 119307817394313) (lf 119307817394313)) (node (lf 55531042086981) (lf 125355600674902) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040927399) (lf 9372063010803357253738) (lf 16040927399) (lf 16040927399)) (node (lf 3211591) (lf 6493992586751244533782) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 7674728330355460833316) (lf 11074084997)) (node (lf 125355601207458) (lf 1008898685709058072) (lf 125355601207458) (lf 125355601207458)) (node (lf 1695823) (lf 1144042956669141036) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 7305793433487435923464) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695889) (lf 131950724382748) (lf 8560226106682844512324) (lf 1695889)) (node (lf 4228259887) (lf 9150666008041444212760) (lf 4228259887) (lf 4228259887)) (node (lf 118761551593620) (lf 1144030862041055290) (lf 118761551593620) (lf 118761551593620)) (node (lf 136905775456473) (lf 7969714092754625363980) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 83572884127876) (lf 1026920777309929483) (lf 83572884127876) (lf 83572884127876)) (node (lf 450585) (lf 1144050653250650140) (lf 450585) (lf 450585)) (node (lf 1843297) (lf 9150611997831264501844) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 7674566191972782178324) (lf 3277089) (lf 3277089))) (node (node (lf 119857371897994) (lf 131950455947350) (lf 119857371897994) (lf 119857371897994)) (node (lf 5839052867) (lf 1080989266169692260) (lf 5839052867) (lf 5839052867)) (node (lf 1908841) (lf 1044953869060997208) (lf 1908841) (lf 1908841)) (node (lf 3473749) (lf 7674728322658879438870) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1122313) (lf 83565836697611) (lf 7305793449980110340134) (lf 1122313)) (node (lf 11745419427) (lf 1116976278525018136) (lf 11745419427) (lf 11745419427)) (node (lf 16040714439) (lf 8265060179407863906358) (lf 16040714439) (lf 16040714439)) (node (lf 13577312605488510992432) (lf 936823495592640520) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214731785) (lf 11275427926) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 100059182366748) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769431) (lf 1117021358502264890) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114775790) (lf 7453340366678639755276) (lf 17114775790) (lf 17114775790))) (node (node (lf 100615985504407) (lf 9328836666) (lf 100615985504407) (lf 100615985504407)) (node (lf 96114251522628260181950494) (lf 100066833121334) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6778806307) (lf 1080989262411497558) (lf 6778806307) (lf 6778806307)) (node (lf 3457325) (lf 7969786154746709934100) (lf 3457325) (lf 3457325))) (node (node (lf 2080595991) (lf 1144034161180262490) (lf 2080595991) (lf 2080595991)) (node (lf 5973352517) (lf 1080963973643681836) (lf 5973352517) (lf 5973352517)) (node (lf 1117024664621449384) (lf 6051198663690790535176) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3375457) (lf 7305631313796454940698) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 909811793433018394) (lf 548883)) (node (lf 10625756950164750401552) (lf 1117021359777448042) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 120410282221763) (lf 116554004594732) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742797) (lf 5903651732698609958920) (lf 7315742797) (lf 7315742797))) (node (node (lf 24740957921293) (lf 1026904284635267083) (lf 936842187290312746) (lf 24740957921293)) (node (lf 1400875) (lf 9150503878454858579992) (lf 1400875) (lf 1400875)) (node (lf 1080978823360118928) (lf 8265123229802647207990) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 811091) (lf 8559955859918876213260) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 112159514787884) (lf 1812127763) (lf 1812127763)) (node (lf 3959840787) (lf 128649974464540) (lf 3959840787) (lf 3959840787)) (node (lf 123159866671256) (lf 9150593979034708475980) (lf 123159866671256) (lf 123159866671256)) (node (lf 3293453) (lf 6272568606372032331796) (lf 3293453) (lf 3293453))) (node (node (lf 2214797321) (lf 1053954472319729740) (lf 2214797321) (lf 2214797321)) (node (lf 14161584323) (lf 1080976072030158924) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 9371972933313251541088) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440955) (lf 5903651740395191353366) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597603) (lf 3473785) (lf 7969930276531855818784) (lf 1597603)) (node (lf 15235063971) (lf 1008889885857382424) (lf 15235063971) (lf 15235063971)) (node (lf 12249124497688531386380) (lf 1117012562409111596) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13503584177088541343790) (lf 7674584199774221926408) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 253969) (lf 9328607260) (lf 7453376422963449479230) (lf 253969)) (node (lf 59926672416811) (lf 8412697165899917639704) (lf 59926672416811) (lf 59926672416811)) (node (lf 1531272257522516036) (lf 9150639002936354357302) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800631) (lf 7305604284502109274124) (lf 8523800631) (lf 8523800631))) (node (node (lf 46731190509587) (lf 100059450884107) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015642841255) (lf 1144034160575987740) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690034767) (lf 8265123246295321624660) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244315) (lf 7305604288900155785236) (lf 3244315) (lf 3244315))) (node (node (lf 972865490711134344) (lf 1117009263874179083) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 125908377247941) (lf 139649252048982) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040878247) (lf 738667312957390860) (lf 16040878247) (lf 16040878247)) (node (lf 3342663) (lf 747680007824130070) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 7674755351953225105444) (lf 13221601413)) (node (lf 125355601207428) (lf 1116985076766146584) (lf 125355601207428) (lf 125355601207428)) (node (lf 7449747535) (lf 918834384642457654) (lf 7449747535) (lf 7449747535)) (node (lf 17114718415) (lf 882780300064096264) (lf 17114718415) (lf 17114718415))) (node (node (lf 1302663) (lf 136348770959388) (lf 7674755370644922777670) (lf 1302663)) (node (lf 7449468971) (lf 100066832859164) (lf 7449468971) (lf 7449468971)) (node (lf 48934106488855) (lf 1026940568519524410) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040507) (lf 8560027917512914272268) (lf 1040507) (lf 1040507))) (node (node (lf 116558232961156) (lf 1053942377691824182) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576050203) (lf 116559507521580) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457315920) (lf 9150666041026793046100) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211559) (lf 7010501419716539875348) (lf 3211559) (lf 3211559))) (node (node (lf 18143888236557) (lf 136348770959446) (lf 18143888236557) (lf 18143888236557)) (node (lf 13893165251) (lf 1117021361723605098) (lf 13893165251) (lf 13893165251)) (node (lf 8121098345) (lf 5903588682303826657288) (lf 8121098345) (lf 8121098345)) (node (lf 3408215) (lf 7674755344256643710998) (lf 3408215) (lf 3408215)))) (node (node (node (lf 92919001391241) (lf 819738704393715736) (lf 7674755353052736733222) (lf 92919001391241)) (node (lf 97318121824421) (lf 7822239225953552613400) (lf 97318121824421) (lf 97318121824421)) (node (lf 62128917192783) (lf 9150503894947532996662) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192074449) (lf 1044909887320735752) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5436088337) (lf 123156577738848) (lf 5436088337) (lf 5436088337)) (node (lf 1369155862660497452) (lf 5771722780) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 66526426882073) (lf 1144050653250650170) (lf 66526426882073) (lf 66526426882073)) (node (lf 140204243271870) (lf 7969876222341210996748) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 819738705199775878) (lf 125351036928011) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 17114325167) (lf 1053942379637981238) (lf 17114325167) (lf 17114325167)) (node (lf 15369789603) (lf 1117021358502264918) (lf 15369789603) (lf 15369789603)) (node (lf 3244337) (lf 8560145015501272629268) (lf 3244337) (lf 3244337))) (node (node (lf 6375596055) (lf 1080987063388209163) (lf 6375596055) (lf 6375596055)) (node (lf 5973254153) (lf 119852807700524) (lf 5973254153) (lf 5973254153)) (node (lf 61030076604459) (lf 7305577260705321746440) (lf 61030076604459) (lf 61030076604459)) (node (lf 3514795) (lf 7969732114849716273178) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 7453223284083444187168) (lf 1138821)) (node (lf 123705863905425) (lf 1117024657037197323) (lf 123705863905425) (lf 123705863905425)) (node (lf 129207314768067) (lf 1080980466318344236) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584194605) (lf 7453178234893030866952) (lf 7584194605) (lf 7584194605))) (node (node (lf 42333143932933) (lf 1116976278524854279) (lf 7305793455477668479024) (lf 42333143932933)) (node (lf 58827831894059) (lf 8412670144302153367576) (lf 58827831894059) (lf 58827831894059)) (node (lf 5839167571) (lf 9150566945342316298294) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 6051207673089068548108) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 119856096297004) (lf 10134659219) (lf 10134659219)) (node (lf 417813) (lf 1026932871938015260) (lf 417813) (lf 417813)) (node (lf 1117015867454554264) (lf 9371972922318135263308) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3260687) (lf 7305586274501646270484) (lf 3260687) (lf 3260687))) (node (node (lf 84122774184073) (lf 1144026463994478603) (lf 84122774184073) (lf 84122774184073)) (node (lf 15235342531) (lf 981901278274338900) (lf 15235342531) (lf 15235342531)) (node (lf 1044961022799544484) (lf 9372063005305799114848) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3162431) (lf 7674539171474529533974) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1409359877) (lf 3375485) (lf 7453250307880231714852) (lf 1409359877)) (node (lf 15235113123) (lf 1143997876691763224) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082829) (lf 1117015860944044076) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192090831) (lf 7969741112153366380552) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 385055) (lf 9328836636) (lf 936853182406590526) (lf 385055)) (node (lf 26941055082509) (lf 9371927857734559154200) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530437) (lf 9372062982216054931510) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130743) (lf 693631314737446924) (lf 16712130743) (lf 16712130743))) (node (node (lf 5704458261) (lf 954863185889493046) (lf 5704458261) (lf 5704458261)) (node (lf 135802505322663) (lf 1117015860944044060) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825498701911) (lf 9150566961834990714964) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391773) (lf 8559982885914686996500) (lf 3391773) (lf 3391773))) (node (node (lf 50031738724379) (lf 119856096297046) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026937276964839618) (lf 1117012565630582874) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040648871) (lf 936830094608564244) (lf 16040648871) (lf 16040648871)) (node (lf 3342667) (lf 7674611229068567592982) (lf 3342667) (lf 3342667)))) (node (node (node (lf 73735) (lf 83564762955783) (lf 8781623046772594769956) (lf 73735)) (node (lf 1324087979878400006) (lf 918817891967926296) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 6375989319) (lf 1008906378532044854) (lf 6375989319) (lf 6375989319)) (node (lf 62129856946281) (lf 7969885227341442498568) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1695903) (lf 100066833522742) (lf 8560226107782356140102) (lf 1695903)) (node (lf 11879702699) (lf 11274993692) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151174) (lf 1026943867054456890) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 25502367852) (lf 7453250294686092181516) (lf 25502367852) (lf 25502367852))) (node (node (lf 30238650343447) (lf 1116992772206690358) (lf 30238650343447) (lf 30238650343447)) (node (lf 94905178124557991190806554) (lf 125355600674860) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709622460577) (lf 1026940568519524438) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326247) (lf 7969732111551181389844) (lf 3326247) (lf 3326247))) (node (node (lf 1279039888305635340) (lf 1008926172627337306) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 7047012421) (lf 100059450884140) (lf 7047012421) (lf 7047012421)) (node (lf 15638241449) (lf 7231754255613330292744) (lf 15638241449) (lf 15638241449)) (node (lf 3391835) (lf 7969930271034297679894) (lf 3391835) (lf 3391835)))) (node (node (node (lf 756688309476966532) (lf 918817896196046872) (lf 936839988267057190) (lf 756688309476966532)) (node (lf 128104984289447) (lf 8412535036313332006936) (lf 128104984289447) (lf 128104984289447)) (node (lf 7584096337) (lf 8265096208204882935862) (lf 7584096337) (lf 7584096337)) (node (lf 132507124957392) (lf 5903624713299868942348) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 11879456909) (lf 131952670728304) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849705) (lf 136347495268380) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120901717) (lf 8634031101774372962380) (lf 8120901717) (lf 8120901717)) (node (lf 3260675) (lf 7969903243938975268876) (lf 3260675) (lf 3260675))) (node (node (lf 18143619768341) (lf 131950724382778) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564849) (lf 116559507521594) (lf 1564849) (lf 1564849)) (node (lf 15772442819) (lf 8855446081551400173658) (lf 15772442819) (lf 15772442819)) (node (lf 3391797) (lf 7969876226739257507860) (lf 3391797) (lf 3391797))) (node (node (lf 12819112095) (lf 1117015862219309152) (lf 12819112095) (lf 12819112095)) (node (lf 7047094281) (lf 131948912001068) (lf 7047094281) (lf 7047094281)) (node (lf 109412288167125515646877738) (lf 666607517949919240) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3457381) (lf 747682206847385626) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 7453277327278972731424) (lf 1204359)) (node (lf 1335331) (lf 1144050653250650123) (lf 1335331) (lf 1335331)) (node (lf 8634058123378647646346) (lf 123151745466412) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 7231844327605877866504) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 1143997877564981272) (lf 7674755358550294872112) (lf 81000833945388945089052676)) (node (lf 90068884532267570048622602) (lf 9371900836136794882072) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916739) (lf 8855446061760190873654) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 7453160222693544607756) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 125353654517804) (lf 10403111059) (lf 10403111059)) (node (lf 3691405351) (lf 1117009263874179100) (lf 3691405351) (lf 3691405351)) (node (lf 12765696389844703002650) (lf 9372062994310682837068) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227925) (lf 675621314274443284) (lf 3227925) (lf 3227925))) (node (node (lf 119307280507017) (lf 981901273039798283) (lf 119307280507017) (lf 119307280507017)) (node (lf 6778560579) (lf 1080980470076670036) (lf 6778560579) (lf 6778560579)) (node (lf 15638225095) (lf 9372026978707803340900) (lf 15638225095) (lf 15638225095)) (node (lf 3309887) (lf 7453205264187376533526) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483134469) (lf 3473789) (lf 7969786163542802956324) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 918826693161484312) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 936861435992506508) (lf 1117018059967332396) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175194287) (lf 7453250292487068925960) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187979) (lf 123154631229468) (lf 7674755369545411149892) (lf 1187979)) (node (lf 11068532859376786243596) (lf 8855464059666025971736) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 118761551708356) (lf 1144026463994478650) (lf 118761551708356) (lf 118761551708356)) (node (lf 2039929) (lf 7010483400919983849484) (lf 2039929) (lf 2039929))) (node (node (lf 5704425477) (lf 981884783653765174) (lf 5704425477) (lf 5704425477)) (node (lf 1107989974220161190) (lf 1144039658134208540) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825364451407) (lf 9150593983432754987092) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522845) (lf 7010483405318030360596) (lf 3522845) (lf 3522845))) (node (node (lf 85232590957989897477251082) (lf 125353386082390) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8412670172895966150788) (lf 1080987067146436704) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071984269831225510) (lf 1044925281758674980) (lf 1071984269831225510) (lf 1071984269831225510)) (node (lf 3342673) (lf 7453340372176197894166) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122439) (lf 92369178386456) (lf 7453277330577507614758) (lf 1122439)) (node (lf 11342766243) (lf 1008889885857513496) (lf 11342766243) (lf 11342766243)) (node (lf 14027448519) (lf 1116992771199549494) (lf 14027448519) (lf 14027448519)) (node (lf 62129856716849) (lf 7674755336560062316552) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1140957193) (lf 116559507939412) (lf 7969930299621600002122) (lf 1140957193)) (node (lf 11745452199) (lf 128654135607324) (lf 11745452199) (lf 11745452199)) (node (lf 5973401685) (lf 1080989262411497530) (lf 5973401685) (lf 5973401685)) (node (lf 14093884496544902529086) (lf 7231916387398939181068) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 84023517546404981246148614) (lf 116553870163979) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 69823216705567) (lf 139649252048940) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709555343520) (lf 1080987063388209238) (lf 123709555343520) (lf 123709555343520)) (node (lf 3260715) (lf 6494019607249497178132) (lf 3260715) (lf 3260715))) (node (node (lf 2214846491) (lf 1080983766665396314) (lf 2214846491) (lf 2214846491)) (node (lf 5436399625) (lf 981884780365135916) (lf 5436399625) (lf 5436399625)) (node (lf 136905372803301) (lf 8781280757807751200776) (lf 136905372803301) (lf 136905372803301)) (node (lf 3539291) (lf 6125039693076896153626) (lf 3539291) (lf 3539291)))) (node (node (node (lf 221195) (lf 83571944112152) (lf 8560081977201117233194) (lf 221195)) (node (lf 128104447385737) (lf 9371765728147973521432) (lf 128104447385737) (lf 128104447385737)) (node (lf 132505178595533) (lf 9150539923744552026166) (lf 132505178595533) (lf 132505178595533)) (node (lf 132506722107568) (lf 6493920523659648335884) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 14026940553) (lf 136350717116427) (lf 14026940553) (lf 14026940553)) (node (lf 132503030800529) (lf 981884780365135900) (lf 132503030800529) (lf 132503030800529)) (node (lf 6510288921) (lf 1026932871938097228) (lf 6510288921) (lf 6510288921)) (node (lf 3514795) (lf 936825694615896076) (lf 3514795) (lf 3514795))) (node (node (lf 2214797335) (lf 139647037456442) (lf 2214797335) (lf 2214797335)) (node (lf 12752126112) (lf 128654135607354) (lf 12752126112) (lf 12752126112)) (node (lf 57731139018789) (lf 8855464095949909688410) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522869) (lf 7969885233938512265236) (lf 3522869) (lf 3522869))) (node (node (lf 1318945) (lf 1053967666459263076) (lf 1318945) (lf 1318945)) (node (lf 50032947060803) (lf 112155958018092) (lf 50032947060803) (lf 50032947060803)) (node (lf 129207851638955) (lf 6272568599774962565128) (lf 129207851638955) (lf 129207851638955)) (node (lf 3359083) (lf 7453277323980437848090) (lf 3359083) (lf 3359083)))))))
set_option maxRecDepth 524288 in
private def p37040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4652937c05724dd4a3e25e8148a51b48f4106526b870e49aa8ead1d501794a2e165919aa513041494252878f4e1ec641a87b0a50b022416b80da883b022c20e5283820208722a2c6db0a894a060db885ca3af02f48eb815ca4ff0cd41ba527d81ee49ea210c08b084149ee03182d901b549d60f4807f24e949e6191919aa4ef0cb48d85275821e0cb49035273854200340dd45ed8bda4422938d2090eb949be17991412335468e8d180bc8e371c6c05e526d80ae05f40ae526b8bde1022934c7110179481605e8711106648128ced19d04a9499e0c091b0a4b3496405e481f9076207c34a526580ae00e40345263869e0d82930d2090edd0f461c583d0a4bf05f407382c5236149760ee925aa363015c8f087e50eaa094c00680052361478602b87090e4e47828ead1d504b1496e36d8364a4b31c5c3cec80f0f39495e33a8302a4ab152c8dbc0bd236e0832929c10f03ce02041a7832d0376490c8ec872ea383004c05e91c10de549463f287608f5f1e8c3d7524f8f3e49363f28732a49708ac12247138e2602f2924d20b040d491e028924584520912921c10f02b50a6e1a7829aa483126c296851ea31f018c8c7523f90921e3641d878ca47b47643a2523b901e1d7a91cc29d246f027491ac7610fca1c3a919c08501ee47ca918c2190abd48be16c826ca45b1b5c414883b10711bfe37f87c8a31f0b648c7522b90921f5e41d87d6905720b441552298e3202f2913c7d30fde213a3e1c83b0f8544fe3ac913f05d94896132833e8dc31ab429b86e0a44707ec1ba5221869629e290fc04301e6017c8f2521d86160d6c1a9521b81ea474a422c847108a45d290cc19b00ed485e23080daa42b011403b521381e647aa8c9c0c30192464a908c0bd23821d6a907c8330eb145260239148a41b20943a8520b8e8a48264128704a403016c900520780b202f48eb8162a40b1dac179478b908e1e2a901c75b0eda0bc2900c03700d147fe41a870aa3fb465c17851098d2a1b5c884881ca3f747dc37051f9a2ea47de36b9109108946a634a91a90fe147d607c91f3809a02928f8c08100b608948f3829d0e9e47be41a875aa3ab47543a851ed80b6479a8f5c0850086029238ac71501791ea641287a8a3d31d543f287aca3cf089412a51e582ea01ca8f1c38709a60f3289bc18123291bd602291368de301640748181017a1c4438a86f10dea1c0439191e180d2000c0ad511b808e446a8efc09d05da1c2c3b6c8350ed9477604591db88ba036a3b9c773017947664128722a3af1c8c8eac8250e291dce38b913302b51bee37d8772a3a702148c9472190661c828e8c0590072039c0be919580d202f48ca8700a39f203c39851cda2820bb28d6d1ad0e99472e0f3815aa393017c03951c790661d328e2c05f00e1470e41a872ca38320d438951bf8e8208228d1d1a30e3146f602d8253040e1d344198740a377081c8dcc0bd236f46543a041c7810e071a8dac11702d546ce392880f0ea546c60ad8069235f1c848d6c8330e0146ae3a1871d906a1c728d4c8471039093e044824ea34f010c8d2c19b00e5468e12991a18df61d528cfc849100320ec400519d8eaa02f437d8718849f0b841534247848e006c127519b844a094a8ccc2ed232f02f43b5919590661c428c9c04b0149464606180c506e9463e114826c80ef017c03b48198cce1bf637e8818a31b1a9c36f90f5a1ea1b128c5c01d005e09128c4c049222d461e234843a8397021c0e551858c761ba28c1c4fd08ee173c8aa46ff8dfe20c28c0c2030aa145fe0db81d4a2eb1a9c8b9477790761dda2a9c6d70aa645d441c517d8d6e1b2a8bdc22d006145e63e284b0a2ef1abc370517590761fa28b9c6cf0dc11de642288470ee908be36b822f0ef120864108694a2e3121c33e516f8e721f1641687c4a2db17648b5c6b50d9145a63ee87ef0f25459e3e087d5908e1f528b2c7c10f9b211c3e651638e7245864168778a2bf0c0417c80daa2bb0b84151515b85be0a928acc3af0875455e209843a902b1b3c36e8665108a211c40a51558d8a454e2a78493905620b43f5448b8916031c249515189be453e24b84aea137006401683b89ddf3bbc15b909aa29b08ac151514b80be03f413d8070a293017c13f8076a28f045c0a35145a28a39941ee8e56a28b44ec73483e11ca9450e17891418e9a44fe419876a8f2f20cc3cb513d818e035c10e513b87e60f6c72d513980ca0f4289bc05f01f6068403951358f5644ce4078724a263184c897c589225b1b5c3fa822f905a20f2116c22d045e1a8a895c06508c60f42891c05f0206448a894cf891e3e133c7c0447b889211ea893c0fb03ea066c10e512581f6017c891c1a700e51f8641987e0a2431acc365511f8d6a1b2a88ec05f01fa09ec03a511b80be09fc03a511381160e34889511988be124288bc05f01fe01d288ac05f01fe01ca889c43508ba1062888c45f07a1443e36984010c1e443628e910b8dae1f54884c847106d441e17182a6a20b08c415151038da6183c20085f4a20320a43f9c83b0fe543fe369861d21fb0aec87dc6d70ece206c41f50f98d421a641328342a1ef1b4c2008520a1eb209c879c847108943c628586caa1df43bc69e84e11abd43be27384f31a5143b624f84a1006143ae369852d09361472874c6150859321627584fd1909439e23984771a1d) (ReplayFast.packedGroup 6 0x1c2a8aec05b2515456e087805923951d460ef8750a29b03cc02191c4a27f018c917512b8da64902370c6cf0dc14466044915aa22302248ae5105811245323acc06522211d3607f91188833022c20c40ab810a02aa136c06304d9106e045841a883f022c20f42a381120a8a152c08905490a9e04482a68e63022488242a981120aa20b5c06102d505c6030817082e701840b9407980be01e2053c085014d02a604280a882df01840b7416d80c205b20e2c0870389072604381c88e230e4c895470581fe446a29fc04922490f2e02180f3239102f6174921680e70f2c03980bd20c5094e07682c500b6061c900870110661d348f340bd86fe4204112900100fe425416291b51ed602f477380e3055a00f40e89238817b40048da8f6b2102089403f9095058a021407a80bd1c8a03a4931817524021c044198759053a0aac8f99042817b03d403091a680e70f2c039825325720b1c05e853f1fea3ac47fd8fe900fa0ab4112829d0df2466a29fc1e90a7e016c3828e3f1dae40740748035039e063c385d24900d11c1603f82c7069e44fa29fc07f058e416c71a901b1da60d3c07481cf006a0ab429f40bd8e623fec76b8e3f236a3d840c581d120b638fc074805b03d201fc01b82c724021c043818705106620d441287110e161dbc05e809f05e6108c223865508d64ad48434731858e02043988ff51c2e3ac411280e9055a41ca398c081236a0b1c0f4834f0e6244fe112913f05414af66f881d11bb11cc60408ed31eb60ab408681d1053e1cc40dd51b583ea01840ca91b484a7094c95ccfff20be4ade8f5907a8ea301fc08681cd0375094e03983cb0ea238fc129837ea56315dc0184253a0b603a402d82c7010a03d49318175032a3d8419192010e0220cc3a68253044247cc81b476790361d9a3a8c75106fd4aae27e834ca3eb078c074822500b602041638085030e480438087051066209438887590e8a1dbc05e829d041a0bcc155846f1fda47d48055279830e0734939c725040d1d4604082c700e60f2c939822524c605d40ca8751104a1d74150834f1c2e3cc495391ad00b649e2953c0e9240149ce07a82c700e60f2c71a8ff500ae03a41a7926302ea06547ad803700d21c0441987590a75498e0fa923d80c205ac07a923ca4b303d4052523d8032029604280a4a46f01840fa819b02d547ae168875b80fe08941a782a10eb620d43cc81e90646498a039c3cb00e60dfa8f2c109022e1ccc8d8d1b1039e073474351b19d8a07447a2476181020d3c15087610fca1c3c39980030139466e16390aaa27f1d7441287518ea2016c1639278a15703b41765073a27e0a723b6c32325551d5615682ab1d951cce04081e9069e4adc0dd472d81f647aa392c0810e8e1d0c40788350ebe1cb493946f98eda1d6a039c06103ea066c0b5801900e514fe91b829e80e701840cd80fb00e50f2e29f83cb20c6425480090811f7e0b140f382250df2408407692131dce073c194817f23791be6112810f03ce01fc162805b0df23b9c156829d0eba20943a8832923351be6162805b0652466c3a9880f0e4a056c0bd921b1ed50f2e1e58fff20be41ec7dd807f03d20d3c1688225065a4ae21e5c2c724261ccc8398ffb1f6a3b5c03f81e9021e0cb407183cb206e1be480e81cf02fe1c660f4872f247a081a37cc04700be03ec8f2832d0e5e1c94407875323610f2e071805b00be088415b803f04a61d543a687e510661c6437c870f0e4e1dac05e80130142058c1788381079611ac8429111210d41ce1638081044a42ac8398f94a1570894040805b058e0cb492c832d044a020402d82c7069e42ac15052599d620ab414e90aba1561d72399c2c720b63fd47d68ed3010207a41a7810f055a0a7c3b087e50e6606ec0e781d12036490e37a8f5aa363016c1638258a15720943a8919aa0e70d3c150875d104a1d4402d82c72552466a397c1e900b60cb4921453f8a7e4ac48004723805e00b41269159029d0f46034803b07a242aa29fd2a72362417c82d8e351fea3eb495481788a77020404282a1044647cc8194179821e07a40748057069e02041638179038241cc29d920702c614fc393879f06cd14ee29e853b24b20d9a0bcc0570e5e2094391924302fa05e480d92bba4363d6a8d8d2a7255246c2959c557092146c616892b31c2e3ffc7ca80e903da497c8d88fe902f2486c79852b385a201fc0f492b3069e089495cc2a10eb620d43cc9262a56741ec16881e925654ade39882a0a47718d43764731a4761cc295ac103091d4a9e95392b103d24aa495a905f20b638d47d682c701d2060493191e10f3f1f943cf52b583d20b4495a8e431f763b840c080df23614ad616881e925564ace7da8e3f24cf03a493352ab85a2016c0f492632556466a926d24d0ea94ac683190951c8a3efc16280e903024abe0f392ad865246c2955c751104a1e6a954c323064a3eb2953cff52002385c7ff8f9505a20cb4074818103da46c2952c53718391ede3d187b6a297011c8a54071808a01c2395c8330e554a8e085817702b54a860168019077901d602f8074a23b011c88e529f83ea036a94ec1650251484690882a0a20f0224883529b8092445294cc2b701c6466294bc0fb23911c5e38b80bca4a7016c9295295820a117c06d510f8936443a949c28100e9469603091a480e3065c038529180ae)) (q (ReplayFast.packedGroup 6 0x41ac7cf81fd24eb045c0b5526d9d8a46c49368f44905b49d46ec82ad105949d637a80fb24e2011c8e4819b24f20ab493a5279a0d63a7a93ac22505860a74928870f20d63c6474f803d03a20272938c22524df02041959073055a3b2a936c03d0139497e050925f0096486c71180f3239249ae0cb9262a4bf497c9098e22a4070b0c901829ca4d3184c4055263a0d63e7a92fd213248337c418c87991c5941be8968586a0d70ca48ae91b322b541a602191c89b8316441de452f81e601d2264c7d50a5e1472050c0a1203603b46e08e35099203b40ef818f065640cc02692391eb6490401d9069014a03e4835906ea4931c0438387090fde1d1c37d820d08de0bca920c05701da0b0c04080690e021c1c38487ef0e8e1bec052820d05e603e4237906ea473077c0e680370e1548d62c88246a0eb03e4838c439014d41ae1fa83f707be41c483a906b23bf12f42c890af87160ef27d6c22300720a7493880689b83028480d80ed2426132676981cf055a0b0c04091df000a41ca1e2c03f0446027491a829c8657020415590ae814301cc1e28ed301c60ab416180a11eb6074401e91de8643062c03442f1808e4a5a113c34b10d1028676980e3055a370416186f51c6a00d491c8175032a068c0348fad20e21c04381870903ce043c84a8721241e47fc37d83210656057414e80a105e213241138615221148e60fb803501c60ab416182ed0ede4824034818123f23eb2857c22320e50e461c8838f0d45425603491af22b50f160bc8799206505e618c92ba80e701cc18e8179078a42547ff907b059a0d3c11290af054148be8fb86dca40303ec0d08045238947ce0e88344878b0f141bf4723907a14ee3f6854e878b01cc0bc87231ff60f1476b833d01c642040f4807f058a016c18e91f31c7e00d4900874f2342471c8ff870924521dac034844705e647ec0c9846d013e422484384230a764876081848ca4030b1418e8258a3f707d40e88f61032a47e608b816ca3eb1ef441e51f381f6066c8e6d1cd206e47c602391c8a39b038c1628221056e473412d472382f20b141e28073063a08943918eb1055a42ce857829c8e4708941628723215f1d74906825a8e470a8414e834f055a3b9a1e2c179078a425495b8ffe87a305f48ad43c5a42605e4039831d07a23fec71f83c5203a20cc8d38fb51ec2012c391819921120fd4843908581f20292391c31d10661c8c7da43c5a10207a403f831d24363d8408683c5044240dc3ccc04d24b114ee2ab908b089a421a1e2d21b1ec200dc07482c500b6096c3a791a12452111c3798381078a44e484243d182f20b14909805b00e60c74040853b0f323914800902101d220cc0ef825322ba3efc7b591a100c21c2491484470e4605d40cc83d121660f8c8574799844a0b1418e915d0e9e1d4c8f787470f0e0a841a78e171fd203a48fa883303c63cc47ca872302ea066410692ab20191c8e08b919302d914ee18e87231c8a45748d08709243614ec7b54723863a0894162915d0e9e46848f7870905420d3c70b921b1e6214ee0c592a686c347cc1504345821a1cca19ec33d0d360d1214fc6c3069905e6039831d1fea418c82d905f069e0b340bc8ed3055a0a7c3af879d239505e67fa906303d2416c166834f20be01cc18e8085242638d407481791f5a01848fc901b06c247c43cc8f5b23de012c08b82a1043e088c01890330a7602ac07c8722a3f33fd40f4834f01ea0b3429d91f38ebe1e741b051f183be49e2839c2c320e51d8616687608e47007439151df80fa477a8f3c07d2531467602d919ca3ab016c8ea51e38d9e47ea8e8c04523914636162926ea2ef07848e84733859a1cca14dc0810535451616382f2a277020c935454588b61512874c2d124e9211e22991e290871b3c8fc48418b8e451241fc1e1254520ee03292929073019494a483583c249b2419c1e124bd20b616591f0904b1b5490e48218d9e463240dc6cf22ed204e1fa913a80d3015c03445f58da217d22fbc6d10bed17ce36885f28be31b442f8451d8da614720ddc07f0375028603e80a0853b020414e41bd80fe06f20e0c07f0381027603e809c879b01741e641bf80fe06fa12bc05b04ad096e02d825a84ab016c12a425980b609620b1c05902c5057602c815c82bf01640af416180b205820adc05902b510160418404880f020c203409f80fa027a408c47521d10a8604082a08813020c20446dd8d9e1b721a8c6d506a1148636985208a3f1b4c28f43578daa0d5a1aac6d506a90d4e36a83528dbf1b3c36f46e38d9e1b8a14fc081053d01c60308070901f20b441047d1905a1f423fac82d0fe9202e41d88388e6f20ec39b4785904a1e1238fc8250e3d1fbe41992688f4b20cc40547958f4a1e523bfc7a50efd1da63d287688e7f1e9439f47ed8fde1fb23eec7ef0fb91f4e3f787d28f931fbc3e447bd8fde1ef239ec7ef0e79201640d88048f77206c3dd47f790361fda37bc8470ded1ffe42387fe8f471e8c40947fd8f461ff23dfc7a30f7d1f963f288108fc7203c3f14787901e1e1a3a3c80f0e8d1bce41a86f28e9720d43a546d790861b5a41ec8410dad20e641c86d6906f20dc36b4823907e1b5a40ec83d0dad1a5641186948def207434a40138dee004a379c6f300251c2e07380570e15472e1a781e9059a0d828d3c05703be03a40c38037039a) (q (ReplayFast.packedGroup 6 0x427c3ac91ed07020e2c3a786f300824262815c2cb00b646ec223845920551d5682f8fff20d63eec0fe901f03be089403f82cb07963b840ca91c9018e03fc84f90110eaa4272808c16d201700b489c5003808e01d218fc0fb014241ec82f8fff20d63eec0cd82538dea47247b28047063240f20cac045008e3d9481e81d10789028603980a104a606540ba831f1c7e063c0c0818b203a3ed47b08dc383ee47e2396c39107790c7e0ba831f203a06240bf8f6125163ed238ec1fd02d90c7e9358ed701f605d418f8fb5239a03ec0ba831d246e11ae00c91c8863f05ec37a8f60832b02841298ffb00e6065480e81df063e38fc2358ed7095b00d40e7870a88d7016c162807f01da077c23590871f524212235d08b089a495218fd01d1ff6077c07682c506b21c749608fb503fa1cb40e782070e8a483412c8ffb203a03b4162871d25823ed40ef81cf040e1d1438f874323fe470c02d807f0e821fbc3a486fb05e60bb415c846b063a0c7c6e1446b839e065c0cf8f612112043401e92bf013e05043c8846b095a1eec2164dc39ff640740e781df1b8605ac08481bb0ea34adc1a8472d858a1c749608fb503be03b43968751032e3d840e68fad840e1d1490682588ea30f2c76b472d9dae0b1438e92c11f6a077c0768359063e0f2c0cb8f61039a081c3a287430e9248348e186fb0ea20bb417983510c2e1e443b3900305791c760ef80ed0e421d0410381cf0a9b484c76b41958142094c7fd82c5032a037407180e91dae38fc02185a90a99065603980a104a63fec396900b1dae06540f5908a832b38fc01a80690e061c748ff87010e560b149578fb503ee01fc02d83590fde06547d6900f803205b20cac19d032a42247b0810d03a206f40dd8141013e027424c8317095a18741a887910f261eec3ee842d089a14727d6c2c51c7e00d40348701238e4abc7da81f704b20c748da8f6106323eb481b500b84a63f52803c33906621a8a801c22104a93f567d492589fa315ac3034fad863a0d2491e4fa9809601347d4472d84a61cb402280471f533d8418c90368e5b094c0508ffb252e066c3968fb49cc315c42e0472d858a16a6194915b0e4e468412c454da34a3ed2129c0a1044a094c15680e3010241ca129c2531d6215340ba85a92532063c1e58e168b5305d407a921b1e62062c8348e168a9b02841298eb10a9a16a40f2900e8e1f065c8e445a981da0cac7f6804d0102484c70b85a91e62474c07c900b07ee39841fa901100d2403401d83df2006477c80345a981da0b1402d92a70e021c1c38487ef0e8e1bec052820d05e603e4237900a8a9b094c7588fe90e5a385c7d687991fd9094e05080730e1e1534129817502fe062474f928b1d0d094e11280ed24de49e47d48dd904a63a1c028914703323bdc7e8803b1dd601441fc83e31df63bcc2c890af0b5212ec9204fd181da0b147e4d27100d13ea693c822501da49bc0ef81ff008e4b1c8d88e2d832e451a2a6c70f014201cc909854d031e077c0768fad1c5a012c83591d30186031c07c90bf07ee0fd4730806900760f7c7d481171f9206640b64fc9a1824ad48684fa99f523f147e48fd523be3f4285fcfcf217e437c0cc9146a17f03b48d3806900760f8c85f92b5219d469e16292709ee7482c1044e6181da0204162805b249138b67d681df01da0204162805b234e3d4c02680a501f23e0c9248f728a9b15340ba817f0312381c9458df08a9b03b41958e2d009a077c162906b1c0e4b1c0e680a51be203e472f9147033239842a692c504194b1e07682c5040e4b163a292c3a41a47b2960c32922b50f1615883c4a57f1d4495dc30906a102867fa80a120b54ae607c8033007641c484c4013a266004a95bc78b106d3dce0638f7307be3dec95ac38b22714aae1c583b8a54700bc1dd52998e1e3fa28a1c2c50cba450c12a50a3889a428a853c4d302c540ae06d82e9214d20b637d82f28e1f028411282c300e61c3c074882d20563b141568035053a1d74904928f00d14a4e034803523f249e2815c37900e520b63878073105a40ac947c18b1e8a05d40c08f9f251707f48fc502b905a1c3c07480a100e63eb480b928b20d63e7c0fe929301f240a4947819907ea40aa94ac31d02e54a3e07c9029022e01340b5831d22ba4684384806900760fd4812928f20554a4e7d69017009a0292945c82d0e1e02841618f45254e49c6380926da38e47b291ec16b00560934122828b0bc616343038ac4905b1c3c0508073105a486c0c5923ca48308b4126523d81d20cac3cc8f52905b20b43cc8fad03ee0894161906b1f5206547a992a70e02471c12d831d24b200640b9482d8f3220b27b9c0e9254e01a401d8f72905b3eb40fb82250586486c4168f53254e1c048e3825b063a48f27d6c0e905860aac7d6470f81420894040870f248249b476282ad01c641ca936c17524da03740718dd923e23b2c18c86f51d0d49b6112808124e249b46ec527182ea03ec8f89270a4db0ab483952418e1e05d492083cb1c454906387926b24364902935c0f524bf05d4834475588964672387c0a10e1e0374071925f1d8a37643aa8047234a49e23aac0e3044a0b0c3aa8ecb053a1d74906825b063a49e418c91b51d0d20b68358fa906323c62387c0a1044a0b0c039925f105a3b1471182ad053a1d74928920d0e1e096c18e926d24d6) (ReplayFast.packedGroup 6 0x1c40508ffb007e01cc175908105a207a419192af022a3ed41048ed7006a01a438087030e56471c8ff825b001a0ad404e81bd21fe027a15ac1cf23f64072104c2d106460ad408ac22124ca46b412d407180e60ddc05080731c7e00fc1048073014200fc7fd908100e2045481b914b008e09ec76b832301fa1c2c80e81cf0e323ed43028167159d045619182d10442096c3a991330e5e3ed407e8319022a3d82038c0a11dae00fc0398ffb21020c8c0f482d101fa0bd40389037008e1c2c80e81cf1f591c2e90c9201067a3d840e88ace80e30c8c168822104b61d4c899872f1f6a0c640388f60841338fc84080fd1ff6082415ad233206d0826021832305a2088412d875322661cbc7da83190e1e3d82050c03f00e6028438582091c5a3ac401a8dbb06b20b2c11280690e02471c907915d05420a741858353056a4ada716c209207a0b2c936420984120dec0f581df2059082610482cb0102016c1bd8e2d018604147758fc9006a00dc77a8e8707ea3bdc0cc92931df21c0422687ee9f930b2c7e44e2d85b60b2c7168701238e457418e8eeb03fa016c04087ef088e407c77dc02502e53bce117831a9dd70b2c93c84ad20b538b60348e2d007600d47758ef31df609f491a4ef387ca0fdc7798ef51d970e2c3ac4e2da4ca01a401a8eca84130dec16d808501ee0b2c02d80811c5a1c043f78447203e1c8482d905f2472082282fc0f723a5416e9578f9ea03f01840fe80da9c5b03dc716470b81421c2c039803f203e4004758803500d21c048e38dc2a07b1c0493292331fd9407e80080f7064645748d087091c5b01a401980a48e17028401f82cb0102016c0398e2d01ee0404082870b23d63b9c858803500d21c043f7844d216938b601f80a10596089480f8e2d05420d3c77380351f9138b61658e2ca03f00fc05091eb203e408491c91d31ed5407e165921b1ed600dc7e44e2da5861d72050c07306ee02826d5c64b0dcd228e194815a8ec30dec7f4475f8ce6397a302c05f04f6228c06d8adf060618dc30247338e4246fa392c01700e913262b5859284134b0478c42078c6a181208ac0450e1d028601f82cb044a01cc05090011c2e081c7f481e324263ac408a8f9504120c8c8de420983a63cc40228e2c822b081c7f482cb044a016c19682091e62045441f4209865a484c75882071fd2078c1048fed22960694806915d0ea644cc3a3878702c20834273834c84130b2c11282b12165081e165822524263ac41038f950336452c7f682b1203d081e1658225065a07b41038f31240209ec8ae8fed0e9e0ac48f7829c840f0b2c112810b02b6045639391a104b5028601f82cb044a020402d8073014240f43859063040e36ac7228e23069e1ccc3b087250542045415a82090ebe47bc8e78713106e13240df420785960f14103911d2085081e16583c5044a47cc929905b20be065c8a58207202d418e04682cb044a073c8d88e23204201141a782a10eba47643978f9f23ca065c0a3503d8596089484390631c8a0d3c8f9903d0541418e16583c520e6410c13d80472432418a338c2dd0ce20c0a839c2cb044a0d3c39982a102121d749069073246e0c748ae5087811a0b2c11281d120f6391495e8179869e0a840bc875ea0f747ac7b58045034241ac8a38fbea0e74aa48ae5063a0d63efa82fc2071e89416e1038f9ea07b1d7c6f881798f3a05e2815c2250596407e14e875d241a370e191915c8e1b018494f40a1814200fa385c1e903be4082050c2cb044a02847738361869e07a419183608143484c3b68e44807f01cc7fa803f1c6a0284769870d203e406c0ef8dc3006a1c2a80fc07306f61c326e1c1cf06f6406a386c03f1c6a028476980df20b63fd483182cd069e1c347dd8dc320353ffe06c848c9f770df4039470d81423fd47698073039e0df480d4179a3960c748da92a8814301cc01f8e351fea05e480d870d1f7600e40504fbb83be1c2a386c0f7039a474c7ad431f869e07a40dd417980e648cc0bc9032840f0b341a78dc2832b0dec831403f9fea416c0ca901b24263b4c039831f01c2073c0ef803f056202743868747040d3d963298ee18ae2181a6e1c1df24e51d5607e91c8832b01cc1bd8194870318dc06d431fa23a40ca129c0fd20d1065682d8ff500e6418c1a792131da60654819827b008e486419e92a916c1065611191f324850286919903280e701cc0508fff063e05d40ca8e43031e06040c5901f1f76370c7b2419582ea065406e8253203e06248e88f6484a703740ba8252832b05d483d921f1dc2065480f818902fe3d949458fba832b417c165819502ea4a5a18fc0a11ffe41ec82f8073063e390c8358fbb06f2407c0ef8381095a3b821c0c0e70eaa0e0484f475581ce077c0fe807f0596016c91c90a31eca48a408b91a1252a457221cc11702e50e0616592b91f9102f60fe806101790c7e050831f203e417c83d8fff00e641ac7dd838101ba03840778ee1213e010c8e48197033e3d948508043063240f438290a5014e10e41f690988703417c7ff906b1f76407c0ef807f05961d540cb8f65021a07348158ee1078a40f48398195070141ce0cf90a1018e03fc84f83e707b6426495a909c8703065c7b2819f21420894165807504fe42948ce838107c24272815c1fd00be0894165808501e640ac84e919d07030894165805b2146)))) (q (q (ReplayFast.packedGroup 6 0x13cc4eb520b8dfe12c2759c1d3039a3aca901c08b010a1102900cff5095d47ee31a867ca3e71b1441491eb8fe6202c34485829df7032477d51e59e56074c75551df839a073c7404ec783a23b1a8ebd1af02b52e1e5cd83a3170d4746341868f09ad1d4630882950ea108de11a82370d45473604082c3245146fe2288387079a4a1c20451bd88aa0e1c1e651a7821e42ba8d2c08308a61fba8d1c2d103e21c528bcc1f701b5452e16b9104908b211441351478ac6161a87fc427084a3a0a868c667219f1bf441741839d16060c73950c1a456147a85fc10301ea3a227aec2c505923d720ddc1e7021e06ea85ac7ed107942ce04482e101b542c6085810f1ce942be02c91d6a14b015401850a38d7a1a8a850c2c304460aac14e509f803601d284ec65f05e5426616c82750605422e3ee884f0fb6201431085f10d061b72844c50b0d99421e0ff8550a103125c26e84b0a0f7125c26e86e109621f144254151823207120a5c1510032052a839c6210dbd41c639b87e8a0d71a742c95069893a12fa831c2e32209416e34c86ca878316043fa8802876f0edc00e83c0a09f208c37e866ca0870e341dc503d8a62154281bc49d098136ee3068dbaa0671f0c3f985810d1e12ba7f6c60b1fd940b624e84c4a05712741d784c4a0530bf433c502785fa0dfa812d0fb05790e3e34e85950b2601541c783b8a043120c80ec2fd0cfd406e3ff8762a02f104c294500d875e1662800c4830abd3fee2588ff58f9220f27f6c6210be93f562b586009f93104c2914fbf8f8614dc7ddc7e90a9d3ed62b780309f5b1cfc0ec4fa9893245e43ec4f9588ea18542174f6b8ade15b40184f61893a148a7adc1fb0389190e32180da9ea704f40ec4f45873a10ea77cc1fb00e53bde40288229deb04940e24eeb8f161cd2773c2e122093b4e2b585949d8b20dc184878b06a9391691686c49c5b0c241aa4e23810601f47114dbb810602046dd4e2388ea10ba6ddc5630bed1d8624c85208eb70b84911472f80b61eb43d491a10e2a1cae00482548e33020c22a87ee8e1f00641224367869e0d9a385c41d08420e34222470380b2134c423913502c516ce2b88600814f010c05345ad823e48da256c1f9023e07121e2c5710ca50e5e13e9256868b0c940ad42b581fa012415a42538b220eea104c11902f307cc0e24073838a071c093852280e30aac1119202807f01cc01f807102f238fc1be818f2039065618180d9091d05e60ba80fd06fa40740c491d11ec1037e03f805b05a207a48d14071807e05d4039807102f2065407380df04123fa4256818123d63e7c945902084130824758921b03163cc2104c253243647ac387419582f2037401f81750412065470b8fe901c241a47584195841205e4038803f02ea01cc0ca8345078a388a1a2c17901ba00fc0ba91d0832b05d41cb914b01ba05d48e480430e3206540708344841308242d686f51c2d16b62d68209807e05d403982091c2e3cc48a58702841301c401f807306f60b2c0ba820922961c2a2d6c07100e60dec37a820882f300fc0bc8fbb0b5a063c7f445ad9f7605e401f85ad007e01c40bc8fbb031e47ac81045798af24ac22d6c18f251d15362d685b30d4512b60c5818f1e89094e1bd82cb0eb6062c7b5417980e200fc0ba817904a6385c7118397078b08240bf928b1c0d0e5e71181891be1094e03980fd00e200fc0ba91d104a63fa40c48f3084a705d48a580fd0596497c8d88195078a3d4c0c49016832b3a1c0c48ec482f301c41658225007e01cc0ca817904a6385c1bd820884a7094c798817b031a3e548068557224d06560398071059608940ca81798dea05e470b4209859612b20bcc37b02f239120cac07300e2089402d803f04120e5c70b8e6306f607ac22681951c890e5e039803f02ea452c1cb87031e610e5e039803f00e2094e0ba914b06f60b2c385420982ea397c7c1914b0632413a038c03f00e238d47dd818f203506861cb83950d4501c6039803f02ea03f48e88070832b0204166834f242101c601f8f5b00e2062480d407180e600fc0ba914b20663d6c7fa822300e23b4c8f9819480e305d4129403f80e200fc0d08e3f01ce037c80e8fd51dad068601f80711f764074070854c807f01c403981a101ce00fc1be8fe8807f01c40d080df01ce02c401f807304123b143ad870f86f63b9a104c07101ba474c03881a1007e01cc10482db010a03ac0738225015a02c406e805b06f63d14814810d006e498c0fe8839204e47b43a786f307064094027907086c30e441dc420980e20684073803f044a02c47dd836120410686038803f00e6082470b81a12002484c75880e10ec1068638792131d6203847f481a122963fb4158902a8e1f3cc488e870386323fb2104c07306ee08221a2c319202d0ad61408074841301c401f834504121c0c3954209841200fc112807101620ad402580dd0e0641ac3878fbe8e0708940588360868b082401f8071016204ac83d84ac841300fc1128071016201cc10483450eb63dac88e87028e573b9c07090208e333d140708e868e171d6c7b587038632410a1a2ce45068a37c2104c703044a0d841044703895a421c909876d1dcd12b611282b586c23912104cf6b039a4082050c6410dcd01c6050807300e208247fd82b51dae0dec80e81df0959181624c851c856b03dc7d480a48413) (ReplayFast.packedGroup 6 0x4bc009892b119e100c1e3892b1fc2286430b88cf061606dc7709287141d100e77d80cb0192022c0428089010e265404d8403052a283c79e89e5036e3a4c19285711d56182432283748807021404480871d5206dc1e3cf3d13c9023e009808f125604bc77d84031dc2283c50c89f7019a02fc248808908ee0f1a201c013011e04bc495881f08062402429c6b92309100e81484030c66283a201c40306160d6c79f481f8bb62402201c63b14410f1e18582951e7e0c947db408f903e023c0da812f1df60f1c92f8403116d0f1e04788b7103e023c0da812f1df60f1c201c087080626da1e3c1b51df602140148017027624544ce86c9078e261c04d83a107723a741948ed0903f022c0438527011e04bc77d885311ba207c4db488d810e0214963925506524a3c783481f836a1b2c0458087011200fc28d888d010a4b1c3648029002e24544de88b7138a026c2988fd1130e274c1de86e7103e10fa446c0c9017e005c0438509137a22dc441821d2392080c44683291fbd23764db8915036a02240438295116e06dc7f983291f2122ae307926a90ab11cc33248538d6626dc4de853113a520fe0428087087a262428d8dfb1f2e0fac7c9443d887a3a842128e9c887b109c2148fc6836b10f48b5408f8d6a023a04ccfc10652419204ac09513ae14dc4f440958a5a14f44fe408f819a032479e812f1df602fc0148017010e1b24365843d0132142489c91c9043a20fc4298159111a023c45f852d1175023e0f5808b010a01ec04481b7036a245c42a89d70a6a080c7cd8e951f3e3e741488293011e02541c391c0911b3e3c0c78dfa90a72224296888c907f021c187862525022222312c1591f46063c70640998d9210f479e812f1df6021c04c88b3134626842968403836e0c3e7cc83291fed026677d812f1e7a100c364843d0d96136c24b8625061e171c36a852d0a6e27a4373861f0132277c30b847724a5026640f808b010a00a400b86550bbe0ef421f8098903f033405f87138cde1242312c6b106163bec06580c9017e021404480870c4a1c4c1948ff720ba0c9414a82ad056241948ef9061206a0dd4103827d06051c4e24b86d5017e022c044808709b23e647dc87cf052a0ab4158881f23be3ef47d585610c1209f433846259d460ca476a443d8196009c2ee826c88070c2c043891b1152244c48b81b7093214b428f8f99064a48ac3ef43ff88ea1c8a187c30f078f033405f808b010a00a400b85d90baa12441de843c861f1b544c6898b0742480204cc0991322179446e4099819a02fc042807b0052005c0448087227212341dc83a108e240147e3908321723bb40f3810f00b20a4414983c70792026404991c08277022c04386990a5504be484812f128604ec49f925f126e24ec36a9211107a1f2426e8497096204f4455413b827622aa186d0b50aa104ee0db89431212484436a893b221644aa097c01312b23bec097813b03af141488f413b926e22ac0db8909017e009400b808702761acc365850b10de05248e481351bc60604783413b92ba06dc0428089010e24ec29e8ffd1d6e0a5404d894f253e24ca097c08b010e04ba009cefb0116021c953922d069222ac4a192cb002604be293893e802724dc90888530daa021403d8089010e06dc24c86d7106e1cfc3ea87ff0ec2147c186893301360ffc7548e9303b2075c149813b025e004c41f430d88a606dc9088853010a01ec04480871fc2255494f894f052a100c7548f912492023c04a81ef0d220c3c18685f30de6189438952cba4be24fc0db92110daa1b5c3bf808b01120c241a5924910de0a542838219129e06ac7e8812b129208f418d4ee181160224770529f811602247e880850052005c94f52c98c3e1bb2963ce9306523a9a962c69525871f2425752a98f921a52916d2a92459263630e898ca5534a9c36a92a90692484449b883724be1f5449f81b7225624ea95fc6970c0d4ac630f86dea5534a9c27992a90f924ac295ec2fd257318cc33c52b18116021c09e84b1092a12641a48529127d4abe30f83590dd14aa636a883d06924842953c34912114a7e1de8442923f022c04486190c1e247c7e88920a5331fdc3bd526fa4de07340e88e94a5273ce40e78e789f5b3eb436b528f83a63e3a945c23d11e54a1e14a92489fc3022c042848308813cf604580870a4d3af60448fe11d7a073c0e88f3c9d7b3f8404280891cfa073475e5279852a3ca28efd1df118949ce2e38594931b022c04486110c362632938c4990961497e045808724bd21f69388133027a21f2938c85d026e22ca937cf071ce6073c784526d892e138c25851658d620564271813509b24594258526b8ac60a5420085f6a4c71dfc3e5525f893a14a22cec59d0d45495604280871fbe3c9c0e98ea6a4a7208c37e8664a4931b5495b8354a48720143c848199032208a7f0c0850112021c7548fe103a63ca291ec9e906b624fa77bcef70be548e68fb86dea3cb022c044860b0c2a184c4c6c98f1fa226328efc1b713b9081e0458089040d3f8e7f18a0b0c2e24827f1c60b0c22248a79fc6d50ea127fe4ff86130c1a282a4ffc9ff0c16280275fcfe323be3cfc0e88ebe9fc747947f152358c2a20f2916c349115548ae3ca8352a43f4adc1a9521181160224308861b2422253a90dc49108814866298851ea4233f444a4520f9342)) (q (ReplayFast.packedGroup 6 0x1a8c1c892cb8aea00c287ac6a721ea1b72963ca7f06922b2a95fc385084a101288cc23122314ab6168832323a94a9e07d80788e67079c0be873307a14a7e0c780e700d14a3e2bb84110c014a1e566823d15b94a0602780a49e3b37d40c08f1ca4ff138c27484ef1a7d49be02491c89f2303f47c8526b803a44e292ac6190b01492624c84aea47b088477d522d90521f0c8a850b5a16a1552915c1e101da42ba89ad13507993ad60e981cd1d6948460f7920389a605728f6d1ed07d60fc486b51eda1720fdc85e51df807a07440a051bb819e007c0e251a78b26389634e84c49c43387c71283d31c41467e1e98e08a0c70f748315185803e00540a78507028d459619688329ee705f47b98068a21715a42c946ff8dfe1b1286ec0e9058a1fbc8578701000601a286ac3e307be0f9487150c5844a4672845c2cb23d9397e00783cc9bb7397c2148ddaa107420c1fa83f721b5420e86983f921ad41963d587a922661c54003815ca0c70f5c72550618ac618342c1505d8ad216527f3c5e70ad216622e1c2d124ed16fe2e186970b7d370601180151b813b0e82e8fe703a23b0a82ec1d3039a3aba82cc72102b5410e35386dca00b104c3004e0f83ce469a6f2c927047a280a6e7cdcf1bca37240e78de29b9f40146e781d11c1d40160e981cd1b993ff611e861b0b11055e0ab89409ff30c642c24fbd8d661b227dccfbd1f6537b60328ded07be0fac7b84ded80ca017c6f783d31bd93ece030805f1f7123de8b58ff911ee3eca7fcc5dd11d523de2ee85d911ed055e23b895082ab055c0aa91c09cdf019402f8e6f21ba0fdc72c4e6f87be0f747374ff780ca018402f8e5903023f3247bc47711ed3fce032806100be39ac70684cf1cb10f162e083c50b853ece7d9911e9f733c247dc81891f8305fc6f04fb980c23c2402f8dfd9bfa05ec6f24f09831e062c0c08f0882c7096c8d981629f673ecc0ba80611f7a3ee40c0818f1f453ef606780c104393ee6030805f1c1a05fc7134fb786ea0dfa7d9d16b1f66177442f4fb3a2d6034c060806500be008c00a85090bb2124473390d50baa0ef41ec90c49f3f019403180611f9a0ca48364f9da2e614ee29d884e91631adc3644859916221627cdc8d7068e217a7ccc06500c63e5e2b485c08e27034c06087129f27018c030836d06793e4614080789f1f006c1364f0d8bfa17fc2dd4efb858a467276ac18125593b460cf816c9d6f0884755c2d304a93a8e02480769d4315c43044e9d85ca49fa74ac38d08313a4e0f191ba999704340e881bc963b1aec3744a138a3607024e2c1e7021e058a4c7c05903de48a24c5c39b0d45261e1da80510b3124ee10d893a8ea311942fc839b08351a1e35486a50dd61b9c1ac8645199635b435486870d021d44612498383660fec2934967904620142f849618f261f7428f495d900a1f6a385c70b088125563ff8774928706cc1a9493b890a157249bc3fb0be124ce4998a31026e2c72499c133027a2a5a42cc859027a21e2458c133026e22c2498c06102da009406d491394a6026c513490d90521fcc2c049098c76237635c86e6916f186445b48d3874a23162b1858091871aec1b686ea916f0e8c2e68580916712742ab8525041240da457c1f7216522a6305853111521a3c34285f1233e1b72454c5310c16422c187488d8d4e1b1243bc61309e2172c1d2903289571a3c255858690d315ac7e890630c0120fe2098442903f1ef43fc48118b2a164c02a90428c4b187404d83c790461eec21943c18c2618842b183c10be10c3e298851c836b47d440841598a0e40da09dc04f0155023e28486ca807f1b3c3688983040e25ca009c013007e25f41a48930807f004c0da803f011e04ec36485dd11b504ee4988efb01960324359813b12ce0dd404a83250131023e88f8013011e259a097c7cd09b1023e009803f12da24c477d80c9017e005c047925f0a1225ac439821d239214b4312408f802622bc49881b5121a3bec012801712c2053c0428089011e04f47868e731e1e0c8c1568f1306f63c42047c085010e49bc446403f92623bec0458025002e021c4578967223e14142858961029221cc24b813502b245947838f190a36149c4b540139df604bc0478013007e245488f88a90116009400b80870a0a142c0a4891310d2125c09a815922ca3c1c78c851b0a4e245a01fc1b51df6032c0648089007e22dc18788c5052a207c36586b306ea234c1ad83c6903f02fc012801701121414285814910ba47240ac8f0f031637fa187c8b7017e022c0148025002e02247e8893711861b2c282850b1166052442e91c9077a05641d28f150316380a01fc1b51df6032c0648087103e14640db803f0d961acc49b8375061e20fc14a89c50a7a284a41fc089010e3fcc1918ff8807f021c04292c70136009400b80890a0a142c0a4888d0aae0c3c01f9203131e261c43b829502b23e4201fc0bf002e472404580290112021c2f48fd1253e00fc1de898710ee056441f481f91ba207c14a8909126e1b2c282929f126524de0458089257d24ce77d8085004a005c28581491e7a26dc4d089891112026c09a81591ce5242604580870a4e277246ecf3d06b248f435986ea903f06d41858efb0196032404483510f1e1f141e383750d663cf436589b70a0a142c4d08889080704d493643c7a0b20ca47d94013811e) (q (ReplayFast.packedGroup 6 0xbac1bf543d8a0613ac551543b88e60f1aa1cc2d102294d469a88442a86f0d244ad543592ae0d1c44c543386924882a18c3af285f0e3420d540986925022454c401115150b628486cca8035004308860b189550ae1a58a68a85314b47dd90eaa84f0d2c9634c07980e183c308860b1811500ea0186110c163122a12d4250c1e18446055425988a187468d54238c22182c5f354218a6e139c29d9042a83f1af413285690bae16f2a0ec3491929489635e9224a5c714f4971541b88c21242a0cc5c10b7a505e2339138a82b0d2463a541386923262a08c34b14e5503e29b84e721e950361a48ca2a81708b41225409869629d29a9c49b26a5501e27e85cf26154f0e36993c2a80b11d404d842ea807368c30b8c44a803369430b8c469a3308f48974c438a6e4602603cc071a32187462153ff84060c329fec38d083d301e30a8617180d4fe62e785cd1b3130ee9fc86170c2630ea9fdc6a70d5632c29fccd990c36310a9fbc20303a94fd6346831aa7e7126c28e4d578a62355a896d12d11894fc611e8b54a7df4584348831aa7db1af42ba86a2a7d714f42988d60a7c31a7434c93e0a7d30d2c53b53e786922db29f2c4710a9d440688086c4a7c708f45a953e184d217129efc3f307da0f8485c53dd89d635729edc56f048216529ecc5690ba6164a9ebc25f0aea08e2966c6bd25994f5624e805500a213128a9d15311194f4e30d880aa7a32314961d2c30ff14f3e24c93cd892e356a9add35b0d894f2e1a48caaa79315842c953998dba4e642a753c789e20e9425753c582560c6a9e1c49924014f061a48be0a77f0d245ef53bd874e40ca749c0ef1d254eee11e9362a773134c74653b7a47a39ea9dac13d270242629bdd37b0ff14ece29b86dc9f6b166c2ca83b31f694ec62f0867e90831fb43e987c90d5a125c29b8840a75f1af41a152e7a5ce20f29d6c6cf0dad4eae8b087c526674ccc18d52e78f924b9a9d4c2fd0cf94e9e241855ca71f1adc9c753a589ee173498553a3890615629d0c4830ced0bfe17f82f701b5234e2e688d2a73f1acc373539d8bca3ef2218c431103e161a9cdc23d17b94e6623493978c3e19da9cac34919014e4e02680aaa72308642ad498b892e12c21ccc39913154e3e2f286c8a71318349c4538d813610c29c5c4690cfd3446688861b0c32301a688cc3b0c3a34429c4c6110c1e30129c3c09b107a1ef42185385877216629c1d29906354e063fc87fb0efe1f249bfc31b0d2612ca9bec60f0c1a34529bdc7c909694de62348558a6ef15a42e98594a637117498d537588ba106a9b9c23b225d1df63be877f0f921b5c34584b2a6e33fd425a536f827a3fea9b6cd8d09ba35a29b5c3a7229d4da629b830ca6cf0e4c231841aa6cb14c418653638da2158c3069361a25a160a4b3c6d10ac618344b34eeb9dd64bba9afc43508ba12fc24f849d08414d7627586c4a6b720a43eb90eaa6b3031c210535786922dc29aac34916dd4d4e29e851ca6a3108422e8444a69f080c85a52f3811600c40a392f28927154424986c49aaf14dc6ab534d8692329a8b4d16906a93eee3eb8fbaa69700b400e814ca69300741255347896a12bc18c84aa87370e6c210534589664d0e3e487f8a6831aec19f533f8d72171299ec39b071a164a3bcc7790dbd4cee2e786c4a6730e742c953378ad2175c2dd533584761662999c69309614cc60818490a65f1194329532d8baa15a4991532b88ee42d2994c8170cc94c9e2ea916aa64b136c8be53238d6a16ea51bc13d026e28da990c499061d210625784d707a6153a409c8411025459e24c876122ce12ba98fc3a5206620a298ec47f2637119433e4439887206ba98cc4eb10414c5e1d29150a62b1f24418888ca62718844105311968604f46a7530f8ab2157410c8512a61b0d2464d530b8d9e202c414888ca613184c36b53078d02202a982c60b1b394c0e41486c4a6030d2497fc34b14754bf60ff837ea5f711dc33652f9a47e1b7a762c6d51d893eb609e8faca5ef368c3098d9a9ee7039c7b9425380aa094a399c0e70e654b46078909ca347016c8d1470383de1c0a1b3c2cd06cd499e1629266a31b03a48c6508388d2420a8efc10d23bd418e1f29062915318844544a1383d6284a469c60d11a50e5e0828396868b07b41a24e238c2a388a14dc2cd053545160769144a277114489d454583e21512423c05d108d49161389244a57f015496852a788924afa8a3c1a7254d426630691469d3b07f474e491f81fa426241dc0fd107514be30e891e807f1b5401f4043808614ba398c2df0e614bd620e841b093a4bce1c684c4a5e3067489e52ef80fe020471652ed8d9e208a975c6d510454ba611e82bca5cf04dc93652e58a0a1b2a971c6ad0db94b862ee916a963b0db458e52df8c261602190c33d12ad00de1948181021600dc190815b016e02bc8d6c259235a01a2190c0370e4e44cc8d0870704b202c419052dd8d420d0a922c0472489463e137918e887305c421c81b0a5b703e4054519b8556466a96cc22104b53fae028814e9d8f305430b8d4a9d6b3ad47638fea831b06346f0510f8b964b5286ac53d221d420e1ef91ec9083420c4204813a10639a44098e6ca107435484152d7827a41ea96ac5cf17914b4e44e8821113103ce11082d104b5029e07980a6a5a309f42c8822b04914b3e24e8524a59b) (ReplayFast.packedGroup 6 0xd9a933c32924cd52b630694aca9031834a4048c58c1a231266ac6cf19a933a63678ce8aa731adc878415580b2055292ec2d524b91dce02c8772a0cb01648325531864603caa97d10529e609341718fd4aa4b1d4c38380691c1f001412a494f80fe383a4a5c4830c66106a21cc43925c22dba0a4d09b029110e6657834b0871190e35c86510dd1147e24d81b70a3d10e653c9531195e54bc64484390a0e31ec27586a9129e252ca9c953b195a0dc41b7933b294a20a463587c328cd10e653c86432a5e253c4a586b92a76549421c553b8d721baa21cc3712a5203fc21c553989021224a948852aa6f457c33e5535825606a2a99c053077154c635990f0aa5f190c2ae552d8206485a321c64306f21baaa95c5e10b29488628384c08c871acc6578219244119063208642aa530dc41b780daaa4f141c9c8552588c21b9a9e4c2f506fd0c5e40e87c50962480418b839d27924422a91c4f709fa34ea422c8451119206e298881aaa4303140638652aa3f180c39885c4aa3b5404181551b810a022c2215519810e022c2945517a3920a32a8ad0e521b20f94735545b82ca0d0a82bc6990d3604a282ac3af0b2541161d9945aa0731af413294189fdf15b41d68592821b3fbc7ab904520ae40e482a81eb0219544e1da945aaa231a7c34b8340aa1f16d4351550d893212caa85c1a5051540fe2b58811207d4aae2f093770ad20994a8482432555542635e85c0955b01bc145431f863e2ab282bd0452a12415aa77c49d0942072aa69d3eb29a635e2a36c5370e454c86a369320a89b0a5476249558c72540433e45f392aa17ca8d5d1ab02814e161d7844499d31b543688ce899ab1b4c36a8cd4a19b0eb424f84c4a15b18cc301507d8e62541281fd4ef27093b8e86690ac9db7022ca264ecd9d9a41f477182b1207d3b3676682ab056e3b6a766cecd055a40e2a84c6db20a9433686486db2199541e34c9418aa0b1c442df550385ae0a9aa80c2d705ba180aa7fc56b26ee18cc8a58602a9fb0b5c15154fb852a0d42a3ac0c328e953e60fc816ca9b715ac2ca94db29ef01542c954f58ba64ae2a79c22b05513c7678e818b02f6382a87ec29521f91c3e015870ea89b0e3401853859faa15aca6e801b005e4e123d0c7a30f41493e1a58a508e3b0d0c38e833e863f13f4a26410d821a0c7c9278366a9e3134c70754ef8ad63f54303822b29b953b620b8fd4a79b529c9e68d36a9d74c6c20e54d78cfe535c33c54e9978211c45c854e78d7a535435154e5855253747ea54e386123cfaa1ec4fd287953861a194df82461a8aa6ec6070c720a8aa6dc56b0c0e492c2ca54d58622535283ac04f20e9536661b84f11831535e230848ca9ab0c4c01850dd80b64372a69c5371ab553463708d5aa90727e44f3852d13a1514e350833e955b514c63f4aa3a9062ab429e8aa2956f2adc2968aaaa99f0c5435154cd8a3646faa65c6b72991046e08d811d0d4552a635394a8a9930c4c19f54c786120c1c62b54c388e2530aa62c4a50a49530e1d094c189e2430aa5fc4a3083520563108814a96f0d648394a9b89de2a6a7e3d4b709f23f1aa5ec4f70a06296254cc4f70a062a62549c4f70a062a4aa5dc4eb0a06296a607c4f709d6303aa5cc4f709d6349aa5bcd2b09da2a727e3c4df15513f0e7e38e0307be3f0aa5ac347149d52ce35386a91ae552c635386ab1969416e82d84c0a95f08f45ae54ad8ac617c2a55c28b23e20a12868c62121a22232824c23d18913bbe7779048a2a3454441b54a98d5a1abc6454bb5a5c22ed2860c6ad0a7a126c86086dca94f126424d8d2aa94b121423e80da92bb257487b53e986924fa2648c3491921528e3548d6aa70708f49c19098a943172c6c952cb8ae64b2aa4fc57504be1702a4ec3a90989489e91384d8a9371a4c28f549582565252a4cc153067904be0978826a92f136ca4ac39d098d524e1a48b74a923187c2df548f8c361834622548d8692322260ac61b0c1a30529e8c23d16bd4a6694c9098a5534aa42594c838c1a172c1d284f927a12a8664183471541522e2e3916aa9131a1428f548788ea42d261dcc3b0c1618443068c3c9ab314c429b8d58a90b361c8958d72a54b14c495254838a6214dc55054818ac617ca896c6d122594ca636986d11af921de43b9328a8ff00bc253547d89664d0c4625389880210b2688d3891a2151ee9a18588a8f311cc21654778b260154122547581ae1232a39c2e30dd951c635c86e8a30f0fec8c353998fd221249cc4f4587f63d128a8c7d50a3d3efe2788fbf22a151be28786cca8db1f643e29248a7331ab429b9398a8d71b3c3688da6a8d30d2463946ff8d521bfc8a8546787424542a32c61f0dcd165e2b48596a8c710b4a30c7bb0f8d33de67b861d0c1e305267bccf70c222ff2a2fc6210cc9517600d802f077148663429200a14715a48514d0b89324862619cc330c1e18446014c339a161874619545b8bc2090c2cd4ec79d8e182c3088c16a8b3185c72254578ade09042cc54558d5e1b7aa29c4f1194151461a48b64a89f0d245b5544d89ee31da90dc085011602fc066921aa8935124a23c4f109fa511a93fd44909e213f454e927f1a555126a2684f72891513669184eb1a7d512e89c85bea893137c6b0544789ca34aaa22c16d0679510e02f806305153eee895852d1f7551061ac837ea87f))))) (q (q (q (ReplayFast.packedGroup 6 0x130c2758af124262c6c1d28eee936b1a7c5928697067e0d642e48571166613ac98949ad95b64b844bfcb3706920994580497996622cdc45f88eb073a25e459a89638bb6258a4bcc6970d3e158435386130b9216043f890f30ae2099459994b7067d258e17e867f0cf20a14146846105ce03fc06d895b8422255e1b5837e92a341742eb8ada928313ac592493d86922c0249cc2fd0bc219e2493c5d70b29240e2e688f7a5c22cda478c33d06fe449c14548e580aa3b6a46fc7e91092153c32d86dc91a31b549a748cb8c32346a45ac1f3010e040c8ed489d81120b7c06d471383de429a104c56b0c05026631a8678806f1c4c01b88fd04121c4c01b88fd00c6017c00a802101320a0c14584d18bae093204cc713006e285404c88fd09a2175c7cc44d18e2600dc47e89270c2e005417588eb00c6017c0108a031bca093414485c723d6205c97d420980c6017c00a8021116900de01b87130412134447583490d52018c02f801500423e4c46b889d2306254445ac2fd05060a2c2f0824c913b033c00f852d127a22160e292ce8413272c1a4820889a31c4c143806100be007c00a84d08e270a1c01b88eb1f7a44842e38509273e187c442871311ca178c2f288b48e27026401b8287224214247de939f110a1bac47b88eb0e2617540118015077a22741d285dd11e1227629c806500c6018402f8fc3113a134c2a590671c8e408c933837b212d22d64e389bf10ef11dc3098876913b0194030805f1f86134c85c48859f7a177446f47eb8a124482268c50d12810a1e01b828711d63e4c43587eb068e226447b91210a5a134444247eb91d6255c47b91210a5a24f4268cfaf0a1d0a1e43f834704133e4c49c40d3849a0a1a01bc20901a600dc268834b0d5223ac26d806300c2017c3f5833d116a22741bc81a8916b0d6447586bf09b614dc370884f0fda1454030805f210e06a23f5c34900ca018c030805f13f221ac4ad81a903fe15443f587e7105643cc36286dd0b8e5242268c20901a600dc04c834911d6136c032806300c2017c268895b068625fc35091bb11a2149498c89e7036e402470c83df1f7513461a486a90a6e134443588d7034622d48c18950916b034406782fd1f6d134629b84db00ca018c030833d2a860d6442285c70b81082606980370132018c030834912720cf41a191bb06b21a844e886a711d6136c29293191cdd034e10489cb01a600dc00f8015028e007c00a84d081a708244e580370132240c43f850913321b2445a813d11ca266447580d30182008c00a85e50bc6271c24883bd137e11dc1d28f748413232c104890382ea3ee2465c20902ea50da190c34712ad082601b809911d6018c0308321041223dc50e890312ae0cf41a183590d421b844bc884923761e34292954f119606dc4f04903943a1ab409584db00be3e7c48189ad097a27cc7ce83df07a6393a481ca1d13e641ea104c209006e0c84475801f002a3fdc268c509029d0c86104803709b623ac031806100be06a40ff84d1143a3fdc2a887e721e61b841ac89f30641134647588f70a6e4b844814209936a23aa01bc09911d6018402f8209035a00dc2688963136b226483688f692c713a478e44d18d96272a01bc06100be06b401b887f0a023c7201bc06100be06b4032806309ce3c748368ff320f23f6c01b9128836b18540da4209aa7e13444e8809911d6082427384e9143a023c44e4209aa7e13444e8809911d6018c03089631fe641e47ed9091065222744ad834323762344350820912fe40540db89e692c73ebc98c44d1803e00540a78faf263223dc26889cb136a04ac031806100be0d241a5893910fe0cf40d7835912c622d40ff917522fe1cdc42444d19f5e4c6447b80cf11d6007c26889e11196072c7e69545099e40540db8978aa8b01842728fdaa12313a40c08fda89a31ab447584e700c641e40308fdb00ca4364268954701a2033c00f80150042051c0e58175202a456c39391a122ba0a8c8485437803e00540a34faf893a3eba4a1c30b12852516301828f1c59055e1fd86008133251435c9545013250dc1a48156a86f1af4a1b415791d61a9435e88d702ae39be4228f9d0b8e39ba4a2c8eb09fa02620abc06500c6017c0ab85bf0516187c17e90f50b9e25420abc0d30182018c030805f0b8e175c2ed86c5128a25442488157105e184c7ec90771cce1bf40f692670cd9553603180610679552e0db912aaa8b23ac04c954d0d76552c29683492a8a24f2aa5c6bb2a9521ae1a4834b10d5553e18483528413018402f8208aa9b551498c4209835a06bc1048524aa970d2449c5549892e135aaa3c9f322ea0ca491355458d323ebaa41c3d9218d4c6647594830a6e14c44da506d913a14dc43f4ff7943a14dc4e540998d7223ac35a8a1d139614dc35e80989f9b14dc7fb8fcc81330344067806300c2255c4f9837501313f3629b806500c601847cf8fcd20da255c19e834d06b21e0437089790e42471c424915b22ba1e347164fafa37614924fcc9390a6e256a4f9c06300c20c941918fae937304f425a48eb91d626e24a0c14f035923ae47589f300ca018c030954512821af419e954306b254242e28f930b8e187c98c89f8aa8b23ac1a489f2aa87018c03095418d3e1a5c1a1553f803e00540a748eba5c223aa905d20b0d8954f63e1914ea5a30b24968436783d2) (ReplayFast.packedGroup 6 0x3b2c0ff8b0d2012094c2a0809d1bde4b3c7c091130b163dea04ec0e104a6151c58681ff201215040ef820b0e8647fc3d891c302de0d640dd92cf1bee444c22b8df1070e146c20481bd037e000c0898f3f013906ee0b780e104a6151c58681ff201215040ef820b0e8647fc8e1874523b200d404f809d0ab64b3c282911303760f2419881fd1bd205b408481bc87933c7c2c58f18837718741f283e30376043c399817d0daa20d43588e45146905be07082530a8e2c340ff90090a82077c1058743238605bc6f183c9021e06f428c91131bd10f266f083e51e4105be02e80e104a6151c58681ff201215040ef820b0e86470c3a08ecb00fa4b3c6f191131ed237a459181bd037e0f2408487ef02de0d744618b2e9bd337a41f28df70a3637c26f4cf8d0a363e126f1c0e104a6151c0ef820b0e8a48245868de31eda37da6f1c05d01c2077c105874100fa115c3f78de31bd60b4416a8de90b4e37e26f1c0e103be082c3a292091ed9162e28d818f1459150676580e100fa151c6f18f2f00ae0f9479b8f3503ca115c10587410fde15041988f2b05a20b3479387311e5115067d78f0709a628aa129c1ff0ab615047dc91271d9607fc58690091e26073c0e98547096e094c7978f3507ca079479b833122523c1a198c06103fa26fc0b6833506620ce41b48025003200b4a7094a50b160eea129c1d313f2094c785c1e503c23c7a129c9f91d96074c12991291e3e115c78b425393f200d476580e120f207ec02b8f1707ca3c840e38523086a0e347fb837704a63c4478591e7162a0b2478785fd1e4544a601a80e120f305f483c45419f72449c76581ff01c22c348048f13039e074c2a38def1bc627e40fd8de103c237dc22b84d31f3e08343a2874123b21f840ae8541021214640e5512783fe419a853c5911369425e11b9110a12349841764f1383fe419c78950878e8a482494f507ba3b20d12789c1ff03a6073c0708b0d011a151c8048f9f1e26378c75f803503c641e61068f6f8e8a48240344f1383fe156c0ff8b0d201227e47dc8ecb039e074c7cf837f096e3dbc83c8f13038a072429184351fee408c3398fd38ae2180a789c0e100fa151c00c802d02120eec21a807303ba08343a28741241247647898def1edb00d494f4f1380ba3c4c7b687ef059a0d147874f6d8792114422b815d1fa53c4e7b692111e2541e67dc81ff06fe12dc7b783af20f2148c03981c920460bf43879376a0f3041422e8ff7091e15ac33986029edf041416b914b2a060a8c00d802b005e07140e480d70a46104c24783bb0cea3b4a7b4cdeb1ed20f947b7506d8e8e0832833c4bd0ab540fe1ac92fca047030c06b848ea013141c0d84ff788ba50ba7f9c09b14cd3f6e1ef8f169f9b071459ac01916693f0618583529f7307fc2ae4f9f831e3e7c4fc8de29f6f06247cf4faf9e0e05f46f14f9f83fe3c247e04f9980aa00c41d689b49ddf0cd41bf4b0d83fe2c34737c0ff0ab93866164919725a1379673f8e79065639f20bbc10b02ed2cd601683ba966700bc0168b3282ef07840bb81d3007a46ac1064b33862a0e42594c31127d92c960f0928d02b52c5604082c305564662586c1ff24de28be283855a943b0b0c1794a1581fe01e2501c23105be09b24fcc11f29f127ce0b8816f018611aa4f3c10504ea01d24f0c00b13a300448ce49cb88b6113c2a749278ad2249a4e3c45b0c6126fe0fe81709207522c6058903169a522c60585c70b9a30149ec856906922f6481c8fef255526d602a824c935b09a412249798c7a16f2481c5cf181123de24b84e1262a12c2478c5c90c26212e8f986830d024d82415c2650679130e2618adb161a20ac59a884b11ed23ae2c994dd086a40fa425c2fd047622fc475834906962c04517895b11e2176c33f884b0cf123c647588bf06121a9c4788b3105fa256c1ac83690bb60bf445f88eb0cfe19e4230861f01b61b7c2438af110922c5430d87f3120625461d1858891e30bf44ad85e1127219fc30f846110960d641b486df2a5a036c42480ff0eee0a2c18d83352a69212e1bf952d04c223c2415cadb0d9e254459b86a706922c04425897910562cc4120824315e2185c4d6835904ca2cdc1a58a2f06922c0445f88eb067a059459280311fde2c6ca248317892e0c5a4d6c6a712ff1b3c91c482b909625e4353823b0b9225fc1ac882b0dbd25fe11d8265109625e42e486a710561b7419e84ad164a14f459486bd067e1a8429249798c3e188459982650d7a258e2b885bc909708ec2e382730bae1af4598884b0c3e1884599884d8ae216cc38885c490971a9c41586df0dba0d6419e833f095a2c94350853d0a4a2ca2415c6131092212c42687f310561bf42c486c507ce19924a8d2e115b524f63fb92ea89872b6c9708b3712a22cc42618963166a172449e82eb135a2c0459a86130d9e25e440b86670c3e188459986bd0b661c44a8f4979a4d22cd24a0c44509221034221493d92a22b6c9708b37098625fc49e828312c64b844bc8359161a2cc459b8b350b921a9c4a086c5262620844148b330c3e1e34301828f257525fe4bf8ada935b4b841a48b3692c74b8459b88bf11d60d241a58b0112c628ba4bcc33d224e0dfa31bd31b0c6e1802261c95116622b6c9708b370d3a1a7c34b834906962c045178979135a0d0c59289b5166a0bf4141819f032e)) (q (ReplayFast.packedGroup 6 0x171c4ca85cd11e5265605f80172a2d256603382fd0696218a429c5c7002600a400b80270ad24ddc81c82448f67263429789028f4f214c31d83770cf11d7e15882ad1e99019e03383c5819a00a489c40d381160224750407b8d361a7c2dd4067878a01ec03380cd0196171c00986bd04ca034c71d85bf05fa0db4129472584ca0a2a069c017004e1af41328f9701a515fe309860b140e3dcc507452b813610ca26ac5c707ca47b21e2c3c51201133e9498f24880b3ae47ee81d11e710f162e388b100250efe4b5829513b90a660e88eba80f7004c03d85c70ad2542413288b112010a5e9bb8017004e09120ddcec3037505566e980e581ca37441558dd481cb0ab41588e2a80f701ec00940e39cf215fc741407b80f6038c2e3809701ca1af4132829881cb01ec04b8017004e171c17e824d0e3d038e2e38fbd140e025c1328e590b7d025e05f872480f7032c064895902aa01ec35e837480f7038c0aa8959077e032c064808b0b8e0a5c14c80e50b7615c41ba831d04ca23d403d8e6309a6239a03dc08500f6021c1e285ef1bbe39c404b8e1a878b02240438e291c2503964ac829701c90a6606680cb07890a5e14c80e302aa0d644ac83bf0b8e0a5c3648571011628844f28a0f139e133c26a84d31cc610044ca8fe113ee0f747ce42978b8e17040aa89590196032414b429992b2055406580c90116021c2e385290d321a742e0829786ea0994364890081cb0334065808b01123d92071c15512b2022c04480870b8e038c7098e3f1bfe390428d840481c705544ac808b010a021c2e38297080a038c6ec8dcd0a363772071c95902aa0efc06580c90116021c14c8e171cc6115c0f58375019a032c045807b0b8e0c7435e83350b7e094c71a82cb23aa038c072875f1c850a662e3895902aa10140648025053210040b986bd066a54242b886c9141d101606580c906ea022c04386bd066a542434e852b0d92279214cc3bf070e11440aa80c9004a0a643d384050f6648341eb8173063a0cd48ae8e328f4f021c1eb8e150a36393a14cc3bf02aa0a6428c815512b20efc06580c90052005c04383bb077a332c3d691a10f4e0dd2665c38708a2033406580c90116021401285c7079a0f840b9816d0d7a0cd42df82531fc2025422095150ce6142414589008f4f0c7419a915d1c22146c71c4299870e11440648029004a005c20287b3241a0f840b9816d077a0c7419a925f22ba38dc28489e4852f0efc04580850052005c0438dfb1b963834703851b08ae07ac1c38297080a1ecc3da87a9239e0f3466584cb07ae37847058e03097a0ef214bc08b1c0e02146e58029002e108c21483bb1c050556a458e3c812f079c087838708a2134c28d8703108e46fc3d387ab23861ec48998a13037a10140ae82970532024404b81549c7b171c00986bd120238ee13285c10d3e0cfa4acc5c71f7a281c71d89591cb22c7271dc31d002538a608787031c8125de4918a0b052a25da6e9cdd31c520adc71d43bfa916281c0448e3d0116394c7708a0f0bde39741df8e598c76172c50c43bf811238f40458e530bde397450380cd019639647b28fe1132a0efc1d18e46877f00a400b8995077e100492f89e49cb328844fb8e590a6e273a7c2c02f005a0c52712c3af1c4a40327c0c6d10c1e202a7bdc4a30a45234e2e688d28817102c2914f738112022c7e84043808606a2592c32916493dbe2a581e504193db6233870c9ed311942914f3ba7e22eea40fc6190866207c2c44b39a3521602261c4c316713cde09686f29e671c040344f2f8c1a44b2795cb37027a34fa794d36d1a8d34e627b84fd1a713c9e11e8ac09e4704dc58f42f785ee09841454f2189f62a9278cc63f2a592ade31f867895472a8c55b8abc9c3303c470c4f1786120a541aa4f138d5e1b3c1ad92389e2315c432286029e1f11cc8274f0b823600c2783c33f068607f4a70816c9d8340cc9814ead80364a8a753c04b015539863228b1c9c030ebc25f4df98c8a4e7a6fbc6b90c8a16f26f8d4d5259937be84892649bd714c48214de98d5214b48aa4de38d5a489c8b948d391a613dc8804b2f80a612fa591c35b06160d42586c571215928ae08c811d0a4928a631985b28fc30c8c3f0485781120b8ca96483583a6073475347e185a209623a2c69928a51d0e26d85c70d861b345c8473385c60a9238fc2650509162e29890f30faa522436e4541aa521baa254c3a324a9040e2ac81030ab50f262e4912c86630cc40e881cd1d810cc675681d31fc906ee0dd8e848323064473d42539cc2194a107c0ff0eb200a400e80db00ea0da49e4420b9d163ccc0e78f48837f3cb40e78f4083773d0c0e78f2e83233c9c0e78f3a830f3a0c1ea8e8482ef281c11e892a82df036c013826c82830ba432941138e8e1dc204fc17f031e0644705409d8056444201ec11b028d00d60ff9067006a06240708b0d04a600d401e84a90a8e05dc04e81ff2012083c3a287430e3e47fc0a091df013e04242118a230aba3b2c089816d03fa409c811411381c2083c3a087e110ae01f47068dfb1c0a079422b87ef039214642a18a29038a0d740fd8e00813b151c0708035007a094c0c38f6f041d00d67dc81ff161a40241298547013a06cc4fc81131e1600d46f08df709a63e7c5154035806a0384843820a822727e47658def1e2e00d40f08f72813b) (q (ReplayFast.packedGroup 6 0x3a2473b8e7f0896198c16182ab23fa3b0c83cc3db1d15419e2db8e90a0670cd40b990278242537a7fbc223059609527f4c17502fa05ac7394ea189a63a827f2c5b71d0a169c7f1c3e51d1d3f764e28e729f7317a41524fb7a28e3a0c1f38e8a9f5f017c07e80da9c570c7419a8e2b1ce53e9e0828e891f3f0fac7414f8f8a963a327c6c1e3058e1fba7c1ce7f02ea037494f92650066001473c8e1b0b223bec73d822904e6092a7b2c1c51ce93d7e2fe82a49e67020416687149e633ccc6e480b30176111c0ba8f311ebb0c7495a91391d061af40d0803b066646b473d4f33833e3cca7a6c45708a63d3279cc2c5059639fc9448e7c9e67066c79c8f331d113d366f08e849e7311347464f338362059c0308447041e3cc67388e849e130e448524ee19d6a3a32761c1dd03c2077c7398e75033e047c0b64ebd9c361c5275dc3351cf53ad604183dd1d1e0f4c74182b51cfe1eb471c8e7701de112c02e81e50fde3ad23d6c2c505921eb473d4eb59c7239dc2a581e501060f4c74183dd1d1e0ad473f804901de112c3a08eb500ee452413c93b71cf13ae6162844b00ba03c406384651d1a3a1c0418e391cee07942a587ef0e820f4c741926f1d6b05d41064eb19ce63aa60cf8e8a9d4305cc7394e9ba13e031c01791389d2f0f6c7444e7188ae3a32731c3d51d06462413c8e5987c23a3a727c0fb228e262472c8e8a9c83003412d4dd382be1eb62d38e9082bf187c7208e4f1ce6374c73f87ad02ea057c73d82791ba639fc3d681a71d16397607d89891cb30f547414e5383de3a320afc2c908b20ca412c87530eae44cc3d78e5f02bd374e15a82811d06451c1ea8e8a8f5b03ec3d69115238a374c74447ad81f649bc7418e41008e39e43d68e7b04f201e23d6c5a30f5a468475b4e4f9d22390407d819b24de3a0c71c8e890e0a445473c807900320a0413c92371cfe39ec7ae831d0b4647a496c4e439f2239fa720d3b91ce603ec0fa819b02da006488a91c51d12374c1408e7e81bf39049dc8e7303ea03ec0cd816d13f205c449880191cea0c7416e82e905c60b9c88a8e7f1d0239f473d8e8901e2089406f4e4181ae3a3426584d31d1639cc0d3816d00324492386c0fb0e1a4ee47394e3f84ea16fa71ec37b1d0138e61ef83db07a63724745853f1d05374e6e98e3787be372271acf8f00e938ce1eb8e829c5705fc8ad401180b61c6c8ce87b700221022714c0812189386e0f28e8c9bf7063c76a8e731c260c8c7408e1700fe37ec73a4e178fde46743808005253d385604080831cfa3a1c22e90b29c2709648ea91c700023cca708c76f25a1382e1ee8e8f07be372413f804705a60f6c03b8e8b033e39cc19492d122820962703c4351fed37fe07681e51bfd380e22d8e8c9bff19741628dff0102002473e825505c21d5c15387a30bd218b26ffc2c5233a48f41128e791dce39f26fec3930eb137ee08f8f5a9bcb1c447424de18e223a1a6efd2671ce5060e739818324ed37763988e7c9ba70b2432f80f104f209fc73d8e791d6e48343b782f28b470e0c22c83cc8b3b168c2ce4dd182a21302050c0a101b5372e6e58e4d07be430a6e5c3d307b239924efc6d113bd33465308ccb8c3a2a2a576c61b0c32303252bc61914ad280650082b105563a6a500ce97055a3e9a4f4ca37153d03960728f5f1cfa0adc7a540e58ebe039473f80e91bc9279e4f38133026e2bb24f3ca59027a28924efc6d30daa33424eec9dd1f0610a474449dd8856109474349d983ea05b24dbc759003a279a085c10b0ee526a622d87ee9347014c0a749a1948204f4511499d83f604a24c4c04900e925de22d917692c718cc4b1496b97c208f464d493f9e123edc6fe491787be0f4c72848c787d2434a429c6330ced1ece28286cc8bd70df47d9406786fa157201fc03f10a6019a04ac21906fd019e03385cd01290efe17e828c812b23cc01f8067002e009c2e382fd049a1c7c1df403f8f66372c04a89a91ee63f8c01f80670b8e13dc9e18569267102566e68f73007e019c2e78977118d00fe0128017007e053c2e3925f0bd627a492f803f025617ac04a89891ee62774368860f26ee08ec117831b061225aa2f5d25f0bd500fe79e803e91771b543688972912b225427084f3137922564ce84e713451ece03385cd0b9e28021dfc349129100fe03385eb007e3f8404a89a1241e0efc4ec8f7313ba1b449ec839d122e18449b8813d11750efe2e68066812b019c6e685cd13b100fe1df85eb03fe019c3d988951ba200fc4eb8349061a24fc4618095136d22561df8219112917ae4ef8066877f3cf445d8ebd0bd6332c7b983bf122d17ae79e85c70bd627a66ee88e88bd73cf445d8dd31d7a22540338f7313ba1b442f585ef1016377c42489e9208637844db8085010e22ec04a84eb0a0e082a6f0c8bb1d7a374c7b989dd0bd61b4441e87c9134204f46ea89b69bbf019c1a488c3127d377600b802705fa093438f80129bab125c27084b093bf173c4ef4977924625dc4c8808b010a0224043809b1dae3aa420081b712e5082e75a820a9ba7022c04280872362374c7f481d31d61374e0458085010e46c479849ff9dc227fa6e8c6c300cd37361d7951a92b308ec493489580ce256444a8dcb8b9e019a665c06713be17244ec4895869622524cac6d30daa25aa4acc95910a6005c013824d00ce) (ReplayFast.packedGroup 6 0x165c0718a489edb3a3c4ee80d504da247c4ad46719d1e19c473f47ab8fc61eaa4c7c18f1cee07d4457c1811ce5043e73981f5031e39da056c0ad03ee07ec73b8e751d1a22bc03f817d105a3722056c1dd1d020b5405680df04f209d473b8e8f1cfe1974076832505e61dac3cb874c815b3a046e4810f00fe000400380ad1cea07cc73b817d00d21c043908344821f37240c08dc91d020b544c78e7703e639d4746845b1eda00e473c826f021e03a473f4f6d9d1a1b6c22d81f3216239d416a805903ba46540748e7f064a0d14393879f06ce39f411894fc931f07fc8508e8f04ee0dfa457c1fb1cea3a3403f88af105b116c13c82751d1e39fc164865d01da20b44c748af9d1a116c0fd8e7500fe077406b8dc901ce1be4a7890111d091be616488af0df125de18e80c301aa09b450182291cfa39e404082cf222a25dc7b68dc8a22b0c947404671818619c2880c00b079943fe02a8591049542868508e911b9216dc862c3e51d0942866e488af1d020c947408e8d0db6039c0ee91e10f3e0d9284fc65d05e5043e087807f03ba0c943b948af81ae030c0678dc901620b3c16a82c91cfa3a0473f88af03fa07ec73b8e7321623a340be914b1cf200e403487010e42484474292b520cf0fc4741501180fe4a4401d9003a56a3a0a6fec5ef1bfa3a1a7eec45f1edf0fdc744497783ee39dc4bb8e8c9edb097c84f4ec3a7723a1275cce8d09a616dc7424e5d859e3b0c7484e4f83fa05ca6e9c03f0582171c41c8e85123e27761f28dc8923f03f413a80751d1e0124741801d07d20f5c42bce890f7f1d6474247a18f3e4972128c7a104a23a223d0c2b51d0616ac1e98e848e9b42b41b2474381d6063c7b746f99d1e09dc73f465b84f216b61ee8e8e84c3088412b82610ea514fe06f8e7703c246247418e8d0706134c89a8160899b0ad41f0c3d31d05098606f8e7702fe0784130425b864a0884168825b05df1d4c90691330e2a001c0ad4261a2664ee40b042518cea247a111c27506fd061e1928e7281bf061c74280df1d1e088c29f8fdc84473a0c0c3865b1d09066e8018e78830f069c06f8e8f007e03ec12881f5033611ec74181871cfe09d416c927b228e20e42318e8b087e27743a1418781f6037c747803f034e09441f08e91033611ec32e82610446061a130ce8f1d06117c1f48e888447069c1388e790f7e3a0416381f501be3a3c01f80fb00be036c44e82611cfa16b415582231cea0bbc37c829a87c30b9c7b642519d1a09442db81a684a3069c3df8e811ce607b406f8e8f1d220b5436d845b04a209d473f83250cba0d943d0862e84a33a440d387bf1d021b6c73991471d1613340d387bf0b721bbc5d741a7834e0f84745874d04a23a123a6c3e11d1614fc741865b81be0f5c74743e181be3a3c0af81a707c23a2471c8e850716505a1f0c0df1d1e3b2c1f08e84834f037c74781a70a7e3a2c1f983e11d123b2c742447b80924a5a0d3c0df1d1e3a0c0d383ed1d15069e748847b1d06037c7478e7b034e196c73c80e31d6e0fa43ab8e890ffa155c2e886bf0a29196e0d382f088f73a0c06f8e8f0caa196c74483ed1d16155c3a6885682bf0fb474140df88f63a1406f815f1d0111ee299847b0e1b1694748447b81f6446c73c818708f63a04a98875322660a0473f83231c9e39cc3868dd31d15393e07d911b1cf2061c23d8e812a6248343b782811cfe4b44744845f03ea066c8084dd39d0206140f68161099a3a320c3c0fb228e262403a8e8b1d0600741f387591d11057e6e98e7b02be3a2c0c38e5c82bf061c8a340df82be3a443df8e7b1c9e0a0473f80df08c23ae47444fb7a5b239e23dfc0fb1f6e01d47db82791d1e1efc7428e391d12448c7eec3e11d153ede7db8e8f0b56169c742815f1d213ede0248e830f7e215e1eb8e848f7f017c07d81f7007e0b9406d845f1d120fcc745853f0f370fa4741447b88f6037a386c1ed058e1c346e480e91daa060473d91e10f3e1bec1b282f30e6239f404086f10c4e419a386c2c705d607b407d81a70a7e47c48e480791d1a3a0c73c801d0e1a1e6c1b286db1d2216942db82848e1b48340798e7b0eb209e474483e91d1d11ae8828e7884a3449400e9416830f03ec88d8e792a6248343b7875322661d3c8f782811cfe0c8c168815f1d22061c73e808905c6094406b81f303ea1c347ee8e7484a30b8c04480fb00be215c7448eb901b5061e0af80fb223639e42e38dad0556428417782ed0c1603c492940df81f6446c73c805f03ee22bc73e8187050239fc15582511d0a057c74882e91ce2036c06f891484a3017c07d88af1cfa446c73c8187050239fc165822104a211ac12d874f23de42842d28e910bde37820c3c0fb228e262403a8e8b003a44e40c3447b88f614ce2d58e7a88f7118c22f8e89088e1694748847b1cfe0ad41408fb688f70b4c07d911b1cf20884128805b1d0e020c7468e8901e2197c8628e8321fe11ac12d874f0eae48343d887bf0e2a4a9c299847aa18b39e4110825101f649bc0cd846b1ce6096c8d0898e88d70c7407d8e7b065239cc91b819b08d542b636d8e8c82c707b402c832d00121c54903920d1c810026003800902c5429604082251df5271612d91b3138942462488e88a10f39cc19a8e809d8702042db8e8500ba169c74780dd018e030c06280bf1fca372407f80fb1f5e)))) (q (q (ReplayFast.packedGroup 6 0x3a0412f815f1d15097e0568e7b03fa3a040fc8e75021e372406180d5033e47243b6801b047f0a8c73e415f8ea61e1c12f8e8f021e37240568e7b02be4a6c0ba8323053d057e12f815f1d1d038e0878dc9015a39ec06b80c3053612442a380e3047e14fc3f08e808a7f05d42a380df1cee03b40568e7b03fa07ec73990b1164908fe0ba80df1cee03b40ee906d0ea5038e06b80c30536408c0568e7b058a097c747810f1b92035494d91c923e2038c00d801d006639e411082550e9e1d2c11f82ab1cfa0a9422185fd28950a6e32a80ad021e372412f853f05360bac142453f81be39dc07680ad1cf60b140ee80c323e205d4179876f0ee247649068747041a3a342a48e8b033e39cc1948e4102b50a6e12f8e8f021e3724061918900ea3a0c00e83d70f7d097e0878dc901be39dc0568e7b053639fc16280ed04bd0a6e06180d50502495a12fc10f1b921c1473c80df1cee02b473d825f02fe39cc0fe81f90a7e3a0473a8e8d241a01fc45791a284bf02b473d8e8d115e0a6c03f80071cea07e40fd8e731d02097c19691b3015a39ec0878dc90e0a3eda14dc10f1b921c1473c80ad1cf6016c0ee8717245244cc8d0853f053639ca29fc0ad1cf607f4740832325b10a6e0878dc90e0a39e40568e7b00b6077412f90b103f6096c740425f815a39ec0ee88a2821f02b473d810f1d0207f40fd825f1ce639d414d913325810a6e29f8e8f021e3a04746825f03f607dc73b80e705363a1437c8e7500fe02b473d805b03ba1c1c9328e790ce21c5a37cc45b0e1919c60568e7b01aa0b14338429b821e3a040fd8e7500fe07dc73b80e71d1a07f473990b104be14fc74780ad1cf6077406a845709a6484486e91331cfe1c1c93283971cf1043e29f8e8f015a39ec0ee80d701860b4414d8e7303f207d473a8e8d1cee01fc073810f0df239fc33a898f0e8208342a38490931f02b473d805b03ba1fbc457c45b08ae3a44384c5a51d091be6087829b1ce607d473b80e703f239d403f8e8d0a7e3a3c0ee80d701861be41068547092202b473d82d100b6077432a866f228a3a444d4876a8df3043c14d8e7303ea39dc07380ad1cf60b443a39524821f043c14dc98f015a39ec19682d103ba1be414d8e7701ce3b5237cc727234202b473d832d0a7e3a3c0ee80d50b8603cc0748e790ce30e5c73f425f83ee07f473b817d1ce505767a68e8c815b02b40ae8e7701be07d44578dc882bb02b40ae81ff04be372413a817f1ce607f41bf425f831e02b60ae81dd04be1c840568e7f04ee09d47478dc90ce2015c3848e811d1a1c1c904874715a239dc073820d21421d0c2a38e731d1207e473a807f1bba19cc74886f908b61c526eec0d701861242568c1f5030e0a6a056c0ad12ef03b407487a19cee037c6e4467184be1c840ae81fd15a219c2056c25f0e4207744bb876f0ee248243a387091b92037c73b820d0f4202b474247a181be0bac568837e815b151c0ae82791d1e097c3d285b70f423a440568e7303fa3a0474686db08b60b24317497785d605744bb8ddd1d0a37bc2d5828c9bdf09cc2db8e8f0eba3a426eec9771b92097c390815d15a23a046ee82731fc537766e481db1cf125de12f872102ba035406f827904e239dc7478e790eba3a444bb8e7d046216dc742805d15a23a0415285fd1d0e020c2288f8c95a307740fe81fb1ce642c49018e8c84bf05740ee87010e821dac3848dc901be09d473b8e7f01da08342a3825e92ef0b0c15590aa84bf057413c8e8f04ea39fc06f8e7701da1d7474880d504be16dc2da8e850f42451450e8e811cfa07f40fd82a51e1a39cc73a8e8d0bd23a1c26994cc8f43035c06186550cc642423aec2c9213d1c260ae853f1d1e09dc1398e7f1cf203a493246719d0a39cc2db80ad1d2114fe06b83f11d060f9495a8e84853707d40f98e7322b639d20edc0e9058e37bc1558ddc82bb05740ed8dc91c6a059c061807883b705740fa8e77031e076c0ae81f51cee039c02b8e8d03fa3a040ee80c301aa01a4383870924121d1c3c386fb053609b450182291cfa39e48cd8f331cfe116c22683031d2219cc744429b82ba07d473b8e8d03ba0c740b38a43069a083429b88c3249d076e0ae80d5019e032401c803b1cf23a0c114826d0d7a0ccc0b48f0882bb057406181db222a0a6a0edce8f1c6a0c7406f8e7703b63a4473981dd123e39fc07682c90cba05fc761816105e61bec393429b9c6a076c7488e730b5614fc74241db9ce6076c7b6829b056706046e4429b9ce6037c0bf8e7683b7030c00d807502bb39cc6e481db02ba39ca0edc1811cee07dc7408e8d03e639d406a81db04da3db418e8e9122b61e8439341db9cee07dc74081f3216239d46d6821f045208c473c8e7d069e2b440ed873f0dae0acc14d907b0eb905766e480e702fa25dc7488f6d045208c473c8e7d007201a438087090e421bec0ae8e812142466c338415d83ba07ec75c90b102b925de6e4817d01ce077470189772246000400180390ee639e416482cf1cfe452c73e512382fa25dc07381dd224601a400391d6a247263c02b81dd01ce25dc84a91951cea0b540fd8e809d873b0c88dc0d7018649ac03a4e358186035471a4e439c863a3a88ac17500f114fe22c80c313123a0c18e83d30a7e3a22808c7131d193db62d38e8f0b6e3a140618f6d13ba3a3c8e28ea3008e) (q (ReplayFast.packedGroup 6 0x3ac744845f01be39dc0768e7f03ba16fa059c11f1cea0b0c00c80b308c611747428e89018e0f7c1ed8dc91d524722059c11f1cea01fc04e844702e239ec02d871b0f6e02cc01582a51d0e111c03f809d00b61c6c3db85e91faa06f428d8e8c837b111c01680190812101c1c2842307763a0a059c4470056119c2328e851d1a3a1c28d8387066d00460b88e7b00b6047c73a807f013a042401581e90166150c2a291cf0022111c23384650e363a147468e870f6e146c5098387069e06f420440118a8a473c0598543023e39d40f481711cf601fc0918121013a00ac2a68e850ee239f415285e90bfa3a3474384570a3600423b8c1e9013a04240168225069e38a484581c108a21d3c28c8e8723de10842f482a08b63149421045458242048c059811f1cea07a403f809d02e239ec02d85430e2e1d4c015854d1d0a1144743908b1ebe39f22a1c01f004a02b406e80eb01b6118474440b3823e39d40f4809d0212007c012802b015a3a442d880dd01d6036c744845f08ba3a147468e870db6146c2a284cb1d1602cc40687b5138e44ec0dec5e9054a39f2059c0eb1d123a3422e8e870a3602cc8e787e3037a150c2a3820525e239da2a2d1bd0f5615122d8ce9102e239ec02d811f005a1dc435e85b10c5617a47488e7503d201fc04e92290fca42b431845b1823e39d40b88e7b013a00ac1528e7d064616c23b8ce91023e39d40f481711cf6048c090809d00561a8c2b882a51cfa38a4016862b889e116442b45b183d2016c03f834f22ba316c3a9920d0f3a1c54315836682e3047c73a807f0246048404e8171063a0cec19a86a31d0207a42d88e8500ba09942d785711d22446422c8e7d069e1dc43dfd2290f3e472a3b8d1191cfa007c01280ad01ba03ac06d8e8908ba3a1c2f78b7e8e97196c71b45b182e20484091833b0b621a8a0b8c123024205c4393ce850b6216e435141718246048401585af04da047c73a809d02c6372439382c302e11c9e0748e7f04ee3f8a19bcfb9081105c62d781631b923a4422c805d00fe05c419b41639d22116402e83c300fe037c0b182791cee39fc74781df01da48a437d875c866f46541f280391d1e09cc73c42c383d63a320b8c0ad02ea05c204ec0250582007c05682c3066e3a4404e864701b6169c74787271d0a0f742ffce8901fe277219bc2c30c3e16cc1648e7f0c3e1c9c04e82c1005602b419b826d02c609dc6e48e8f1ba63dba19bc2c3059e39f42ff82c91cfe0b54740861f0e4e3a1404e8313066e1a8c25285bb0e9637240ee84cd1d111d2e1ec8e8322261d0e1ef8e888e4f1c9c743846320151c9e1fd82c3013a16dc2d942c3813a0b0c74882cf223239f2386c3df1d6a3722161c2c30c9e11947438e8d08ce3a1404e82c1021200ac05682a51cfa0b3474083751d3a0c743818e72858702741608025005602b41528e7d058639fc7d78fe51b911be68628e8e8b5f16bca87409d9cf60b4474082cb013a39f2338c2d31d2202b42308f388b471b9c34b86008a9302b40b9453f86224f849f6439585a6134c4e2436580b2016c75d8e72862b09dc14fc3f71d1d09860f6805901d61c0400387ef05a20b1c73d8e7f04c237242db829b87be3a12130c5a7123d097e2d58e8e84a307b402c80eb0002000c0ad91d907be3a142db8e91089e0b5438a41fd810203ac191915d241a07e68d18e8c83ef16dc73d400f88ce02b416e8faf002e00fc41d8e8e801739ec1108e851d561d4c3ab920d22661ebc0058e8d0996134c758400b88b20b4c02d85a3079a3a0c005800f00923a340ba80df1cee079490887151ce60374076819f00ea39fc74582811cb10776082828100f202b402f8097034e3a4403a801d056a3a0c3828e7904a239ec11087bf1d1a0f547558e8b0eae067c3d78e7309a6168a0d3c2dd242d058e1408e3e82c33a04075837b1cee07948dc8742821f0b941bf40f39c5239f2071c0ad05820b247d78e7e815b3a340798dc901c63a2407580ad1cf60774061844d02c205d48f891c91cf2012474183e9021e48f4721416181c63a240798dc901be39dc2a5844d01d602b473d805b03ba058473981fd03f23a0473a82d100fe46da0b0c0e31d1211340b181fb02c23a020b1c0ad1cf603cc6e48163058a39fc88e8e79044239d419492c10e4e468412b41639cea01fc85880e31d12113407580ad1cf60774194877281e7038c74480f31d0a035c1f5900282c302b473d80e31d1203ac08781dd05a2057e19691d4821f03cc74280d701063a1c1c9913881d703ac07787a081e7038c7448e37015a39ec02d80e31d12043c73981f51cee03bc22581f91cea01fc0ee81fd1d020b4438a920d02be067c079831d13e5057e07190791d11043e9dc810e81e702b473d80c323e203cc73c410f81c63a240878e7701de112c0af8e8103f639d40b0817f129d05860568e7b058a39fc0718e8907be37240568e7b223a39e4194826082bf038c744810f1cee112c07780ad1cf60b440b1410f81c63a2422580ad1cf6069c0f981f71b9239d47468e8101d6134c87440e382be038c73f810f1b9202b473d911d1cf254c41108e8103fa39cc194825682bf043c6e480df1cee02b473d81dd0ea644cc3ce815f1ce605fc96083291d1a39d40ad816103f604242698e81067a3a14168875906ca00bc1ca86db062a1534748415f83fa) (ReplayFast.packedGroup 6 0x3ce20e0c17f01ce170c1bb8e80834f496c7404187801202b4265816d033a3a2a093cdc9218a049c6e44129801202b40b6412781d63a241f88ecb1d05048e8628dc8821304241ec8e8482130b6405685ab1d1e247c01f8dc901e720e47b740e98b563a12059cf5b1ce902760e58e7480f704140d3401185ce0ba473d91651d0100260798e851ce23a340798e850056002473d80b305ca03a418e826d002225dc73f827704ea2774747401180f639d405980e9063a00ac0048e7b05ca049c09285af023e39f4040826d002239cc0f780f31d0a134c02c809d0212007c857871b0e961ebc74488471d0e05fc45a8e76823f23743ad40e9801239ec05982e5002239cc0f780f31d0a134c04e81090e261ca43d7811f01d102ce0048e7b1d0202cc09189771cfe0b6408f41239d0203cc7428109002239cc05987130e521ebc0f784d3013a03a688092068013048c0948e7f01e63a1407480111ce607bc269809d0212047c004920681d303cc74280111ce6042416b82db1cfa3a0419680e90e2505c671e8e7682c717f4399412992ee004473981ef01e63a14269809d0e5e27841e6407b81e63a140088e7300b2027403f81e700f639ec0948e7f12ee3a3426984570e361ebc4e883cc825304a4748807b1cf6004473981e7013a009405682dd0a86058c7d78ed51b91058e0948e9101e63a1423284611d0e3a343868e88825301ec73d80111ce6079c0798e85013a11640b181711cfe25dc094832d030e3a020b8c16301e63a1403d8e7b002239cc16b82db1cfa3a04112832d072a3a320b1c07b1cf6004473981630652047a0b1c0111ce601ec73d8329025303cc7428459002239cc0f3809d00fe01ec8ea8e7a823f03cc74280111ce6042400f8025015a037407580db1d12117474687031d0d01ee0d980f31d0a00ac08f82e502e2070473f807b04da0c7473880111ce6079c03f809d02121dcc378817f0f4101ee0d9811f05ca05c40088e7303ce01fc0798e8500b202740948e9100f6058c22c82731b921fbc73c870103024992094c1df1d12047c17280f31d0a007c01280ad0b4e11840948e8e83bf03cc3a58e84838300ac0e08e8903be44fc13a83151b91077e03f80111ce6079c04e81b3023e0b940b8805901e63a140e08e8908961c5c8998e2b03d107060d9811f05ca05c403f80f31d0a0044739809d003e00940568105034e036c746807b088e53c40ee837b127d05c60798e85002239cc084801f004a00ac05680dd01d625dc2a180db1d1239fc03d845d04ee44fc7468e87063a1c0a08fc0110366415c015811f1d1e05c44bb8e7f04ee44fc189834082e300447398e81023e3a3c2d38e91016601640798e8508b2079c04e807f24521e7c0b8802b047e0044739807f03ce027402c87be82e30b7c73e90ad06cd047e74081b301e63a14008801f004a02b42e3807b05ce047c223844b025317fc06d411f802203cc0d985c700f60b9c2a18e7303ce01fc7428059013a042438b91330166404203dd05700f616ec34e812881e703cc08f80b31d01047e0b88e7b0b6e047c13185b901e60c7405681bd8dce0dd2091c011065239ca08fc0f3002239cc091811e830f0b6c1708e7f1cfa25dc7144123824603cc18e80111ce6016401585b70b5644fc501826d1d223a3c73f8e7d05ca19744bb8e8103da473437d8a1c82e30044739832901e5048e01684472271048674090b31cf9047e1948e7a81e7402c74680111ce6111c0f7845f1d1203ac084809d08c63a1c041877302ea031c00c91c9056503a68d9915c8167061c008c01101663a441738e7b05c639f411282dd1cfe25dc1748e8101b2047c73a8123024202742a68e850ee2493412a40b3802203a473f82db05ae0b647408e7d1cf602cc3a78dc28167047c73a801101d239fc16d8e8105ae39f41a782d91cf6089405980d9013a042401691ef23860a840e085e90bde14642108e8681d3048c09080e91cf61c9c08f8e75002203a473d82e51d020b7c73e834f016625dc03f809d01e6372402b84590e2e1e74856836281e700440748e7b05ca037ca1f40e9805a18ac02d89770166004408f8e7500fe027491491a101d23a04059811f1cea01fc95640e985c239f41128eaa8167047c1618e74802300b4059801122723a12008c0f31d0e03a47488025003e02b405980db01ba004474081711cf6016c08f8e7500fe048c04e802d08b207ac73b81df245247543f285b1063a17a431886d906e903ce0748e91004a007c05680b301b603740b88e7b00b6047c73a807f013a00ac22a80f30db206f474281eb1cee077c9148e290fca39f47dc863083d738e485f41bd8166402a079c0e91d221154012801f015a02cc06d80dd00223a040b88e7b023e39d404e81bc81d302b4090812300223a0419b80e91d0e03cc2a681eb1d0903a62fc80e90d450cde07980b30246048408f802d0a9a3a140f585b11d0d07ae012801f015a02cc06d80dd00223a040b88e7b023e39d404e8451037b3a3403f81eb23aa0c741ba40f3804a007c05680b301b603740088e8102e239ec08f8e750246048404e802d00561b943518e8d03d606f474384530ae20a9407941bd8bf216c2074c6e506720dd2059c0e9016639f422381711cf6047c73a809d1d1a07ac71440e980223a040b88543037a372407480e71cfe07a61bd8e76837b))) (q (ReplayFast.packedGroup 6 0x3a0436d80df1cee079422d80791d1e00fc071805f015a03f49428e7d211638a43ab80eb0f463a246fe89c680bb116c03c8e8f007e037c73b80ad1bfe39fc16d8fae80b7016c03c8e8f007e017c004876f0ed6483438c82551d6e3a1c10f8e790726011c018400b80f23a3c01f805f015a017473f827b04ea39e473d8097016202bc0758e8900f63a4475b87530f3a002c41c82db1d020c8c3a6400b80ba39fc05680791d1e00fc00582f51f5d002e742805d1cfe09ec73c82751cf602b403c8e8f007e017c04b80eb1d1201ec7488eb70eae1ebc004845d1d0e3a344238e73001605b204bc05d1cfe09d473d80791d1e017c04b867105a63a24748800f03b9025e03c8e8f007e02b402e8e7f00be025c748807b001e0774744409780f23a3c01f80ad00ba39fc04b8faf088e09d473d805b04f639e406f8e771d6e483475e861f01063a1c23185be812f017473f82751cf6037c73b82c105ba0b6c16b8e911d0239f40f18e031c51017603c8e8f007e017c0568977012e3a2407f805d08be036c16081291d22043c1388e7b00b60abc3ae8e8d0ede1bec22d920d0e5648a2087c0791d1e04a4748803f00be025c74480ff015a017422f80db05d6037c73c81c1021e39ea0e0c0791d1e1974160897701be39dc110825522864834155876f1cfa45141708e80825301e4747803f00be025c74480ff015a017422f80db05d23a041738e7b05c639f400481138eda3d9202ec0971d1203fc4bb80791d1e00fc06f8e7700be02b4742805d1d22118406d82e705c60ba473d8e7d1d02020411281e31ce23bea02ec05d1d0a025c74480791d1e037c73b865d059238cc94d81751d1a07940f48113058501762a38e85025239cc04b8e8901fe01e4747803f00be02b4738805d0102020c73e8e8708ba036c44e82e30b7d017606f8e7703823a04163805d01fe25dc03c8e8f1f1a1dac0f4875d0caa506c74841c180ba03fc4bb80791d1e00fc06f8e7700be02b470a80bd1d221974164845903d21dac70d87ee82530bac06f837f01be39dc0f080971d1203fc4bb805f015a38540948e7b0ce20ca473891d4825302b402f80ff1c2a01e4747803f01be39dc17280db1d1a11844168e90812f037c73b80971cf604a473981e102fe01e4747866312ee037c73b81eb041a1d2437d8a1d228a070473e4129825201e4747819f041d025e03c8e8f001202b404b8e731da2083e1f98e8a83d325dc179409780f23a3c04b81dd87ba3a1204bc0df1cee0784162805b00f23a3c3318977012e48142248de0812f020c6f0407981be39dc1078e7300b207840ee8e8901d601e4140827904fe39fc73d8e7902fe1eb419492d90ea648348d091330e8e1dbc0ad82c305e6001c237922880f3025c748870901be39dc1078e7302fe083c73993b901be39dc1078e7303ba3a2407580791cfe1eb422581e120ca07a472f922a83d301e473f87ad041e39cc0ee8e890896037c73b81e101d64194880409783ba3a2403c8e7f01be39dc1078e7303c205fc746854b05861d2437d92d080f3037c73b809703ba3a24075820f1ce6078402c80fd047e3a44227911d00f205fc73c81ab03d23a142d58e7b06520b4c17792d883d3077474483c303d2002a11fc1dd1d1202b4007823f1d0a3b8474341dd84b6077473f425b8b8e039c748820f1ce6037c73b80ff02fe3a3422d87051cf2078402c805f015a25dc3d682b305da09e473d832925b2096c9068e811c2a1c52176c0ff00ea00743ac42b38f5a25dc2e380e71d22083c73980df1cee05fc746845b03c23a1415984d300924194741838307990b0e4bb820c8567171c0738e910e0a39e407f91c900ea09e400542af81be386c73b423f88ca0b747d7420f801202b40b6819f1d16083c11f8e971d0908fe1078e85033e3a2c2e3870501ce39e47488e630015083e00480ad02e6067c74580df1cee017c74681e5047e3a2422f820e847f08fc73f82b507ce3a0a11fc1eb0f5a0bac06f8e7701d60024056823f1d0a04a40ba820d1d1a1d0438881731d0e46941b2837e847f002405683db1da23a2a0f5c0df1f1e39da0f4c65b0786133473f83e11312031c74281eb1cf6382c73c81e91d6d07ae06f8e771dc23a1c045865f0592187c02f844b00ba03ac23480ad0cb64b4437d81eb033e39cc0f092292a6e23e20f5cea307c107a69068e1083bf07bc0f89086838308c48888e80830739cc0f68182822b15ac2cc40e781ce39fc74784690382031485f80ff1cee37242d38e7b03d239f40ef82c5031e25dc18e811508d5077e73f8e771b9239ec0ef8e73001215220f4c0e71cfe11a474781c1217e39dc07f8dc90b4e39ec0ef8e73001202b494a80e71cfe0b144bb861f08d236b48ae918d241a1dbc17682af24a5077e1948832838339fc23080ad03823a2c0f481eb01b6022473e81df0b4e39ea0f5ce8b00be01946e483e31d09077e745908b058a25dc0ef41e992ee0b0417482e305ce3a0473e8e7b064645740efd20d0ede0bb41558e790e0a37241f18708838319bc23084911cfe155c7468e77115e07942d381c11cf5072e6ef8dc8838325dc056805b058a42946fd8e7d1b920224171805f01b5039e747866f08c202b408281dd0b4e16946e48e7b1d0a015c247849107c63a2c2ab8e8d1cee22bc0f280e707b23a0c21a8e870382020c7398e1700c2) (q (ReplayFast.packedGroup 6 0xf7c8e380b51d1e42fc3808f831ced00460078e85000a002c6e481050e85003e00480ad000a031c0058dc9001e037c95a80111f4e041a008c009015a05b40ba8173000a037406380c1001637240828f5d1cfe1d6479c82c70ae61af402d8e7a801f0024056816d000a002c00790bf0361003e00480ad02da00140058011001e39fa008c00b08d20024056816d000a0bac10a8106801f04040d840058016372400480ad000a3a240078e8d03ca07bc73b8e7301be0fd4745400f800a3a240058dc91f3e01e4742838b00f23a1489c800b1b92015c007897700e239ec16280791d0a118c7438e8d234a1dac0028e8908ce42747484005802201e47428065001e01c473d82c512ee02b422f800501ce00fc06d82e31cfa38a400280791d0a019422f80ad01ce00fc06d82e901a5001605c8e871d2201e4742845f015a019400280d3216639f42f780711cf60894008800f058a0024845874f0eae47bc3d887a3054218b432a848f0846101c28c81b90139001605c8e87010601e4742845f0022019400780711cf60b144bb80ad1c520484008800f00e239ec162800b1b9225dc02b8009015a46748ea8005063a0cb48ca80af1ce5034e74081f11d1902e603c8de480233a3400780711cf60b144bb800b1b9202e400881831d0201e47428065015a113422d84531d123a4474382e923b9004605c8e73088e01e47428065001e002c6e480ad1c063a44746844d08a63a2474391dd002218fc9598e768173002405680e880f3002405680d3017201e4074c16d1e6205ca069c00b1b92034c1f18e8b001202b470d8e7701be038e7298e7281bf06740b640d380e239ec00782c5001637244bb8009015a01e40b9816d063a05d47094079801e01c473d800b039501c60058dc900e23a2414d85ab00e2034c744407180f20b7c73e82e71d22003c4bb800b1b92037c747865d01c639e403885e90bde3a1c703906681c7037c74782290016372403c80cb00c600241f88e8300aa00c41c590c481bf03a403c82e705be0364007800b1b921684131826701be3a1c07180eb87b23a0a071c10f161a381a06fce911cfa002c6e483fb0bde18241ec8e8321fe39e41558b5880f3018c05680791d12477474380e301be3a12071c0791d12018c056845f01b600fc12f40df9d1a01e4744800f0016372400480ad07ca0f8c0738e8b1d22037c0ef81e503de39dc739819d02d5037e164838708a2020c4bb800b1b92015c00480ad0e2a48a43d4879f108e0f347398ea1066a0c740d3407980f2034e005829f1b9101e60058dc90b560a6a007ce7f001e3a3c069853301be3a2473f80d300ca02b403c8e7901d639f407980e31d0e022c06d82dd05b63a44740844f03f9038e03c8e7901d639f473f80f301c6037c74480d300ca003c74780ad07f611240fe8e8105b6036c2cf85a50c123a442f788f481e70b2c04080df1d1239fc0058dc900ae111c0fe81611d1903ae06f8e891cfe003c747800b1b924afc7cf407981be3a2473f80d300ca02b403c40e381be3a2473f80d300ca003c74780ad04fa09dc73c8e7b00f301e438091c71fee3adc73e8e9108ce4a1203cc00b1b9203ac00480ad24ca05d40c0807881bf39fc0078e8f01a616ac73d800f1d1e19d4069845f01ce3a440568065250a39f416780df02260c0a06fc22500163724056827d05ea095473c8839238e00e404387011cea4a7c3b6817081a7003c747800b1b923a1406f80e301ce19d474880d31cf60b4c08983971cf200e4110825501e6471c73b8701253d044e16b8e7d05b63a0400480ad0225034e00780e301ce3a4406f8e8f001602b4031827705b205bc93d928501a6021c0458e7d1cea3a1c2f78973069e3a0419a837b035224fc449410f886a123a079c00b1b920f8c24885571d15038e7448e85001638da06fce85001637243a1800f01be036492b8e8e81bf3a3c0058dc904fa09dc73c8e7b0072037c7488eb70eae471c3d78701253e39dc1ef8e8908ba3a347438847237a061c73940df80163724073874280f305b4739405d9fd239da007c00f00ca002c091400f801e3a4401f800b015a01e473d805d250a036c73e812705b602048458e81241a380c0fc40798016372403c90c4815f05d40b540798016372416c803f015a03ca02ec00b1b920f947ee8e84801f00fc05682dd01b602b401f807b1d12002c6e484670535002e0078e85001601e4747805d015e3a2202ec00f00b9016e8198e80801f01e4747805b1d22003c73f80df01fe3a2401f805f001216dc73d82c501c61dbc9068255043e088473c804700620e2c3cd40e380b63a440078e7f00f23a3c2db8e7b058a037c07f8e890cc607a206fc05b1d22003c73f8467001601e4747803f01be39dc02f80ad01b60b0417382e305d239ec73e8e81044a0954906876f2336066a04bc2c90e29016e04b8e8900f23a3c02d8e85001602be8c48e32812f016c02ece8500f216b202dc00b00f23a3c02d80c708be3a244c4879a80b701e4747803f015a016c73d805d1cfe03f493d405d8016016c73d8e9b1d1a01e4747865d05d600fc071861f0016037c73b805f015a116c0f2805d1d020b9406d826d01fe0d94744867b11f2386202ec45b0db6451431787a50ed5016e03c8e8f007e038c06f8e771d1a079402e8e81012e39fc4bb865d00b6451204bce8d00ba) (ReplayFast.packedGroup 6 0x514018438782ca37c21c2c61927790e0626f884086cf1ab49d943658ba61e9a1b1c3dd122d0d162078f7a8677086480442f38d3a0bca06fc1f501bd0ce6042927c866f15c46fb433386265382197c5cb17690cb6306947c8653186421843238c7a252a18ac22b2a5d0bce251950685df186c97442ed86de51ca172c2231f8d0b861a494b485bf1c44765844085b301448bd42d7828e052c0299068816306041949095016216a20f6c21106fd016602c81ed24510b4e34c92dc816702cc6e583e307b60f5472540b381660b4c1f783e71ca90b4e85c83f51c8d02ce05990ba85a30e9c2798ec0859f207472287f50d0622da165d219024d0b1629b8f9c858711dca329252858320dc3c58fc0856719e433b918f055f3b2c2df427f8a6e09fa152c63b16390a8672286c50d12243214fc61507fd048e30a8122847309a411c417382da54e40b9429b8a16447a13fc35b23c504be09786c484f706dc8a842798ad2403213bc0e9077509d630b881c84e70edc7bb4271893e03a4a4e426f873a1892133c3af27b1098e1ce93d8816702cc86942618baa22c2081c103091e156212fc60b21a1096e1db804f877a013c22042599b0e06dc5a24179824a05e212ac0730a4d09466d58540847f026c87d82be846319142d942259a5a13ec555422389d62a4a0e5c4bd039507060e08a011d3108863878fea8293014c25e8148841f0c2418d420d880225742f841fd86b62fe20fcc5610d064ac430141f780ae1a7480b400f801e16f20f7c4dd26d507ae1d283a319f107a6272852d0e45079e24e8fc8807715ac02b8115107e08ac026803a83cb1ae432786e683c345d40efc8490f1a1f5ca4d835283bb148c0e441db9c96109c72441a7887a3f120cdc19b034e2e320e5c05326960ef20e0c08d14023e9415b8fb08343068489c41a787422e1a0cdc3a5170d064e07a80a8831b013c39641878daa202a0c1c621290105f631a8b1c82e3117420c416f903a1a242c0416b84460cf20b0c593099215b49a8415f8b8a170430f85c721e90576683861d185d056e298858b0fce154209ad4d31b2d04a601782a305520b8c947412789e6391203bc04700ed048e23a8664824318d43744113893e40e2087c639070104261d3925481e70ec426240ed8d0a1a047fd40eb826a3fea074c02d003a051a073cc49186e11d46054005800a3b9476782ab1db9038e0998b4281a7034c78d818b1c11034e0bd81811be502ee2968d72817335dc6ac8d86816f02dc7d181811c4d02de0c7817f1c1902d634c86a1068102ce6e583eb1cad02be184860d047a3c5c14a92e903a20c6a056c61d270d027630e809b2049025e3488561075e4034262807984764f12038c61f041101a630b86d680bb0a54591405b8b9a162202bc4130c0d00ee05280c501f2455c152401188764214221400f8d3e1a5c19f400b9e3a06140c9818c80130ba48bc400781da025a002c00520fe0ac48204005856e0ab481d4003881a16ca000c003063a00ec73d8001000a001c8c78e791cba39f417d8a02800f002c6e480110002001c0024003801637240088001000a000c003ce7f020e0b240038e911d0a0f940734003807639ec0008005018202fc0058dc90012015c740800f1cfa39741678e791d22463c2da832f0005003e02b8e81007639ec0078e73001637240088e7702fa001406e800904623d6c73a9095006600e473c826f0489015e00281051d1200ec73d800f1ce6002c6e480111cee05f400080bb016e037416a82511d2201a4380826120b100ee000800905a23a04059800f1ce60ca400082cb1cfa001406086711d120b1473f800b1b92004473b817d01ba425401d80391d0639e495f829e8023001485f800b1b92040473f829b000f00041648e91058a07da000c15d0001000e02d81091d0500060078e73001637240c08001001e39cc0f38e75000e00247ad4001800e000473d8011001e39cc00280dd0016372402b91950066000c01d80390ee63a0c73c831d00f10046004807f016500060058dc9001e39cc0c08007000201c43804001800a03740058dc900d20174000801080e31c840078e7300124b04059405d801e038a008c00501ba002c6e480570e2a46549068e0e800f001406e800f1ce63a040f680070022057c73d40118022003c7398e8103da002c6e48057000a037400387ef0e0201747418071006600e473c80798452001406280c1017e002c6e4800904da00c41c582730df101c60078e731d0207b40058dc900ae001406e8007226d01760058dc900760172003c0111d02003c73980050182002c6e480090102020c00080071cfa3a1c0388e7904562394741805d0e021c840c0834480bb001406e800b1b92002405683eb00d242fc02e40719d02002c6e4800f1ce606040058dc9000e003c73981ed000a0374192807080230044740407182b646bc9324011802201fc73a8009015a0712008c00f1ce607b40058dc9063a00443788e7e80b708a47844011800a03740058dc900ae003c73981ed0e2a476418e8009015a040473b83d11ec9003e00280c1017e002c6e48009015a05cc0b6800f1d0a004473f805b1cf60cd419d83331d0201c473c82291e1203aa038c1750016076c6e4405b802239fc162800b1b92003c7428009015a05cc0b68f3102ea0c7400280dd07b2096470983e51d06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdbc1b8863510b20282154c23705512166180917090af158c30d878f0f221fd43b388050b0e0bbc21485f690ab20ec1bf48478802126c0db91690a41210614a94808ddf08f4107442b85f60bd406d42d794560b5a212c0f30061069e35c86450ddd00560d38181002a376c212842b1bb120ee1b680130f6920ce2829120905b1eac1a1481f87f616ca3aac289050a01243aa41a19f0a0682089c69d022517e634e86a10bf1190618086410dd9204e10d80da887b03dc054400b801610f216cc00b05b10e4e00583928997002c265438780160e1a128c00b04a10bfe00582fe901b002c965410f8016043a3f7c00b23b901ee005807a8013002c00440a1801602823f2c00b29cd1f8e0058f6a8a83002c2a047bf80163e623dbc00b1e311ed600595288f63002ca964641801619023d7c00b1db51eb600594a48f57002ca6a47a980163ed23d3c00b25e51e96005915e81b7002c06d4031801600c23d1c00b21d9134e7b88f7909a63c523d0c525297e149a3cfc4a326e91e7620982308f3720743fa87c5268d1dc649d876d80161ae40f2854085a30e9c16886830d0a4b0c92a4385870a4c0a3b5c61b09324dba3aec3592a9d1d6e2b8951e8eaf04f42d6820e8ea30fec11845eba2c2083a2f1cf452959176613283368b47176445845798c6a168a268c02b28fd0cee0db809b03b10c862b886450c110a1e1da8987098902ae055813b009613120edc0ab0276013408a41ad88263be4293414d801615e2068c64511b9033e2098fc90a4e12940e2404f809e455a060c6d32219018e1d484be80c34cec2e790cf0e6500de1a58bc88047041493d401fa04e05b200ac1db1bad002e00586b5006e002c3ae801f002a1b243658505029a008c7d9885f25c2002a011c015006e002c3ae801f0a0a053403180610046155c42c876d077a178c1bc833d1f35019627e88f08017002c00a801f0ed6051c2f580c1002a007c3b5814700c601844358f9305a6550c03284db09821d42032c06300c20cf41ac876b00ca1af42e295090c3e171c96940c1802a007c3b581470ed62264005806300c23ecc1bd833d0641017e340868b2415008624b8ffa8017002c010944311fa0a1c030805f018206a41a488d706f25532060c1a306750086005806300be0a2c068400b835a002c3ab80c1002a007c0a3806300be00847d9885f09a20a0a060c0cf0182155c10e475780160cec10c80368677018402f81a9230a00da068c77111f9002e030805f003e00540688287028e002c44c40d181a20a1e3ab803681a30344060806300c2017c00f8015028e0a1c3b8885900160a0c052886510f2441427b82ac850f007c00a81470f3a0a1a0d6c06300be06b401b875b0f3a23f4145828300be0cec0318061286a1e6c16984c48f3b017c19d806300c21dc414582830f361314169886a8f370084853475b835a00dc00f80150eb6051a3b8c34b10bd06b6a9f806100be1dc43cd850d03591e6e3b8806500c6018402f85170f351dc63b8806500c6018402f879d0f3702cc00588130f36217a3cec7710a251e6e6e082828ee3018402f821903511db6032805f1bda3df47ba83d91be51dae01b821900c2017c3ab91850351048ea3281228ebf4d0c96f475d8a161d5a3adc5070eaf018402f8219035d1d463a8887f09c221e23a9c51908310b4630c82d08ea313ec27789988e9f05fc70f474d892e4b123a5c5710c8a4cfa3a4c7f10ff61e2c3b4877f015d1d1e1d1881e86c70d8c734948321ad1d0e2758c1e86c7420c1b18e5a8e830ebc8d347338c2a2152267c56f04521652202c405099d0436943810c8e5f06dc762472d8b9633aa395c5cd0e53173c9a64727a7f2366c2e58da2880b10140e981cd1d491c6e38d85cd25aa2f1a38dd10f17a11c5e1eb88c68e2b432c86d83d321c51c4e4dc813d08111c366c594211acd0f3635483cc84db0b9c136443d894a128c01841a7887a069c74f842b1f9d1c2627084f317491c0e35b808e8e031b3c36a8cee8df743bc6c98d7109ba353a37ccd8b1ace14dc6cf46f18e62093c19f46db89c22a6a33dc05f008a3c2a156c0011ec60ab47b346718ce219ec53e84e114e119ee27184fb191519c65378c7309de31fa336c75f0001198e5f4834714cd197e08284908cb7120c33f844101ee18ba31cc3a726f60422318c69b0d3e16f2317c441250210ea316c62d1a2a187461f462d8c361864605462ba91e30fc3088d9a8bff176c33c45fd882616ca2fcc1a10b8917c6700869d201917be189929c8b87187c80245c18c3e0d9a2dcc5e30d9116b693192708b53184c0c3459f8bb64ae22a6c5cb10ed15262a7858b0fcd15163c787c524e1115622a88288a8711d4336453389e649c2167c5cd0c320b3a28dca3713d204cc59044d7851e3f4a266c02d003a053a265d3770ad20eb408d82d888df19242d9446b836e12644b08fc083c306dc0f0446395f204f4628445b962604f46634459a136268a22bc5cb168511563e1927088a311440998f2288a32a7409e8a3481c7038c563444da56e2092225c3cb1d4628542224449890619fa223cb0f027a330a218cca70c1a32b2213c7510a45103e25a9263041d1026931831a880f07ec77a43ffa69a36721f1c49b0a7a135a1f0c35b0dc10f3635586a719190eeea5486b1196d0e5e2009428872b534c6c443938286) (ReplayFast.packedGroup 6 0x245e36a86d117e9109e34e84270dcd240e1c585928c9708247e8864b08310e2e2b48f97071650622f5c5eb10391ea61d687a882d705ac0d444a1894222da47cd1f706cd1ec614a8f17130617d2007c7b1001e171c35e85bf84ca3e5c2b485bf207123d62df88b691bf1b3c3688da4916f090c1208030907300fc2e38fef10711aee3d186ba832f065c169484381aa030c181416982d2007a384c70911f120e6a0c82690f52164a3d8c00f0ad21af42e387b12316506413494768f63003c2b492728f5315a41da890c8f4b5484a0d46bb87264882339c6d10ce50bde17b80da8ce7202c7c086111205196e27984e119f9176636a8cc68b7b0dac47a426b8d7a18fc13585bc8b7f0e2c2c945bb896e1a8a2b9c3af20d638022b7c3ab0b2513362cd83ab0f5111061a1867e86e73fbc1d787410b2615bc1c94343890e11fc06d43358d760dcc37541afa74206bc32d42f3891219fa173ccc909de2a0216ec3431e423492119ca311516026c53041af8c3e24da0d5d54b0fae4e620a0c2e72955043636a85d8808b2f143088b56801f050401f85c70d7a0b744a78233001e1224240821905b6036c1b5816712b6544402286730b76141c88d8759099a06a2007c23302820a944a782dd0d7a00fc2e3896119d2003c30f84610ce618fc4ad87b101b622dc1bf84870d4e0d646889238801f171c0a086bd12c208cc007836906d60bcc2df810d007e171c688867908fe008a086c2dd0282171c4a78233001e0da41b582f30b7e1af42dd869d066a0a9445b8359021a1afc2868045042a1fbc2918440808b06ac0d78045222d0bce01f85c7107219e2007c1410b8e043435e8233129e1afc01f800f04d60bcc24684870cf2036c10881672a2216ec28689b7035d0bce16e8141021a08cc15286bf08fe22dc17983b70a1a066c771410d82820a942e386bd12c233a411982dd021a0d641b588b70d4e15cc30f84610dbe25cc424848711bd15ce086836b028200fc2e389630282171c16e82a50466043445b83590d7a258422e847f1ec23444220c44110850436119894f05ba050401f810d0ae619cc31f837f12b61ec22b9c6bd0b8e123424389730422059ca8880b50b76268c95a87112326110a246c48d243a04141bf410d85ba253c0a08247054a171c35e896119d208cc234831d007e036406380d708ba18f423f845f054e3d8468880a90b7614fc22081c70ae654441c9810d09b606743918916846705042e3823306d61e92119c94f0466214e10c855c84671af44a785c70282214c33f830105f21afc01f895d01b608440b3951106820cf4119898f099a19ec28681ae931f059c35f850d0355214e4a7885312ef141c918495d8b8e263c0a048538b8e050442982a519d2253c16e86bd1332030c1b5821102ce0d0405a8305134604ac45b89771a22257436b87690efe1e544d485371e760c6a4d4cad716f22d445d480af174d268e0d4898909891e964c7803f0b8e1e9433f4999828200fc2e3867f0f4a263e31e8676821b25e40e384410d86091c0868f031f12074480a4979a05a3f3496749778b8e19dc31e867f060225cc1b5803f12ee464c22249778d7a014c25d83a90f5616bc19f4973807e171c3d28ab701b5258e3d2867892c32c34398896292bb202c42493972085253e16e85cd006f1afc01b8a4892971274351491f84d23c1a48bcf3b080a2b6a486c7a30fc9003e35e800e91fb54f442448f9972a139c5cc48f582ce0cf2472c4eb0a06290a46fcd111015235e46b84c1097e0ea41c948d7893e1e8c1c983b1098d110645b85cd1aae2eea0c6c43b031a110245bc5cd17951a1e59784c085e7173427b8b9a85bb0b740a04225844a13842778a9e85bb099435e85c705fa1c7c392804705e6171c17e87250e3e011c13286bd007e228c16e895b00de20341b4897901b518c61fd8f6085ff01b414442f3849a00ac188871c85bb099435e803f0b8e0cfc71d833d0c62119c0b3863f01b60bfc0378724828317340a042538d0e52ca10bc6cf26d1002610b8008847f187411f41418b9e0f3c46185cf0282086466f85c705b61af46b38b3b0d7e367c38d826509d6094c1798d7f036e0b7445b90c085e70bcc29142538e2216fc232825281d7125c07548c785f60dfa16dc36904d60b6c1bf48b78c3e18c245ac34b152d0d0e27784e1152d0b7629e849b067e0d0c1ac81531bc50b6e35e82db05ba003a451c31328b51946328864f01b51c361a58aa48caf14dc32b46618c2a521a32bc8df0cae202a2ecc6d119b905062e786bf0e36337c2ec85c70cc2230c0a083cf86962afa0a0c6bf0e36099435e86c3007e01b40a0869f28b620320a0c6f91b3e1afc38d82650d7a171c2de95092072187c1e7838b0e1a05041f490c9033e20aa330c2650daa3664392828905d608ec61e8c3b21f905960b280308bb3173c35f86bd0b8e15c438d82650b7a191c30f95090bb2367c451871122721c341c5846908e210ec68946578cc2195ca1048af86d6036a204c497027a102425848a38b9e362a44ec349063d206e23a862483bf0d6c40d8531036e077a44cc61b1a31224e10c9000806b075401a81d890ff136c2ad487986b61e2c4358fc090ef14c48f1486b83664b3a432cc85261511360db844c83070a540c1485f9406541242cc6470c92036a423c30902430a5442340a18242)) (q (ReplayFast.packedGroup 6 0x31b2679c3a3074a2ff24cec3a3074a33ca3a7cda50e9d0fe62e58c4887eb0a5458843f3851a16ac14143ed8c223912174c0d9018e0c0a05ec67f0cf2121c23f82e9017a267406d43e987ea0fa41fc83ed07e6392a0ddc1bb1b9e0f6419880011b92073c7964dc99e820f647a143f587d20fd41f783e71cd10fd672883f5218d36ae306860b178d0fc61f88a4f09fa291a55ccdc914950fc628184ff17810fa66d583f107d20fac73643f19cca0fc4871485f8c6628a442f8b0c951b18cc3ad4a89951a2ae42398a889bb3280c2d382089ba72b1c2e58ac09ba32aa455a853d15951d3e710874f02fe467c7024dcb817e032c1814dc9948e28fc5268a45115229426bbc8e51aed2a3623884771519357ea1e8d5e9b871c44a0b86089b8304543d78fd08b4b1c442d28fd495372a6c6344101820254726d6c2e3054536ae86590c307ee3932070c0e1236d117ea5c8d6f09be353206ac0c501aa08721b1c45f0cbd061673281851c110ace15983629b4b06046d28fc28e9f1d3c7e14da587d60f647e54d99831606047ed4d879b0e0fac1fb8ef09b0f3c041f88eec9aef293c2768bac832b04140ca4d659ae2361429e8da89abf357c27f84e51551357e55d84ed1ac102ee1d7848a817302ec05c4d598742519c20094629aaf2aa46b08203164d350e14a8c189a5b11c468e40b99abe365429e80b88177356405d80b89a4b350c26e8d6499db11cc1d0852a99cb0e94a3d931699bb208c3fb83a50b021a3c900454da8ca1532664c6d10c1603b265cc50309d6220a62ece25075e43349a8804d014a031c07c842122b12a9628184eb1549231601681c48bc71fcc40085e3118903b60768e4498b71aa42738e4498a3158499a40ad873a02b2608c23b05791f8e6e68e25201a050c0a287e297af175c2c946a38b021a3c25944e182561a8a1c2c4e107092f1667984e719e11a8e1ce902c89ab1ae426a86a2976b18843994ba9916e249a5c3c12b098d2dfe5e2861317992de67f3859a968b125426242d189e60b421ddc6a907750f8e35683e2965f139c6f444d58d36135201cc039253d15be2b6856e964b127ca4e427b8daa09ea589c6d11ded0b2e27982ca83d31b4c0f443c98c1a0f22106c60f04192c3ea778dd095f32be4a6c4b058c3a5012218c4310c26182c6524afd8bae132a1cfc39f0aca160257cc4f709fa30422cbc5d70b2d2b5e34c85f895a313dc2758c72956f3d8420d80d7154f054496744d58d4213542924a87874a0e8c543497981ae25e21c8c6a3072212eca994a9b874a318a54bd50305092a4e27584f71a59245e36a86d1122e36cc587809b19712a2e368843912c52a061a58a6c946f1b543688c5a945718841b34a13893614f413d46db8db634a427d8aa6937f26fc279850114dd2806095902c93e70d2421c49e9827a37524f0c219036127762e493e8837b11840de49d186922c1a4e3c6a90d56321a4e2c03f0b8e1a64a4f87a2906b0c1c62e429988c2194a0c8c191106a0a647ef49bf94ea13ec63b49b7922629b24d4c9a917c618345f249a98c22186c65249638d9e1b4465844278d2e109a49bc61f127119ce30f8dea84b3096467644d5880e1baa265c56920a909be238826e85770d241a58a7a835706ac2e38963057615a482a85cf001e26a460388370f160d246568be7160e317478b81b3036e4b3c64a42b389aa418c72383e91ca906ae0d5893726ee0aec9ec85c7001e0acc31e94312a4e3d844db82fd0cfe12244b982130692132a2dac29501363b5a265c5c70ad24154484800f0996323464c8c6118e22c2c5f588471961132e9ec85c705fa19fc94d83b5007e4f6c3d1861f001e24241e6856920aa0dfc1458359137e16d436f84cb109224fc3398a78936f003c98041ab869206ac49b82bb0b8e2424007856920aa4bfc4a7c2fd0cfe535ca3a893908c203141ba848c835724dc9ec839d0576171c2b490551212003c67481ab07e613f4261834917c2189463341ab86920aec49b93d9073a171c2b490551212003c0d58c7119462c2c5f58cb108e2224a0d5c5c7057615a482a937727b2242400782b30c7a18fca188f6103560bf44a7867f28ea0dd20d5cb6b159e2da45b081ab16cd224e36886248d27141c44942bb8d260aec2e7800f069231f24d4c6d50da23392349c6c30b9e0aec4b1800f0b8e1a4a4c7c14b00011a4e2b4869304764172349c34926721a4c3688cac8d27263c1a48693195a2f9c583861126dd263e1a48713160d118e34584ae855f0abc33b42bb92c64f642e3800f12124ddc23182bb05fa19fc70389a90692263a4d4d3770b8e4f6c9ec8055007e268e0058522931f31d46288bdb15fa31ec0db89838c22513215dc23b17462d945ce8b4f16ee1a9c1ad805d0c220a543c887950ece214415d86df05d6187c33c446392c6260c49c861f12c624249ec839d09ee4ddc11d800f0692118a4c1c4f71305118e674846318b626645824463931e1844231498f93462f5a231c463131e268e573899986121c4a4c7c29524021a3c77b446388c64dc24c1c96327b20e74484800f069233a45b78b49159e184409e937092c724dc007872a92bb13ac27b8d24926f173400793e90b9a24dc4a78359001e0d245f18ca529c631624a7c03f0b8e0bf433f867906fe07b43db4937801e17349f348398ad220e22ddc58f0b75) (q (ReplayFast.packedGroup 6 0xd641bc882104162b92083cacf1ee6045407883b5075a1eac24e90a281e3249c35f80e5289203c2081d30b249d03c608a909b28ba03942b58ed3159e1afc22c81db0ba61af42458cc901e25404181837729fa030c10485a70e8a39a419f40f18a1a04542f481031d46041c06a82a31d9a279c7b38f871eae3d8c078832a820f3dcc4ab837f020e444442c8208820715ac35e8f7312b6040c10a88590c0253b43ad84152271040e08a837f036244440248dc081cb04547698acf01ca249c08140e58d7e039426d81151ee61164664890f0092278417240e5924e039408a8ed3159e040e2b583b51ee60eb408786bd0fca350c25b86470205043e0ed856b1ee6043c72f895500ce18dc72a82131025043e087867500cd043e31b8e55042622cc10d810f0cf939564ab837f06d2036c24489771d46041a072c927159e230c56786bf26ee076c08a8f731da617a472b845928ba426c66486bd121e012471e875b0c3e19242d382a301ca34160ca806681cb34141ac882116be0394572813d174534161bf833d0432084c0b64cc98ad6517472a86470c923a54151860689ab3a1c26a4c558da61b5462a4c35873a165a1cdc39b1a092b3e4938c3506922d941a489271cae4ddc7449357159e2dbc09e84f719913a2e2758b949d13249c9ab8c35124e395c1a48b630c2a2d9406884f726162dd2743c6170c2a2f62742c6d516f53a0e1a48e84986b249c7418e5706922dac5b18b490c3a2d8436a8c5b16cd2af655e8c349d0b13f45b54e83924e3a06a9393009cff086c0874e7d8daa2e1273dc4f709d651a273cd461271939de27e8c9e92c70d244b14e75869231b2739c0e9156d39c61bc86ec957b185430b8abc9cdb1afca134d7b8d9e1b4c6bd4e699dea149211bc237212e53f41bf4d0d8692321261acd0d0c3a30d2140c28100de2152487d45d121e0ee2686c4fd1a1935ee27e8d7a986b13f461a446388c6202a731c3fb0c3e3f5267bc4f719ed397e33791131fa93976a118be50c2e32b272dc6190c362f6272cc6190c362d3272bc5c71da606aa621c4e918852e365ab861d17192a363888a8c9cab08247ea82a301b23a52717cd75164e33340ef8c8a9b5709a438e454b9c5e38c42a58e1c8b7716ec816412f8d5204ba5bfcdab16fd240e2b489028abf064c96d855e9ca72ad42008a8e9ca32b8c5c8809b16b939365a88dd5169d047e78881a70c8a047a725ccd9198a137466647cf8f9e4742724c2951e7e4abc5894e47902e048a321cca71936048c634438596ae2d345a7838516a10dbe1b786429c87280c7e94e41851e38fe1fd8fd089ab2f9c30e8c6c884f127421384d49c7b16942f34e3b8c2e184c5ab4e399776316c5d34d439a863f52714ce291a1d38de30c861318d931768158c5c9c6b309c04d8d009c6735bc6c884dd1a99386670c8b5b0c3a2e3a280ce330a02139c52d4e3394be13bc60f4e2b8e122f045d684dd174138a626e8d0097df1b4c36a8bee96a72d545a98b512a962d2a713c41310d1388606b81c49c3f171c26481aa9c37331c60586151891386630b861516990bb6176910499bf172c66e433799be0cda6fdcdc91bf5385e287917c9c2b4bdc30693048387070ca624e1389e24dc2708d3cf0965383e1d985989c1b35a46a390811b19193630386010c9a4412198cc1919f6026c58f41bf866206fc0004e0b8daa1b446734e09988a3cbc61f4df1a20e093c3744cf9838e07ec3754cc78c3a185c68e439ba49233e2025d35100964214052843b018e0e6a0a6c017029926f627584fd1379308e306861b262e308a65fcaed1be1053601483bd2a3504a60a681290061042636786d50d1632fc0848cc69c0b1afca244e038d4a39126ffc68326c137f642c860299bf1cc47884bf78c362f9a5f9cbf30c26186c5fb4bf397e6185c66f4dfb9b16185c6184d438e221d6a532cd4314c937ce30c861b1805232e9be88ca9be3345c30e8c409bdf1b3c3698d88957b13f46014a918c3e17f2084c3a7268a0422271ca91153e0b4455e40eb89c603aa6f6cac5158e18845654395872a31243098c3e92f325e42914b178c3a2c5a179d1f1223a0bca6e4c61b0c2630d26cac1c30a49350e6e4861314c10a8634082a088df15c423791050c0d26364c6858895eb184c30d8af492f34ff44bc92f497fb52146ca49a39a9a350c66247178bba4c8a2bbcded19ea3672255c82326e248043fb84aa882315dc094c12908211c5669c8f2887bb1b3c91743db9bde39121eac3dd27be0f5486383db21790f761ee871487cf268c30c861b17f90f7638b90c307ba42ea1eac3e707aa435a67ac6130c323472609cdf11be6351a4d1cc130c3a33d24c6d0990e4d243e20b89a28a5f2634297890e9bef181c6d686009be70e841d28d149be30e8c1d28cfa9bdf1b3c8f98dee9997186c6654def80be35226f6c6150c263452076c05f01d9374e6e985cf0b9a2afa0e0c155030207026f4c5db161a28a4319907c9bcb169c3014de18da61b546694ccf8da61b546674895912a26c44fb84dd139d377e20b85229bbb01746624c3d984e30dc5f48c4d0d620b12208c4110c0d302636a8ce2980b302430b86150c263012604cc09187a18746894c098c32186c6044a659b9229921cac6170c36367209ad4d3026a0e542968d749bb7100455a4dc98c2e186c55f4da588ee) (ReplayFast.packedGroup 6 0x20a43e183f3027a26e46ea83a119fd0f261e481a7000a138e35f889c8793069c0028109070a2644168d30b109608f4168438585fa171c54c94d682130424007800501ca1afc93f838506962b0c409930a870b0424007800501ca0d2c47584e2821303941c283c902110e161128109800a39b40848349137e4c2a112c5c7257a06aa084c0e513224fa2002c005118604220cdd30b27a2212a084c109044a001400780e52a4e066c5d38add17962e6c09e88f68337039400282250212549c007819b070a2b945c293d1152626645d1438590321b3c3538d190709042600288c3044a03943be8c05000a003ca93810912ba14fe9858d170c6e3522084c005044a1df4a93800f0a7e0394602810926161a0c34086a926c208f4614410981ca301408446db847a026c76441099c8a212c34483190211146e1d286fe844b001407288d3044a230c01b800f249e1b3c1a58a39147e2c3c5264225800a230c46980e5069608945648a69158608f420a88f084ef284c5574225800a089446980e5180a003c13b930a85bb284c52e427789b6039413b86990d3a1a841328f06844b234c0728c05000a003c1a582250a360b74985451b800a003c46980e50db5089628d8a9f044a03b236dcc0506962a1c36d851b044a2a7c02f93708db71b3c98586db297a08f489848d3800a230c072877d249e1b3c01b86bf069628fc6bb82ce8efb069c002471f954a4c2a2afc67b009240b21f9cb1715e5069e17e85db0e3d00160d3800501ca1caa1e4c9dd0575069e1e49527034e03949f38005034e4d5c309834916c618dc5b241a7834e549c1e4c0e527d2001415d8349069629b44db8a53047a23c426d855f1b5e234a0d3c00501ca30141a481a718f218dc63441a7869200140728acf07e61df40d384391cf62a2c1e482cf15351df6002834907e61df46318c8117b61b3c587c23d11a70e8c898477d800a0d241f980e5180a4e946388b0b17d60e9c09e823d0efa4fd489843f398fa31b45838be7074e04f411e93811ff9069e35c81e50c8a069c1b8883b11a601bc1f9875a959f001415d80e527d2184c1a4834b14da18dc5554abd8d7e0d243384aab869229ba54cc06f05f60a3207fc0ff091d234e17d82f50026036a002c0050c67171c0d58633151a217a002c0e5155618ec54c8aab0c66039417e85db051a0a149099119000a2af41ac86331a2218ec30f8acf2a4e0f34607930b183631044698c46959f39b4a5d8820957b176c17e801306fe19fc10987b695570394546890915334c0410c8819292621fc9854a8d85fa17fa52bcbeb13cf0d2411e8c611902323458589bd861210224c8c3491cb523ae31a930a84ef13043438277097d232e2bd88ca893f12746ef41078aea041a031c49f00c519be33788ea8caf1ab432b47b18c221ec2462c6d508991dae369876a90af1b4c8a8427f8d5a09fa3f7c36d268119de11e88568143081c05042c58d5a0b1216bc2d7206d18d61a5881283e707cc9674579842a0dfa17cc8c526e902662bc80990c6a0be418086770fde0dc491d49798bce00124aac3a727690aa624e8e7312f20aa24a5c1871975247e96d81930ab9243e5468a2885a330e460682d1183522ce27e93e4903339645c643999f0a0e62409ccd11996295a37fc4f70dfd1ea635e85691ee604543d48311123d19d692f849d0fc918de27b83a10769055e39994790c3e055a2fccd51229e35ca281d1e51321118e834902d0726145220ac4eb0a062aaa1dac3b510521b143409218876b1f0c23142598daa1b44661425384b22ff2072cacf11862b3c12980e4871b3d8481b9069071a2ada195c3ad097d039607281010c6e105419582eb1cae4ddc10586cf0bf20ed427e8bbe8c6f0cac56782530202136c9bb81950ab114fe26d9390876b188440c432b959e06c419543918426255a195c3b502022b3c072839119721afc9bb832b16f10ed656781b1159e039408083912a4e1afc9bb8b79076a0eb429f420b89fa082a2fcc4fd177917a624e8e69129514fe2b48103020e26f4486441589fa30ca1c8c0e5020233dc35f8ce928924ddc08084db01ca395c9c88a99044a1b6c310937924a5094e35e85d704ca0e2c2cb41018202230c5674191880a3afc6e79439032104060728ce926ee301c0808e5726160bac72286a904a63c3c68141f583ea0cf2195c56904731ea4081810682032b3c4618acf26ee1afc0d88b7901ca08e408083b5075a4ddc56780e50ad233a460386bd1cae256c19587ab12961bc40e38107072600c43d1929c86574c2c72286a913a50aa6739902c82032b3c0d89377180e040211ccacf11862b3c0d880e526ee301c72b86bf19d208e41ce8b7884734c2c41e8e450f921a142578ba28363175c38f4107862208e2081c6bd22320a9c88382a901b217e2080ce57020503c61418eef035103965678ed31ee604542b580e501e20eb41da87ab020e136ca1e832b056a174c49386bd072204040d8432b959e045407880e50ad60eb47b983b50f56041ca1e84db1da61afc4ad810f118635ec2e98927121a1f9471e853f047209a43a2861f051e2af41ac88370f164aec5c286a72471082e2758d62821f12745878524820f2b3c76986bf022a03c449385d30ad60eb47b983b50f5638f4486853f0c8a187c3f284b704d2041c01586bd0722395c0ed81c90e8a)))) (q (q (ReplayFast.packedGroup 6 0x15ec4b589a90d720282091c31f0246328c63084390daa316c64643c1946e391435483c1191113ce3ce805a8873186c5f5431f824613cc21c831f09d60f069dd8bdc863f048c27984390c1a0c7c62a83c12a4e3914354834b14e113ce27985e315a113ce27985e3aa4e048c0688e6c89e70c7c09180d1161632045f5876b19310c7e091805b063e13cc2f1850712ee4d7c7b045e380b6497c09187711cd913ce091831f00b629841e0c12300b6004c3b88a56863f016c209879d191a2fac2758f6113cd048e1a4812310ca048c30d831f09fa2f8218fc61b02460c7c4b5888d104e43cc5ef8be10a6237ac5a491530c3e11a49d441238692016c09183c109b64e8c18f896b2a4e5044367834b144e29ac271ca1314e10f061a481231d020f042bd85e308624c2a1e0c05b02461a9c36784e32602086428390010781138e02d80130d4e1b3c03283c192d63912091c4e30782048ca2884f3289d048e18f84e302462232271c3c100b64c04a2889dd26ae184c27b931f11190f062ff84e30692016c2ff83c10696136c241923109ee2aaa2ffc5ff069215ec4d4930a8bc7016c446882905fa120c9d4861f1042178c1ac8095286519f60db8d0a8bff0c7c2ff86bf02462274446412390621fb441487d70f861b3c9e98349024517fe009805b00ca0d241e0cad1111a20a418f834912d60e12032c2fd090619f42ac861f00ca136ca208820863f26641a485ff15020c7c54384db1ec241a473b83fb073a13f41e08c9c950f17fc4b5930a863f17fc4b5831e950317fc4b5805b08263d8418fc6bf063e4c2a4ccc3490bfe016c4b589992616298626d834b15a23d849af84eb12ee29c24ccc5ff12d6016c209930b09b63d849c88abc92d7184c5fb45ff80b625ac980899913ba0d242bd89a90bfd2776241885292d70d244cc89dd0af626a435386cf104639143fb84fd193a25ac83049dd85fa016c4dbc5db0891266602d8991882628a2320ca91104117261838408887310e4658453389064e9c8fd821306f619021c2c80b23d608f45f7404f8906104c02742a1a07e124a128c61f0b65048e5738be117b62f7c27985331a16073481e405b8af6016a032c2131cfd016e02d80650b9239d415081aa80cb048c02d89990692001411d8c6700ca31b2091c1230b92016c73a81ab069237a45b1412380b6001411d899100b60014091834904a231c41b791051e2109461c2800504761b3ca9382510d224d82128c349000a08ec1288ef28247048c4ccc05b000a08ec150899186922bec6358bd9189e1d263a49060854300146f4824680b717341a48619000a08ec1d1805b0fee186415092eb18a520d6184883491ef3ab44da48f18d9e3022475c13d08ab115444648d38d1e09ea40cc06f01b51f9630f8fd28c8715c43f242d181360bba150c4eb0541094657d813d18c5048e1a48e36800b0944072812305a2001440c86430d9e230c5e54643801e38e2168c25101ca4f9c091c8d30c86094400282d101ca23ac0918b4d171e08f4032412381ca001412882d10c86234c475800f02461b5427e884b047a2d2a091c00f0d7a202c27e88171096066c11e812316b523ae0078f3b17162efc56d88f126c6136c5de88eb1cc22f0a475c6cf225e0e741d38b9920d22dec5d88a131749234e072800504a20b4400782a511a6190c27e819a91a73cec5aa8b8b17862b6c367809d26c60a3c5868bbc8c870944072881885a3094400282d10dfe190c36a834916c1190e9ab864329261ae4a2785c90c32202c72346438b92190a168c90904a20b442e3885f03550b4612886ff0c320014168472b8d9e207237fc34916c5190e30c85ff9d064c2a168ce830335094608488c30e56042435c85ff01ca0b4400282cf180a004c12886ff260e190a128c6b90b8e06ac54c82508c87205c37f86ab0c8517fe08488c30bfd1df636a8cd68e570b4400280e50e5313f498646ff980a391436a8681869231622ffc2d101ca4fa204cc5c7013206aa168c10911860b440028d0c8a7f0d24535438586922a02168c5cd02120b4407282cf180a212c11e82a117da1b5462d8bfe8543186415042d18212001407288c31be6212c1a4896a859f0bf431d85fe82130b3c00780e50e560b3c007800501ca04241c293e8859f001408482cf01ca32fc0728d8f19c61b5462d8d6a859f039408482cf000a34241688c05280e344a168c00501ca04241678d0909fa0b4498542cf800a0394084853f059d196e1a58a608a7f13f49ee42cf800a0394084930b111a18744188c310fda4f9429b8c2082130b3c3618005059e082c16784fd059e001429f810901ca3014367881d0fea0014167874307463ff2084c109000a0b3c27e81a72819042616784fd02120b3c002853f89d633f2084c2cf09fa001408481a727810426367861910461fdc36b877f059e136c084823d1ffa4d841ce8691170e0c6a167c5cd0a7e039465f82cf181a18de11e884a859f14fc0728cbf05430b3c1d182a08a7f14fc0728c05261514fe98580e505a337a4688410981ca0424168853f001e1ca229fc2d1000a039435f871505a204240728c0526162cfc6a483c9827a03b2168c5cd05a1055e2b0815685a30f2416843f38cb62f121e4c0051c090b46002810901ca30141684109800a039435f810907921c541c2853f0d7e1c5465f83e7111a) (ReplayFast.packedGroup 6 0x9944518b2505060a24a8185c7020e00c4079849521f21d140a9835903aa089a0cdc8c3009e1c0c1ae848b0d7a099410f88a30b7a2212037cde900dd03c679a915b1e3d01be4618703009e15ec1ca8257164a1c0c35e82650ae240e41c285bd109a37842e381350c8e2164215821500de231c0d480f10336078212bc7031cc2122c027835d070a087e0ba831d069a1e048e38265026a41dc3f0915d04ae42dc847821f22210e1635e82650ae216f42f4435da1ce34b46c942dd8476171c9b142a18b8e08ec18f4249828a0ea425d87ab070e05aa113cc37189a309c2728de2840f171c81c414d8af6053470441e1847601968168def103a1f4426284c7092a044c26d85c71bfe01920eac23d103a1f4441187f71ffa295c9b0839d09b61a0c34780650989066e41187f706b20e742c085610d06401c8f184b714ae31320a8cc05271e18b20a6ce0b1131019635090f9244a054c1ac84d923c635d2027c8c3009e0194113861b0192022c12a877106962654441888910e6284c42e4065809e032c05f8085002e0224013800f0d7e15ec0328249029a23540028fe1060625e20a6c065029a013c46a861b0e1205420a6c065009e497c02788d50c36003c47388c3021e066a032c065009e15ec00b8027049a0014a93814c80cb013c0448087001e019430686130c3614bc48d892312420bf410381f7125a13f40ea41678d9e146a032c065009e15ec00b8027049a053400241518192022c007815112d624520a8c00f0d521b14414825507090196027800f24be265403288c309b6043c52b8914821f2654273896d13ae22fc50989fc80cb497c4ca800f11864c2c4fe8c5b13a5013e02781510c36082c0a8861b0c1a043c027800f0af6230ca15834b102629940328a6282a3059c0a8804f0445059e1a5804f1186054426d82d719aa003c20a8a5714aa296c16e8a2482a3003c985804f11860544a15410f809e15ec087860d0c3614040b3942b069629940be8a6282cf003c4468829009e043c30d820b0c1a15ec1a5881314ca298c17e81e102ce29620f0ca5514be003c44688310fda28940f38a5d0a62078481f903c821f230c087420b869628e2087c10f009e50f20b5c265275d043e007930b009e003c1a5896b14d1013e08795270416186c607820b021e549c007804f02d60f9c4ee84ae82d7186c30988c315da2774625404f8416043c4619527001e013c44688290f860a844ee816a809f186c309860d0af62bb46238c4b068a013a152c219012a256c134c3690f5a1572105c10f043221fc461800f2616082a00dc41322ae20fc6fb801b2109082e0879527109505460078636821f1afc087820b02a2186c4618b5f15f2003c44688290f86186c1348e4c82a3043c105870902a109a65a7813d1599082e087820b0c36147c087820b13b2186c0ba800f04d20a945af888d06ba20a43eb8b5284d3043c10589d90c3618342bd8247000a26445ac420b821e003c0a886c11186082c36782690a3f2d542738b5084d308f4134812b063d146e11e831e82a3043c00788c30335048e5ad8b5513322d42087c6bf021e186c0a88af902450f9e30c861b0af60f9c60088eb15d512be30d861315ea30b44758c1682d7186c2bd83e719e612ba0b3c3a5095d048e0a8810f0c3605d40078123118605ac0b3412382a2043c30c861b02ea003c4618167111a20a43e182a105fa256c1ae81230a362ffa091c0cf0245146e2bd89e907cd0a8630d861315ea30944f48c1682cf306c28d8c2882a3043c30d815109fa1d0a0a8c10f02ea003c0a888c302ce05ae44688290fae186c1ae816b05fa07546158c1f17e214f428f41d58d4e4a94150884482d7186c309857b1b922fcc612954b1859059e30d86130c1a311c6f48c4a82a3003c087849d118617fc44688290fe6186c3068a3702ce127429281c502a20064016902d073a16142b0867482cf003c0ba835d093a08ec18c8005068a07542de836b02ce084412e839302d50756007888d10521e3439b852502a206cc25681d503fe05ac1ac86412a9e2fd21aecaf115d2229c57788a506b917fe30d860d15da3f24623410f8bfe043c70245ff801e4c2c2ff49e7842a231a425c00f109517fe087800f1186212a087c5ff13ce043c53086d90d9e13f42618c2b17e2284c60f4a618d9e136c0078a57847a44bca4a831e821f136c81b8143093a1a1c834810f1ec216f412e87ae93cf230c10545ff8bfe279a51bc2650b79279e461800f13ce30e46148c5b0daa2fea4f3c00f12d5276630d861316b50d7644688310fda209c87986a70dc214dc1b3835d0926153c4e58e929097212c4b583191852306c02f802093331aa48c1496b8c3618da257c7f30f8612bc25a868f1ff1227e27b8e8a825f003c370853706b2526409742699c8a525c89741658d7a1eac19f834104d2059244ec3a5173d065e25f8197098d21960078c5a8f4b0d2c526424b804e005c12547718696227a3b5c2650d7a0dfc41594c913b117fe007930a8bc71e94997843e884b12741a28b29072610922e6d5190816036a279cd511a5234f429b86e1207e154221cc6cf0daa116c6da43c180560c4412e871c863f20749f793608143028416c412398463052050c02f2691016e2e68349063e3214091805b014231544258e450d524e6a050c12300b613cc1e0405b80b6)) (q (ReplayFast.packedGroup 6 0x3cc1d88445025611a404480b10172184c18f40b19c623eac81a80b11fe1022666a8087016e02e43099252810f08f451c40858ae23792032c57106fe035406f82a31bca0cf2016c02b003200b4486850e800f013c2bd800700ca005c01292e1113625f446781470266021400b8089004e021c0bb892b049a10147a58f250cda0d3c1bd8f4e80cb001c032938f009e038c08b845081c701949c7804f11861c042bd81030c5620f440e87c922c2060c9c781ad01c60e949bf4183822e0192081cde900c9038e11d81a680cf06dcaa74065a5c2001c461804f0af60e54033946b106e1ffc081806501c604cc5a38b111682060c57b4065809e4b842bd83951186019ca35881d22c201940df828307f106fe2bd839528d620748b081ad074a0532032d2e1009e0194461806728d615ec1ca881d22c206fc1358273050708f4107872c84e751ac2bd83950a3509ae1358c2e80cf4b84027857b072a001c03288c304e604ac2288701107a207440586bd04ca15c43e987f5102e0f0478386a1098a26d43aa85c70632019a139d2e1009e15ec1ca8007118609cc380881d22c206b4141851109f2374a141c04f0af60e5440e9161035a0e941c34273a5c2013c2bd8395000e230c380881d22c209942b886bd1e0e0c141e0857b072a230c18d823b047a09ac617849f095e19d41bb855f050509ae3808af7189a2fe45098c2680cf1af413285711e0e1a8419983c10af60e5446185890b060e74341868f098a12fc07482d909b619ec14182eb05f653f46e185c50c3e21641b5882b095e054c03384690cd635c46b284d882072b145658a85158e060c533406580ca001c0278103271e114417e814b0af61af413285db034e095c023824d062215d419f826b06d6110413941ad998a1bbc60c4103835a0194003804f1c2e145c7058451029649fc28889a302063d8a139d27f0a2e09ca288c57b072a0df61d29370835b37a4027800700ca385c2888451029649fc1be8f490b02355c6dc81ad19ea00822c0ca9d1a7e080c58f41ad800e16042098fc90a4e1a6435089f9035a0d02139cc1304e50df6003837d06f21daa2c0c065000e013c70b851124fe14be0a58451118604d47c44065a5c201921e8c1c7003e03c649f834d15461e0439080f1063240647f88e3107a23eaa28fcf59031638c20aac48b017205545514039891612ec05b834d15121e1c81890511cce1c1c01c44bb8e9e2a8a0cbc1970bd1101e36786d519b5019603281178af6044e17e86bd0bb6069c12b8113008e4902032c007009e101c35e83c104ca145403180650f4600c408b84c0880f230c25d92cf095a101a280cc3714ce080c57b44bb826a122c1ae8d5f0a2a438225bd4cb2889101e13293af080e20aa0cbc69d032e5502257c26510561d140cb41bf800e15ec24e82a9081609940df836906d624ec06d4491989a369c5a383e719dd055606984771b3211cc0aa8c0288af031c206847d0c5d1056282917c84d30dfc4ab82688627093447b802b028e40b217fc6d50da22a0a16dc6b70d3a1a8478341e98d9e0e120dfc33d032f27e4292416b836e4604099907127ed045e189811702d5019600c86870d421c72003c007010a009400b8027010e013c2bd80652a7208644678177049a1014a93814e80cb001c013804f0af64b8408389ff139e28644fb80cd017e00a400b857b092211dc0f489e524be26c41de850d074a065a003c00700ca013c2bd806f0d7a099445185bd043254e420a85c705b612bc06384b70b8e08642bd83b71826071422b80a9037e3fac17f814e895f10ac55680da882b09942de8219082a12bc25bc47d0ab912be10c842b095709a404a443f909a24ec42c44158d7a09942bd88c32a721c046098415087e0534323884c887f16f4215809505060da440c44158af6304c1ca937287cf08f43a44387a25e207418c87f50f8a1a8a083c2fd034e095c036824c800f041c00343858c26337a1b1c49726dd0b7e36785d885431b54161428b88ee0a26367946c800f01940278175063a0d343c2857b25c251241ca800705160e94144428b84ca16f458e836d13ce1942144c7010f35001e2bd83952892353c69f89ab135e331423b85cb0daa2c7c99585a924a6413c10087e91396001a12ec8fd06cd095e2ed8724849304f49994227847a339210fc71105be110a103c571082250620f0c4ab0d121a2c961858683ab1a2434593c70b961d7a0cbc477298104a62388fbe80cb549c0838065009e04a40ea819706da07820cbc143028a1c0c40681e106d2099435e946b0af60e540958207043e089c0d28196844f099439282a10505087e82f821e840f0e741d482070299087e2f185c50e220d8c21f41e184ca20ac3a28199049212fa0eac8c300ca013c0a181450d7a099440685bd0bd20752094c065028605140278257043e104409487ab03c1087e381857b072a050c0a28703049210943808411002204d441b87ab0c860fec87987d5244a125428e83591b1253446bc41e184ba1fba0eac70309160d7410f4065820e01920cdc34301b64c7431741078af601be17e86bd04ca069c2ed88a3051601b4126880d005e40e2032c04f00de066c38188c328d615ec70a86bd04ca228c212813510461fdc083823b131a0e7403241078d7a09944518b2503aa01b43d580310de2041a0ead46b0d7a) (q (ReplayFast.packedGroup 6 0x2de5be8bc714922b7423b8e3b11a102c6023819f105902263508e68809f0eac1d987aa808303ac5d040079186001a00dd3810b11001e04480b10036001c02780410af603c408180b70c5503c6a5795270d7a243c07840418036001c2bd871b000e0224027801b295e02c42bd824702ea0c74a9386bd008203c69b1814c80af210c4ad40418af652bc2f380f9072a1c0422b8411227241342b882070e62015c13588990a364d841c180410ace03c2081c5c7295e15ec05b9527029a158c08b81af1826161c3f887fb0f161da43bf8102822f200c40491610ed2045a0a6c45f19ce2d046b789bd1a9903e660983b7209502c6058814d1212006c00380f8829b013c003801b016215ec38d8701016e18ac36b87690efe045e3ca810395c62d745c180af179d03e62bd871a81eb214437040c786121ab436781b709364304aa5861f0fb21f7c40787950ac22512058c0c70036001c02788c30162365c61b86cf01ea186c59b8d3f027a146a07ac0f91b2d02c646181030e0202c2071cb41027a3532058d4af0162186c57b8bf9184e306418480e2816352bc05880f48207230c07c80b1092103e638094af0af603e4058862b029a138418f40f9a6c61c042bd94d30d7a243c6738b411b0618ac469936081eb4d849b1868f168238cc9b78d4c81e72b8c5d08e2b06c62eb2078c34d11f623fc5718f370f05038e26e840881bf04f45d040d5983204f457b40c7809e006c003808902ea0c7406340c999d62d0c13d8d84818f52bc2bd8395069a23ec47f8b5d17062b8c3c186d511320c7c9b08041025a15942b386f2816f171c35e896081631af44874089800e006c044804f149e2d74571823d0c3604cc0588bd5163a05f430f8bcf1706158c14a85f3041d02c636786d70efe083c5c140a38c36059a044c01b000e013c5e8857b0e36179c003801b009e184c2bd824716ba08f46df8a4f15c604cc28d401b80360224003803f11c6239c1d293170f8e1fdc7fe88d481131c0c00d8007002e03340648029004a15ec8be808902e61414473814b10fa44e41de88e3074a134a044c01b000e218c46d917d09b615ec04488e3026e0e94207928b11a902264778863017e005c8e280cd0196032492f88e911ce24c4296821d016d006e2d1801b000e1adc36586c90b8e141426d9539007202244ec80a30af6091c0a5843919b9028e9e881e9005902264ec8a41169e0b7c28d813315a90196322875a807354e419a80de806737e461d402d847a2d6a00fc6cf1cf9006e4618007003e00b4019917d0d6e023c26d88b122da171c0448065080e022401c85710036358c6728d40803700e4044912f19ba0e7458d8cc11a46284c4ce801b1a5d02262bd86130c362bd45f98c17137a3092032c06505be0e940f040658b8e02249b086d700ca0c7c348879506b2116c1a98cdd164235440e6932a8113171c9b1936123d644bc341884900ca0d6443b92390dc2187c66e83a319e234842fe8d2680cb171c2bd824706fe0ba432f82eb23d6205c9b0856126c63374032950125f6352a032c84305d20bac897839d06063ebc07b854b088a0fac82781ea806745f435b808f09b622c42e388c322da27649e886cf19ba00ca016d16d005a007a01cc57b18764d8c89783a51a7500b68be88b1000e06740ff86b7011e136c2e38379067a0d0405a85a70b5605e458e875b0a4a15ec61d8ce9005a44bc44e932b16f62b6c5aa83e7177900ce11e8b4e805b028c9e8401fa2da001c01980c722fa00b4287800710860ba42bd8c3b116245f47c8824709b61adc32f80df016202240e38065003e0da418180f701aa03a40e591f9227212ec05b401f8d6e22c42bd917d01be02c432f8f91009e0c7425b85ab0b420ce400f83d10e16072c01c40df91622c741b685a7096d022600380b10111031e941916d108500ce8b6803280cb2a8c5118a3d148a06dc7f840339c2e01944ab802d0d6e22c41bf836d0af6001c8be80b1038e091c1278c3b06d2136c027831d0112037c8a680e30066031c8e980a5201e03c2019c03301b5038e0558ea70d3a0f42019c0f9000e45342bd824704e244e4210843b039600cc07181890316387206fc57b048e037c2259215080a2b8456f8adb15ca2b644548ad281bf15ec12380d501d2072c8fc93510916107c55c801503822d3206ac57b048e03cc07140898af63cec943808704060222058c1970b4217a2032d16d22fa019428740a38af63cec9b293e280cb01941bc80b080cb00b489e93310d6e22c400385a10b4e2c7408180a30b560354153917d228e07fc032816901bd028e92c819301ea0074210862e80cb1c2c2bd8c3b09b62ae4032841d0146072c00a410383e617a2044c57b1e764f8c044852d0a622eba016d16d005903ce202851f15b62b942988ad881c715ec1238aa3010e288c80c8f59039a3fc2058c1f5096d021651f83a7148101965c58b93042e2e22016ce61005a001c42192830d6e019439882db046d0196003884306ee15c44588de5096d00ce6f38f5107be3d52016d17d0ae200b435b8033062236aa019d17d0a1e15c401680071162171c35b806506d6444400f85e9010a0b6c01940a38af6301412381550112414428f8a88811333542bd830d1e7500ce66a81c52222143c2b8857b048e0de430186070c3e191c42c87a7003a00cc20c80a30896) (ReplayFast.packedGroup 6 0xb4c84b86088203001c20a8b3d01f21b3c6b48395187e33841848a131b02079c6cd8f3f06b212ba05cc6d70efe02261078a8480d71b4c296829e80672f4430b8b5c803f007c019806b177e001c07b8bba80d701ac07b804f00d700cc00f800702aa362a019c8c3006603dc35e800700d60224019800f11e2243c0228e3880d700cc07b8033009f09942ed86bd05fa069c037825729560f04035824c8067022427e800f003e00cc00394b30d8a20a4413883121e61fb409787a500ae2f1c2b481010a1a013c05c80cf01ca3864089881129b5044e24585a50b2202cc88e84f32986252a05cc8df0225013e00784fd29661b1441887ed104e43cc41487c3017222cc6e290e50926153c0ff81130b4a436402783d30735044e27e94b30d8a20c472281132801013e00790e50ad21af486c83d307be17e48648e6b22ea057c02782b506b23bbc1a04101800e007c044812f178e003c27e94b30d8a20c43f68101017222cc5c780b9001e52cc36288310fda209c87988290fae09e41d782530926153c8ba81ff08d20d64222923306fd04be044801f0d7a099409785d7120504be13286bd001e13f4a5986c510621fb441390f3000e367c6b386f90dc20e0409788b306960d646a2849b1a262afca6484251afd044e0898ec707023092089c6111a9650041c08d6c81130224019801f1b26001c6c680f78d7a4f642e981130d7a4f642e99377071601544d640c9827a0322079c0c70c5503267d4867c8113230c064803301122d740ad8ba117aa1b3c0038bc9175a03cc0a883810c222e444278bcf01ee0d9a0adc033003e2f440038bc917aa2d745d6815104ce2e420a8c4e50c3a11c414440898192054404441358ad619ba089c265071502260198113003e04d42f093db0a1a512417e9377127219fc11d8243210a002c0ad815d02c2256c044416188a2052c156415d9832309c57b89bd17f1056e88385fb02c6539209ad4491b5235c409a8d4f0d9e0e04427883d06ce03dca0141518192044c00f803302b613940a88d7082b700cc064811302e6007c09a8151893a17847f795130f56428a09acda91ae20d7470d8288822700cc0038da1022600cc0038d4719c20c246b486cf092e1ab41c0884f0d2a20f41b3856102a2170c3154113803e00cc00381131b39032646180c881bb0e748c340c9806603245ae8ae317aa2edc298831d01ba05d41a68781026a13945d6413597aa2edc6f78bad11f604d43088bcf018e2e0a09ac49b0d5a14c49b491e307ba03040f1820505aa1c6206ec3f1149e460410181330fd21cdc8bf8b828193007c01980dd02b603242728d7105fa4ddc2f0895b038e04d4a2440c98066007c06e815b019236a46c48b4705fa4ddc2f0895b19de08ec0e381350eae354a09ac24304823fbc1c987a30bde22da064c033003e037418e8175069a056c0b087890ffa1e043cb8007019218440ae853102aa0bf49bb85e112724ec4121861f08d2153c3f487e70fae43cc2c586dd0dc6472c342830f0ba20fec18a9092819337bc0aa82fd026a03220b0cc49189a30bc17e89390a622bdc5fc93b10c3e06dc234854882b737bc0038da102b613946b4415b800e36046ce8b3d19c20bf429880c90c56031c6b440c990160c34391884903fe11a406440dd806637bc00f831d02d603740ad81670c3a18440ae81830a62058428b852e81bb136c27f927f069a2b1c53381170f0a0bf49bb85e129ae2a3c3b78a350476037411f8a1d0139060e6d48d1f02fa369a0aecd8502ba360c0bec2fd26ee178449c856b2762090482a866e82c305f417e85e11272544c9d8861f08c24214234854f0fce43cc3718359091a0ebc0b0417d998e145408b416782ce36a46c48acb168e4ddc101813319de08ec8bf9163041d059e6f7881d22c205f46c28ab5165a4ddc099816682fb202c42487e90a6240f439181ff08d2032417e8ac723022d0a064c37f06b2478c37186850c3e4ea4064415b98923134617893915ee14045fc861f036e056a0b5c0071b022b046d084ff0a6233840b58b3c82f31f8c07240898112428a081c49d0205048e446882910021e340914101893a1af42b48103201a0402091c6210f61007e00f803302462f045aa8617174a003c35484eb1d0a3912091c01f024619540bc8155918605520bcc00f000e37ec6ae86a909d61df47224123803e00cc32a88c3000e05546c64103a7aa502a00fc8c302f2040c32a801f0c2e2d7c5a885370245007e0818179001e501c5d7801f18b505e6081847700662d7430b8bad09ca0a244618bd482e70ebca2b834508c505a635e85d70b7d040e461810282cf08ec1078cd28207195408181558d7a175c2b4941f04ca5424233815505ea194c1c584c882ab09942b486bd0bae0ccca8488f50361053631881b4822f018c2f884a11c01040e4618033000e11dc08184e511e2045c30b87230a6e21946d04117988230fc29b800f22a5040e6108d6b1ad2185ca0340f995860d2c6d040f78c3e02de2b5900480671adc003831d116245f42e3826125c245b412380b702ea015c07c8b1d06da398401986510b4e043406e821511460cf41bf81c50332067c07b819116620b0c59d40f9816e001c8be84db04c24b848b686b7011e23c45e38add174e2e6c71d8362816f45f48b68261000e4b845dd84db016d03c62b887311bc9))))) (q (q (q (ReplayFast.packedGroup 6 0x322c86a8c9683e7186c0038cb70d9e172c28d41eb800e0d2c8b581cb0266322c63f84030f961dfc0f58ca9000e317c107823d0cc507ae0a58007069645ac5b985690396322c63f84030f961dfc33881330a2636e40f5823b1da654aca0192e683d7001c1078c5e83d3173c6d98e4483970d1c003834b1611072694d855c8383001c98082e114f906fe1ce8e1e8377001c9ab41b18bae3c02052d351014a4d6400840b78d520ebc70f8b2f016e11a41fd9158835f177c017c6c90d9a1a5c82a850e803b00bc00e824c835b548c7194195800e31dc0ca83491a7d069e28c842083431464889411d8296051c08e84be8143092c050419f899e09b20cec613106d06667138ed2832f001c02d93e6832b4b845cc41918ade22dc26641838ef20c6a0b9c6af06b621da0b8c2b11ea5040e357810282db0a3c71f852082d7001c1a38b7482d32c2409e8c7e803704f400d4167800e4fa20afc5370a760d9a0adc3491759055600383fe829f32cc02d8ca6821f52bc5e441098c2e4dba083c509223d040e02e835b25f104067e98a031099022e0458417072640b207cd4b516e501de03b89bf18fe13d465040cd9602026c5f040cb83fa2fa2062ce2919f502fe003805a816f139c9ad40b58ba6217a058c0b7195d01ee0d0913880ef26fc53e406f89a208b202bc6451099013e0628ffe805353cc54b40279c4a039200bcf2714cd003e01580190499001e007804f004e001c14b8057002e0db46e58094802f003c0128017009e009c003829700ae01bc0a78f73019a032c329804f043215a435e800f019a032c05f8029002e01d489c81a90b8a0c0c777406f852e033405f8dcd091e25da02bc8c3009e001c130800f00ee22547b988bb004e00fc02b8905243601bc9854057939e233c02b8363136101de00780071ee622ec013803f1b9a497c03788c300ee239c354810f1c8901de4be89cf119e288450989e480af15fc50c4007804e003c00388f2804f05a400792e1007e009c0038971020e281c4ff818710522704354935c809f003c027826100ae003c02782650d7a175c1e28f9680df4794281860f1415015e431834b1201013e007800711220d2c50392e111e501360269350808b1b3c62d940f09ce19648a9403989d24ffa01bcdc71c89008e28386bb0f460caa00fc507022d003e02280f71186007c01b806f0072003ca93889f004638649858baf0d5201dc7224023803e01bc01b804500721afc152856900ae0ba405a8b7923161c3c919914b038a1114221848500f6008c6fe8ad70b610116037801f006e00e402788c3048e0014003869312ba003c5e588f1111a20a440586bd121e0112027c00700de00e45e38037003e003ca93895d11862d5c30b88f1009d01be00f803700de02c417e93b10912057a058c15500dd01de36a82df08b6017a037c03700de001c01c801f006e230ca9388f1001e257403b8c05009d01de0038039003e00dca93895d118623c400786bd04ca16f421f8c3b009f4c2ca518e44806f230c01c804f00ee001c07b803680ef013c01c820b0f4a185c92786a70d9e003c4728e44809f007c01c804f05fa0e44081810900ee17849d882f30912040203bc109272608ec00786bf000e03e447886a70c6a02c431a86a7001e01dc7224103803e013c17e89b6816302c445a814b126600041ed84fb046502c69ea831280ef001c38682e709de09dc518404f82aa00e400383cf000e196c35f80f9000e003c30b871e80831874a3383a11cf100e6461801f009e00e402080f700ee02c40ca885281d703f44c440b1807203dc0ad80771c36013c00f80412a4e15a435e80eb16f2164c8c5822102061c1492280b12461040e10c870113c206a426d8161092a2b8c9b78ba081d708641ce845901d639bc4c440eb84321c044f081a909b6058424a9201174101de00f804f0072010407b80570ad21af40ad807705d202d45bc918b246644e4222807b0046171205ac3ab07660ddc0b2407780ae08642554041807203dc00f8039009e056c02081671a0a007c027815b008200e40198bd5175a1ab40c184690722059c48f85690d7a02d40b5837f23161c3c03b810306d21d640e4816d02e605c441c846f05321714923893f01d62b146e888148307007c027815b0082157400f8039009e056c05ac3910ad21af40b5870f02da05cc05a84c5050e051a05ac379016905ce2c887bf04520e2a0b5c5690f5208e45bc41678d7a09e41d782710206059c42182e9246644e4222935100f61d6a0b3c6bd072209a43cc8445043e4d443d686490eb5057e10c8391012a0da40af4163814a006402684cc82c3401c04a40418066293c5d68bd50d9e0104571415f81b612042ae415b84c200e2075c1bb146500e602780071792007c00384151736001ca9c916d007223c45e38ba714922b7471d80ea8203120417b404f820203dc0278100825f484c21e8113a7260a32080c155003e0404a9c88c30e02001c1ca8d692a4e351c26f849726de2cf2080c15502024b841ca4101800e04040a5893325c2144c6b48ac105ca351c6dc92e68203007c4618007082a30fc6ce83951ad203e456086cf09da208c41e87bb0dfa1f4c59e81010266247c68a84730a56026c000842f07f6044c1eb83e31ec23602089c6cf000e1ccc5da8f0f0c3e366c17586bd04ca15c41c8876b23f2) (ReplayFast.packedGroup 6 0x48c0209425024a340467d85c918dd04969e68007024e049464b81e91a6d049e0038d4d03d232ba092c401236243dc10687db0ac21eec2c9839d27110106003861f03560dfc00983590f6a20841a48c7117d632c46468c99190210040204123800e03ec2ad84db0cfe122424086790c3e036c09181ab06fe004c1ac87b510420d24585412388d2042c06d942516822cb458f8b191ab22c9a08cc0fb0232178450a855c823303ec17981c90b35042e9d380fb8216178410c80fb01f1042e10c800a81f7177c07d85570d9903ee2ac85df0a16002a078c56d0b3103be5478ff31469036ea7f94f4810f021c52440d3847a32a204fc6cf0d5a125c95440998436084c1b781e501b501de35c80f100ad00de00e800b22d60d1c0039409157500760058007003a00dc1a5916b194100de8b58015802a014c00a8007195200dc00e80771966001c0e581330cc6172c0514077800e007407c8015195200dc3678de90cc618ac65792ed0dae1d9c3bf8795000e072c0578c5e806f45ac01b8909002a001c8b58053195200dc65986130b96001c35c82a118bd014e003805b27d100de0038e6d196d00be6388475196900568b5802f0016001c07c801512720bf433f94d708c212344849190802b007401780990016001c24584ff006e0054069809f01de3e1c03b805324ea063c06191c91cc903be0c581891cca11ec81740d38016132406980ef079614541f440ef813e430c77e842921bd027e0058514802b002c245801d002a027c88540d3a6ce14541ea409f8092472407d809f0292034c7d0817b1e8d034e0bf81891e35027e7eb817f205d0056005848b003a0264069812b002a052404f8076802b002c245801d09920acc9b38ea700290266003834b18dd01de003902f1f0e46d437a8fd70302061201bc4711b4900be005802f001600dc00e84ff0396080c265905d029604cc28b8f8b1e9244f417893311bea0fdc7c34037803a002c00381af039603e449c82fd208a19fc24391c9295616dc265814b00ee04cc2878f7f1bea0f947c5401d800e29c4003801d14f21b448b58a7d0356002c53a80ef18b50076003800b14ea45ac53e84e70d52016c53b80ef003a15ac82a8a6d0a2a11c401b82890b9e29fc04c8a7a81df001c0858fbd14e203bc53f410b803a001c53e810b00b629e453b856b20aa29b430e8a5281df0074003800b14ea03bc53b810b14f215ac82a8a6d02a2294a085c0070c22294a077c0070c36294a056c6ad0a6e125c26e86cf26d20084144883d07ba478c0f180ef0fa6113c16a810b09b100760058007003a29dc05681c10a2e29f45378a7509e2046417e867f044a294c53e886f1b8e42a4091861d057229b4782848702c5048e13182ca823329bc53a84f114f6173c6e38a530c2e049c98586a5058629fa056c00b28dd0076005946f000e016c53e400b800e02b4005801d22d629f200ec00b015a00748b58a34803b45ac056800b02322b0400e8a8f03824084563830714ce005c0918125066e2a140f98ac4824b299c5658ac70d9e2b04309830704ea45843fa831b0256374c7fe839d205a2ad42268a848247002c05681c120422b1c309845106361dfc09193ad1595048e309833705fe1b5a08cc007015a002c00e8a8f038240841838123258e2a1436a8ac714ce185c44d819100324f6c2b781eb158a049419381f50e8241541d787a30232149402541f5815a002c5548a9d05ca0c5a0f5c56b0f3a132482a8ab5073a2a7417293c2824b002c0568f3f1509048e54286d5158e299c30b86af06b6113455a8199158a53ec91f9072803b002c056801d22d6299a00ec423001602b4091812f22d607ac563812515820bf404d84230746007433f8489253647c436d401d851a23dc00e8ef11bae0f946c387591dd1049617e809b0016108c0978113015a226c33f89392a264f6c7f784891b5a1e8c0188a85295616bc6f48323024a2b149678ddb0b6907ae091800b22d602b40f5823b002e3b4c2398c3511262b120f5c6550136002c056847303d62b046e9874683d7026c2398569015a002c30e8593150a0e7436a83c683d30c1c1d08712824707a4367861d001602b47fa812283d3002c0568141949e3ef45284123949e1ecc52194671481002e35f8007015a0d24005800514da4e4c4898a530c3a048c9638a710d5213ac0f489090575048e1a480ad000e29c405680070692002c53686bf03820014529861d0d4e244c9c984eb261607a40d58de90575002e05680070692289c02d81670d7e07048108a7b14a629ac30b86d500164b1c09184e314e5048e5358a5314f61afc0cc8a790356048c26d857305c9002e00380ad069221bc35f81c100b6059c0c8801927b607ac539800b0816365449d883b0b9a10ac0a086ec83d702b400383490d7e0704529902114f6185c5358a27036e3b1414a833714f1044e228898e81f3001c98080f8815b0d1c05640e9814e044a056c34b22d6072c0038c8b02662dcc0f580e91952132c3318c6f013607d448f80ad000107f611d8c34815b32dc36784cb18de07f4769886909920fec05641fd98be0c246378caf1ce6048464b41f5800e31bc068842718be32bc4238c9681d3001c0748c5f1212198c6598337195e07ce2e583e681d3001c33181f319660bf42cf844918de247c04d800101d22adc6378caf196e)) (q (ReplayFast.packedGroup 6 0x34c0b08cb700ee32bc1f38c5e82c3184c367831e82a7184c1614149847641ba0a2d4a9077635d20a0c05302c1048e613805b184100960128b348223137c4c540fb89be0082058c41b0a4502b623b84e50c260a22052c13d1605021605380a52a4e0212053c4f709d60d240038c72814b001c686406380c631741d7814520d20292042d43d0446136c02980850016164407d405984e2012a01cce45000e0f3200cc6d5030100365f1805b17d1000e29b86ad0d9e151c32a80030846185423a818d040e189c314829f23c620dc41e827f0aa613a41af878b0f7a0814711848b0032026c0e79013095a3f6402c877324a20034088829d06a9006621184331dfe0fbc0538e668007072405680390032000c05881230c2635f469281b71f7619648604123830e082c13f87e913b6050469940ad8032000c05880450caa38540a988491456082c6c140398a6e1ab40e08019000602c432a85370072184c6be81b72a96077c86087d7086219643f493250a9d00e635a85370d9e023c01c820b156100660018149008a195429b86ad0db21b3c1a28f3d02c6184c93491e307ba09fc3f483590c42310c05680190d6a023c09140199bda32bc212801902c902b6367816324d21fa462186130a6e1ab41ee8621033a1e2c13f800325de02b40038c7a839314dc35681c18c16063631083dc82c7000c058847709ca058c162835b000e32920a0cc430159000e0a086b50292000c2b8847709ca057c30f928f22721c5c00381008283052405885470282104c2fe8fc90c3e1a64350849d031a5124234815e828314dc0a987e9028105be0038ca882a7011436787d724d2552c6c040b18292011429b815306b6001c23b84e502c6057c2a7861f0fd21f5caa593270162325a0a9c4e508ee0b120a4c1490a6e1b3c23b84e5058a153c1ad87e924d2001c634414d89ca0a220a4d327008a19542a3835d09ca0b141ad800718dd011629b86cf041a01120a0c47709ca153a012c02b004a235c950412980864b8405040fd8baa0662075d2e10085028e26e825c81432a14003853e810f002c2f28042810b17c4072406b86b65152021c04309b6447c07c404383821ad40e0808514a2010c52480a3147e1864367881d0fea01ac18c80fd0d9102160e086bf00d6010c52480a3147e186436c8319028203f449e8a3c80d703e40518043149201ac0428a41096a1f1c3fb87c5147e186435f937102de1b3c075406b948603e435a916d25ca028c51f802d08e6010c52483a3010e291c2458db700d605345224087814628fc0218a49074603e430c86b522da45ac88f802d0b8e11cc7978a4b0ae2046c0438a4126e21a2431c40878292141425c848b0142021c82340fd8086292430c85c712a1028e51c8a3d0146293c07e8a510252291c0a989090059054e36a80431492186c0a5c6b31f7a171c1614129808629245118129005a172c1f380d1149504a65118073148a06dc3598cf910c614cc4198a4b1be226840a5927881fb1b3c0518a4f0086292451c80870c361b5c3bf800714760c1c18d89a1148645b488f802d09b614141458a4681d7171c0a040a3808602fc5244043a64e03e2016c1e9177e2b840e4800716e20c1c5d58043173e1374204802d01f9010e0e4819117562d6c0f48bbf008604ac3f58509011e50b45e986990b8e028c5e38e0102a22e3a021c1bb17a2001c5b88043068e087c52640438392010c5708b9f17562e045ad812901d62f32094c1e9177e04f484087cb0efe1f043c587c70ece02bc07ed327178d03ae32286b3163a0402021cbab173e07a45df8ae1027a42043e187e90f821f3487987c9092e13c45e986cf0d5a04a429b92d706ce310c41e8b8f2a9213642a883590c3e29341e1815303fe4cb40d4804306fe2dfc07580fd128106460c88a4c843f142482d421d800e52320cfc5a7033d007e6e6801e82530e84094421b800e524a10ac61d271906f606b81bc8427178480e4015802a00da08bcdcd022d08466e683728007191c00140bd804a02f2070c07d01c10836273865684171b4c50942078d9e23e2101c6150a8507d630e852a83e7183c9c441bd81b206f20f5c007269907a60c88a4d04320724285855a839306ec5e841af82664fda0c8c347000e2dc20c7c00728a1062e10887b682af185437e87bb0fee12a41d181568313171c01b4185800e513a0c0c617107905fe42092af29f504160828cd9000e0d2462b4105820a45aa0bdc81110d104162ee8b7a813338d459340739e7a02642ae817b020a030c49d80d100e61e82082c10502f62152082c55d1e7a04143b6417b81ae05ec2ae845d04a905ee06b825508ca39c20b1c62102bd0586003866281a7034c5f441278ac641ba092d00d01c9048e0038a78823b15cc2f883af0b1a131c4c3811c81f703ec26341198c2a33b2085c48b1b6103ee028811c80e70be403940418ba603ec020810b0232148a07dd33d01f5046624e838e81f7042c07d80db26ea1572020c5d30081011e7298ac48083002c08580470a0e0e3c02080fb0ad216542c9807521360ee47f581a923160bf404a81611c9d01d6a7b8594808f03ec2ad4041821603ec08c85d3008216542cd869f0d2e012451783608083174c08c810b01f6036c11d911d248a011ca7586790cfe187c2348481091201d484480a70ab6136ca858507000e) (q (ReplayFast.packedGroup 6 0x249c5274035806a03bc034807f008e2a3c562860f0da2020c0208ac708e647d4217408380d200d403f80ef008e2a3c5628ac1002e158c040c3a3065101fe03f8ac70082005c03f8ac700822b0451a8035151e01a4562895505522a7203fc03501de02040d9807f03264b3c0894081806a03bc5338a8f146a01a4562860f0da21b5c39f88230f763eb40ec8a9d02561274262839d08e607d203fc069006a1494293879f0ab900d6050808114ce00d4039807e806b0204533808304e228d40348ac5156a06dc78b87930e7a076401a808d26a1020e51a8069158a2a7403f8073156a06dc78b878f0f8a0404938407f80d22b143088acb01062b040208ded00fd020e0348ac50c221b4411e80b8810328d42a38069158a04ac2288c5d158204a4533818907cd01a609480e9047602042288069041d0206074823b146a04a436a808315820204563889b01ea2a3c07e9161011204ac07c82430482299c07787a3025a2aec00c809d0f7a0a3c71f8f94825b002c2c884c481fb03d45478081158e185409486d5103903d607a80698efe04a436a8081158e01a453340f584e2020c56083af01d208ec44d8089025603e425084c481d303a40418ac1022a0e7409486d501022b1c07a83af151e03bca1d40f581d204a436a8a9d08a203ec55440e981022b1c30b8a66811f11d430a81151da60e742e381b51cc6494a041c08301a22b2a041c07d01022b1c36786130af6225c51a808301d24c24934872b0efe205c42487f50112023c09c812d07ba1b7c0f88dd3073e494c9b0866708f211b42b382c7238103a62bd801680ff3c4c03f408381062a3c0408ac70db2184c2bd861f0bfa16cc1fd872b0fea005c5638ab50c2615ec6e985830d1e3744060408f8d5e01fa041c081158e1b3c30988230af6374c0ab40819bd203e203fc00714f901f6003807d011e01fc040834912a624bc07a890680fb001c047808300fa020402d813705fa05044a385e1042624e49ed80fd1b5a3b74846843701d105061a4808e826f023c1a488d881fb089404740f58c2e3b1204bc79501e9023e0478097223e141428580fd003a21ea07ed11f09b6142c07e801d10b503f607e87390f8a04f42588497003a220207ec07f00fa3d4a04bc08f119a03f45068097140a010450b8137135e182c368807f00fa3eb209bc8cd125203f4506808f012e28140208a170c1601fc041807d010225ec78b87910ece1eec4028161057a31442fb409781fa283404b892881fb2334494808f00fe01f4040897b25de1e443c987670f761cf41778f53140a26bc0208161142e045430b8c10812f01f40408dbb20360bba047c097011e03f44f18083026e43ac4e64137811e025c07e87df0f2a4bbc4bd40fd80fe03f409b801d110244ac3ef879525de21c209bc0fd003a221a07ed11f00fe01f428480fd133e25a497787930e7a3d4c45c40fda23e142407e87df0f2a4bbc07e87d90f8a257c24c93c7264e25ba07ec07f01061d84875899a812f023c03f808313aa26ec24d85210fbe04143ca92ee811f023c0a08163223e136c04b810513021b3c07e813712be14244b288710a6e4ffc456413780fe01f47d688ac81fb185c485409782c6025c03f807d01024bbc3c9873d1ea63b1430b88a6812f447c04b81950a1204da04bc163000e025c88f92ef0f221eec71180fd0a12079c00e887481fb4bbc3c586d502c601fc04089851d8a067407e86171239025e041808102ca4bbc3c88805012e269c7f689b2812f4bbc3c887bb1c461e5442888050f1e45840418081093a05ac50889970c1636ec2fb8097141105ae04180811fda25341f089c282cb020c04089fb13da4bbc9218fec82c745b450d89ef12ea058c003895282c701fc040830b06b60d5c3ca88510dc227220a0c8cd011e287c367807f00fa24a40a086d7107a3eb439f87690f7a26bc0ec81611401050649486170c22187450b8a0d1322264a047c07f00fa0504047897b25de1e443c987670f761cf44668f5303b226bc095902d125205861ce808300fa02041778a05042a0ebc4c9408f82ca0634047816302ca05ac0c6808f00fe01f404092ef0f221e4c3b3873d05de06bc447826110d9023e0b586b300fe01f4047816125de1e4c39e8f53000e24d20b0c6b3011e01fc03e8160831b05ac359807f00fa0d1c0c6808f03224bbc0b0c95f027a3d4c8b78160832301fc03e80810f221e4c3b3873d05de3d4c4d285b911c1063603e808110e24bbc3c8876705de21842dc888e82d71acc456807d01024bbc3c8876705de23042dc88a082cb229c03f81650fd6219c4858eeb035d059603f807d02d607640b2873882d704f448841658f8a01fc03e81d90e6a1e2c977816082c70074438416192be04444b2414193ea246445e911f09b61acc0a0816100fe01f40ca813d1ea64eac39c41618fd604da0a0c23d13d616e44764137803a222a080c4db223e0b9203bc369115d00a688c8028803b0d1c003813716c2001c09b807702ea00742e3916d032204045b5932716da2d9c3098477223e1b1c36a82c3029a05aa09bc07702ea177400e410180ee05d400e85dd02ea01dc003801d223e14140a081370d8e2d9c8b69327092e49b40c88b6d19061f143098b6f02021cac3228b74828317745b24077869605d40e5813301f200742ed80070bae053c65485c70282) (ReplayFast.packedGroup 6 0x30bc11e861b192e0c1c5db8909017237bc35792ed103a1fdc8b0831b025602b46f48d82815b158c84c9109073a2d1204fc069013e36140568069185e325c48480b9176e24e40be861f1b06040c66940ad80d201046bc8c2f1a0e242405c81511ab5027e00680b9015a03bc1a4804115fe323c5ef809f18c902b6077800d01721a9c3678041015a0d240d58c8f17be324c27e83ec815b05f4074408d8bc2023204fc4fd010f1b3c30e84710c4a06fc9854069813e447c034850b003a021c559409f813e447c034850b1541027e88f80690a16141406e80690caa03e424b911f09b6142c367801d145a042452e406980d24b849938bb280d303d4075810700d202e404f8d2122da02b469a409f80d202e4367911f09b60e141d28101013e4b8456c409f80d202e4367911f09b604f404f9370820345b464a409f8c36447c26d813d00d202e418387130afa027c60e40f5a5c22ec2062c34915fd02960528c78817f02fc82440a799de33ac3108ce68143065c087408d8ad616541208089a05204d410940658d72019404492e1177a15348b6802c81130e940068d9101c613c4673840f00df08f46224065801a35340ca86b91f7a171c12c81531a964e745ce405f848604da02cc60527e634a2026cd9d16864124204404b87e60312013c23d19c10036068800d00ca0284003804d121215b40d580270b1e017c0258c5c804f009c02c404d80ca0034068804d12121ae402c812518ba045c120811b0972533a02cc1ab00bd013648480a1001a0194068804d004e06ac04640518d7e06ec044807e804f04943f18027075e0162026c0d1001a019435c870f009a317402881470272018e25c8062809b462c068800d00ca1ae4050806f048a0ecc0264065800e019448480a113be021460381ab014e3912032c0a1001a039417686b90ad6193432580070731003600380a100b6237432293290c7630ec30f8065001a27cc34081ab052a2c4c34180f4801b1afc1a4800c80cb0284003805b199e1ae4032833702020b3c0cb4101835630ec09d406580a601942ed819680cb001c02d86b90b8e02846678065020204ee3948e450d5607ac1618c9a8203034461d40658d7e179c00386b90142079410c8013050201ec032810102760014a93827d001e02547278feb035104ee35c810d12ee10ec599825a821b079435c84850a8104061cc84208143034448480a111b903d60428e44814301cc05088c300b606ac0868c3b02021494a9d837101ea003c0e24101893a34e44e38e4481eb0dc405085251dea0ddc2ce85af050a065a050c0a100e61afc286810101ea0d9405085c7011b001c02fc085011a1b543688259088e017a080c90901ea1afc00385d71bb2040202bc6b900ad03d603980a11c0a028407a813b035503d605080f5027715ac769864d08263b4c2b588110c9903d605080071b8e2424046c08d06923972046c08d014f1a0c35286a90d56087462980f517b9005600e80148143028416b8141014305e409d8591205a41a40d180a106e22a9a050c591205a242424e8073014e0dfc32f905f04fa452c9c28f11014104ee03989090422122c0bc849d02ae0e340ad813b205a069429193670565056e24e870f01423884967415782f2132424f815702f2497c120813b072640da0abd3d5093a502c92582090dca54ea09dc179075a242492f88b70386034425e83af0276164426d81ab180e4b3c48b8ef51c0616ea0a0c6bf00e6145209cc051281504de70780e481ef24241208213127204d46a986cf1832353430886d70f2a03dc6ee8c7e80fb01f48e0412d80fa4662094c117008217841088514823b1e2c3ea81b702da38b2089c13d0b5a0c6a080ce3d0e95025e04b92ba81fb186c144889927a64d841e987ce816f001c0cb8b2f016e11c437f40698db245b403440f981721acc8788069003a4c9c557406981f204042bd806901fa03ae00e80ea81fb02e4359854d0c26172c87880fd044e30aa080c0f91a6a30b41d2911f065e3ff426d87f90f9226e459540fd81721acc2a690f11aa903e600e80f925c2291207cc7eb017103d630883091c9103be003941c81d3001c1a48b6881bb2a541a38c7481732ee405c92e11b1102e60039412802b00541a48016816334546b48d811b3a552c3ee9234814f3da437640a1a31602c2046c1ab014e3912044c6a9000e0d245a48c550c2e21fc7224083860215e203fc15b000e2d9a021c01d008501a66988b97000e016c9708d36808f007400b40359b4201cc6c6401780fe011c31880351576020c5478069158a1b4400b8ac700fe011c0da839d0a2a41a2040c3990835011e01a8abb002e2b1c0418a8f00d22b1430786d1008e208c3dd80ef1f29005e0468ac100fe00d40348ac5002e020428a903720d204ac1ce9299011102060348083008e01a4562808d1582158c0418a8f002e020404180ee811b28d45338083151e00d455d8069158a1b4413793d8810701fc041808d04ce2b02046c069158a183409486d1146a208c36b87670efe1e540578a668107020c0348ac50da22b1c6f6860b011a2b0405092531e5e03744b340a19ba602365638069158a182c03f86d118ba1b5c095877f011208ec13c408380fe00d40418ac11212299c0348ac51ba64eea041c515023901fe0348ac514ce184422886d10dae1dfc044823b002e)))) (q (q (ReplayFast.packedGroup 6 0x7da029c6cf018217b41ee4035872a4e9c316401b967a35a467086d9003600d400281b7061230fc0298d47027a137c08881130f821f2c3c5873f02e238b2029c01b1b1a549c00f401b8036338436a8c3f00be367402981810fba35a4aa58005093a3f249678d9b0366260a00dc007167a33846b4801b167a33846a3813d00be15dc36a806100b630fa030cd4700e61c54010405b9a2a026c6ce8005036e076439d87bb0231006e654805f00b63634a93801a80bf0b3c5e440519ad236746a38da10d9e09d43e280510221016e6ce8d1500b618c436a92350f7a2c1461f405b8daa02c2029cb3d187e36746a38547027a338400c87c91c19014659e812b026604f456081591a8d01166578ce706b6369a01cc46700f500de890850b0a8e00dc890850b0bba010a014c0730009008e58486b1164d007e0298046802b048c2808c37042e3132006c029003e008c020800d09b6381408b8038801b1afc00f80290046178400a800d042200e6484802f808217844a7400d8052007c0288023001a00bc2f093db069200e40448cb0807300a4011801f126e00a40118051003e0d24017888d10621fb44108359042611a42f093db008240a410982fd06fe04d40ff8555193900be9bb823b069200bc446930b105218443bb87c317b60924573402f801a32045f58b0b0c220f22011c023010a0144017800d008a00e41a48beb28464c2a01cc61100710116017800d27f60d245f29459195900be0068962804700a400f8f730ad600bc02280e50046175c2b5817a8047090402f80230bae002a022c01f00522bf4028800d008a016c1a48cb519022fac58586170791016e27b9394808b00a4028801f1cf6011435386c510521f0c1a489d118fa26e409e839d08aa00ee01d8004808b1a9c367834928b22f6c573813d008a115400240459ee63f2425284a3175100be1a4804500a2007c014802f09b613f4702811718ce122c066847303b606c2017c02f00520034022856b00a2007c02d8c8117d6185c1da839d17ad016e44688312616185c5ed8be107022f72017c029003e2bf401480510916135498584d5001a2fac6518c71005e076c585809b1b6200e2022c0290ad6014400f83491cee2f5c00694b10d8a20a43e18349073a011463e89b9160d01161a48c9f001a32d41d7804480a3007c01486bf0b8e00fc2e786c30356395c70f80150476090c120839d0c660d2402d8051193d016e1a4802313a231f441a871280a3003465a805115fa31f402d81990009016e990924907f61f047ea90f30ce501460068cb5008b2f9c6368087160d007e0098045001a086c3538043003e06ac362882f104e1bf4879935500a200b4305945f20e6097c23b835905d602540c24051808a1afc006821b0d4e06ac362882721e600a402081850ad24ddc2e993d923161c3c03a8031045201fc2e082ae803f0114014801f0b9e0142022c6bf09d601fa00fc6bf001a086c35380430d8a20a43eb8045031e01fc00f81e7000a02dca938184803f1afc03f8029003e014605a81ba803f1bfc014804302f2003410d86a700c2187c1048fd5003e08ac1fd95050b22022c9a98004808b1afc006821b0d4e1b144188045030a0e0403f40458d7e003410d86a70d8a20a43e180290086010410c807f28ce1bfc028803b073a48b2014c05b02ce00a4a93808500d20d2402d800d0d7e32ac64d8c870a6e01140a7807116d900a602d895d069200a402d8069001a2f8c6558c79014a2db404182fd013e06ac4d480ec813f104c067852703f607b2041c05b0d7e027c30b815480e30bf4006805b19561a9c4a4807106b2020c1bf81ed03fe066c24980d912e501c635388451f3a171c9c5402980b600340028071015a381401493cb06922c0c63c80c918b102b6034821900b601c44ae93a7017101c6034805b015a1a4c03880b9801a016c35f834917c632ac0a78617013d02b6006805b000a0d245818cab18b2321c64d820b018e26a204fc6bf26160d242e7814e80d3016c034807189d60d2464340698692016c0cb800d0d7e2f8c6348cab0c3a1b3c3538e450b9e06ac6f481548053016c986401f833e390a00dc347002d0016003809f005202e403480051bde007c6c085cb0036184c617823d11320c7c1ce812b098e01c46ad84db1af2534c07e4029800a01a400f8d81013e172c0028069185e007c6c08b2d01a2360c1f38cd280370014034801f1b022cb469b809f0c26172c1d2801b047a30ba00fc069000a2edc0028069008e01a4002801f1a0e027c6178617192e2cb42eb82111a6e04f46f08307103a45844ac831a803f00140348c2f165a027c32a84230136007c6bc84751bc2122c312839d0bae334c61784c9025e00a46c182951db1007e0348005185e01a4002801f1a6e01c6a938046803f01a40028b2d013e04f408c83a10f721f147084005813e4efc30b8005001a02e435386cf101620a499d84f72829001600680b9013e001435386cf0b9e0d246478bdf09fa5162002c0c501ba003405c809f06922f7c002834b14e6007c5b440058c2e173c367800518ca08ec4058473013a205ca2f8665051e01c4649409f80d2027c0568d8500b635fa056c09f00d202b40748d8100d2325c1838b2d1a6e04f41d28bb705fa167c6c19383185d02b605680e9813e037602d8c90815b027c0348d8100d2) (q (ReplayFast.packedGroup 6 0x1e5400392bb02d20a3c3f28f128177186c30b801b0082061202ac0d70186072a027c6b9261e24ec375847d107501260188043053600fe06f81128063075c0e4400f8ac641bc79785cb017d002e2e3800f2a4e002a007c00f09160ec421a80bb0036059c38d85cb08d23b2c09b89c509ca016c09b816d0a5a1b4c391402581d643ac09b400f8b8e079c007805500920efa007c00f03ce11a41ce8ecb138a00940208030804b079c76589c5001e11a41ce80250063006c59a8ead0f5e28a402d800302f207aa012c909009e51d4003837503ce24e4230848c802b0644099400f83ce3b2c4e2843512120ebc00d8a290006158c3068157075200fc2e3839d2052441c0078031293e1a6c0a493d6801f079c2e39029086a28a4883848708fe25cc17e83af0036000c306890902ae120c003907508d20e740078015028600940f684db06b202f40b783050036158c306906f1e7e009a00ac5151abe3b3400a41f1819603b20f5c5630da641bc411819b0f7607ca0f3c90903d6006c07a86cf073a022c050861b03ce10d451481270005079e234839d03cd07ae234839d075e079e0f586cf03cd07ae48480f483d3189407741e7813e022c312811282bf13940af4107820e010a0a8c061098103660a880cf0a5a03620efc3a30c49072e3da953a8393549c02341c780c2016a0e2c1af0375020635c86e700b6193c04041c387321d4a0e0c519094d06fe28c81c6800b149400241bb8a4e00120d8c529000906be209800481ef4c9c07b41ad8daa0b020d5c6550bcd069608a839d1c25068e05c831a833f033407e835b016d05fe184817e81730c2418380b8833b022c14a80a8833708f40924199880201420cbc041076d00d604480f5015209fc03f400d801a00d20c9c00d1e55006e006801a8047003401140a7801a029a00ac00d002906460068e2e81ef003407b4027801a009a026c00d0099063e006833081bf003406f4017801a005a0a2c00d0289034e00680d28133003404c415d801a057206ac00d01a905a6006816881970034065418d801a53a2019c00d006506260068e50830b00349884183801a392a0bec00d06b905ee0068c1282f300344654177801a386a0b8c00d134505be0068c3c82db00341ca416b801a1c020b3c00d29410596006872c82c700343164161801a1142073c00d01cd056e006817682b30034a534157801a51aa0aac00d2805054e006942482a300349f5414f801a23220a3c00d1249050600689f0827700344d84139801a34aa09bc00d1ae104d60068ccc826700346b0412f801a33ea094c00d18dd04960068c0a82470034680411b801a347208bc00d1a1d044e0068ae28223003458c410f801a2cda084c00d168504060068af681fb003463f40f9801a2f0207ac00d17a903ce0068c1881e3003462440ef801a30da076c00d189903ae0068d9281d3003465040e5801a36a2071c00d1a3d03760068cee81b300346ba40cf801a365a066c00d1aa503260068cbc818b00345fc40c1801a33aa05cc00d18bd02de0068cc4816b00345f440b1801a32ca056c00d162102a60068b82814b00345a3409f801a2e4204bc00d184d022e0068b5c811300345b94085801a2c9a039c00d161101be0068ba080cb003458f4045801a353a00cc00d1355000e0068007195e000c673862b00362d0400c8da7118a00146b7800d0032369ca35881d106e1f1443c93171a99000e006800301c6339c18480191b4e001c657804500ca1abc5e79377127208ec30f81828007003400180411b2201bc0948bce80df003462280191b4e346c0a88d6e800700340238b4119ce00646d38da32a4e36440018d6e80cb003465783070032369c62294030e5645845e7831b047608f4493801a80330034673800d003224246d14019801a35bc5a0806f1b220194002954b0fba00646224065801a01cc00e801700de36440328b41141e31144848f611b460fec00c87bd179e2c1468d8c5d075e0d14a2b839280e700340038caf1ade1ac418486d500de36440328b411a9a038c0d69081092e10245e787c10f9208ec37b8c450ac20064a958da280df00345a08073000a011c67381b71ade549c6a680e30d7204443e0878b0eba1baa032c00d003601bc0068087010a006c032801f059e35bc3938ce52a4e3532032c00d19ce0214167800d00ca001436a8b41003636446d1819d0faa552c6b74065801a006c032886b01120d64a9d408986121b5490f8087801a18aa042c00d179d020e0068c49188a18846264075903a1f148b0937103fa4cca038c00d06fa006a023c00d008d01a61d580f080c31274002400d800e003202fd02d0009016e291800480a34b3c002403581aa268c09e83f501c5006e0288005167a00d4670801b00c23682028c05f00b6006c0348051187d01a66b48c3f167a017c6a3813d00b63384184801b1b42001c00f8ca91792086417e809509be04448c884090f824e9c3c58d1518260edc0548b2301360aac76f405f803e00d459e8ce10036368402f800500c3082c6b4405f967a30fc02d897708d2141c00d8da10d9e41a47b0839d086a189468a403580b6007c10c803480b7006c6c68ce11b4235a402d8005167a03cc105405b80b635a400d8d8d19c23684316827f02dd016e6c68d6902de338400d8da106b60f8413f8097109218ac147878d1286) (ReplayFast.packedGroup 6 0x4dc01080251ee60e7426f914f0f821f5401583fb081a06849a980e50d722374375855d0012011a015cfd50ad6181c171801901b604dc02283ab004a44146fb8ed3005608d40e0859c804b15ac0d7803b0c0e137c1ce828f229e1f043c581c5036638b406040218032036c09b804501d600840d78fd50c3e00ec1ce80a304620392010c01901b603ac09b852d0df601142b5850d00960e742c985990b4a00943f3854f08d20f4c0598021248a015a025c137229e00943e0402181b2436200cc61701e6184c00d80970116137c4ac815c80030064000944700f50066000804b00ca006403d805d02f2042c36a854700b6008423a88370f1620748b088230dfa1ae414f86610a7214d410288c30dce1bac07e861f06b219a495d81ad039a2c54107404b80f601740bc810b0daa151c000805b00420c24405881d0f8a1ae426e8497240207bc723936f073a006c2e386eb09920d640018f3f02010086097804b02ae008202ec05b12120004022849700f6151c37d810b0daa05e49b7810880b7042c00086d5121204e40918137012e48d43de81190109000603d810b0daa05e44848001024604dc91a92eb103a20dc3de876722c21e2c0428099012e3e541fd805b00360bbc057828f0642000a02dd2350f7a024c0e340018002126c03d852d021605e4484827b0212046c0884001821601ec2a386d502f22424000881d22c20204092810101e2039c0a3818f041e001c02e8091030e205c03085470daa122c2728661053e08040e785351d8a06b4028805b162a0c9425683fb0e22080c7e583d70369020608586d502f2242403d8547000220748b081870fd20204088811f041e04ac0e9815109b605f42aa411f82f2042c36a88370f160ac40ac8e2c810305e408586d5121201ec2a38001106e1e2c40e9161030e205c04d810908ea063c10782b1056e4aec33483592591000603080ab0216011c03d854702f224240c387e9000204440bd812b02a2136c245817d0aaa001c759811f0101000636a92eb0f7601840558547000204240bd812b00be0e740be843282f71b5436b873f03b205660d98050800301842a3818f1f2a00041fd8143024307740d8411b89ca11d41cb94290ea2000a03dc90902b2046c075802902160c2409b80f10212048403d8645000505660688159003a005c01180290006042ca93817b024a025c08080f3080206dc1d084df22cd05ee085800302fe11cc0bd8809100e1cfc3de833b03e60e84032417f8222048c09781b709be151478b41598216001c0ac80d1000605e407c811701de531c14a817f2592043c04d8959057a1d943b191610f161ffc1078e2d0bea064c0d9819882ff045c0688003021605e41ac94fb0f221d9c4ac8295057a026c087417b8006042c14a91030c3e23720acc0d10006006c08586b902b2045c07782950cee05fc404810f0ed20b420acc10b003e006c00180290046549c0ac817b0b960cb407983e700c9060608b817d03bd024e04780931609042e0c080c9018a2424060801d002e042c0828023026a549c239849b016e0e8425987c70f7607d4056410b8216032448480c1246a1ef40c080c5015a2c141fd84010462000a0c0c10b121200a406080c5020a03240c087bd015a2c141fd8119038e02da085c909018203243698029020a11d406286d10006042c96d81db2726009c6de410b815a00c448480c101921b4c014810508ea042a0c7c83d0f7a04ac03084c5073a05f421683fb00b505e6484817682931b5c3bf80070291014e308805282cf20748b0831b047606920b0c4590001055e097813d0221015602a80cc824f000c0ab8126829f006c11e81f082930c6c1838088827f09e457e870e82773c5c001407b8276242403d802c8277108c1848b1d004600a400d823d0d7251c40f2831b06b21dec3ba88050f1622ac1a88003051e070c190407b83ca1ae458e807b266d043601c810d12ed04c6591806b013b0a3c3f2408f9046023c3dd823b160a390404e40ff83d2045a06fc0ad027a02da034d18b00d1030e077847701e102f61fd82508177039423a80ce804b1f54879857101d604dc01283fb0c0208c430f836701c9024e200800280eb05ac07d813480e3008c014816b0ab6136c049807f00ea01c2049c16b004101f60d981ba80bb02d404d8128809303b430b80e4806300c40624039a5c2011a018c09b0191008e024803100460864970816080470124970803100ba00e409e88c30046021426f80ad0612053c09f813100521b4c484818501aa02ec027953b02220d6423983a124921d343e387c10f761e2c21684332a9e4aec1fe8389012606e4148829300f9017601c8055027a02b4367803101aa02ec36b87950186000c02e80bc818700c406a80bb0d9e1b5c3ca880b1092208c3fb800702d20d6c59186af051e25fc30f820900360e9411e81f90b0d015609e80a4807300c402480d50176015406686cf00ca00e4411876705d602dc06181d1057e035e11d823d124e006a061c03101aa02ec36786d70f2a209405ec00702d101560248039006204ec02a81e5085500e6018806502c20354095809506b202dc05e890900521ae4461837100ce06fc0db87910f764c3c02786e708d206f496d80ff025e063c01c81f51b9e0f6475740bd8062058405b83090daa02541ac80d50176033479f86d70006))) (q (ReplayFast.packedGroup 6 0x14005800d0006055405c8013073a0ebc007801a80270014006815502d61b5c3bf800300c2017c25f812b0a2a0c6c0a1823b024209e41fd801b12ce08f4041400b800a01840b58007001205dc245817d01561b5c010801d0efe002c05c8019073a017c00980790b2d006600c801f01da029404d8db11035007e367814d01320f1a00ec0e5026e0534075401981fe043a009c0090022006c00986cf003a0064014401d803603bc0c0810e80330024008801d00320534042401d829a025a00cc6cf00360e8c40d40138012039407180ed0176029411e809b0b961d1a008c00502ee2bf40b6400b813e002c07a808b0d9e202c42480f90226023c03f8a2b0005002e050800b013e091c05080f908ea06240d58ecf25b6414a005c09f022601fc07a80f90116081c367865d047d00260038009004e176c814863f000a004c80e8343090e099c00d8de90006158c31e82fd028a006430d816b003a08f405c831b003e04ac0f6818b164a488c80f81a900a201b40d380150022126c1ce800b1671009e002800904ce006400d861b006a03e2010c0e30246045c094827f019100260048de90bb60bf4013801b004200649c58029074608f4093402981c6048c0a68116804f001c01780088043058c06d815280330014076809701de1b3c01082670ba613949cc8019101500860778097004e03140108087145206bc06381008043008404b402781de025c0b18021840e187c546808a802f030c929400d835e071a004c08b01ea01fc04f80f9031a18740a640058012001406240098012001405440098012001405680b7001a005c34681350306102200bc005002e037c13a9161000e068a006c00512b2009a004c00d004600140048029016e04d436980fa801b001405b8009004601d4002c01700120014018802b000e003401d80a4801b011c00680090daa1b5c3bf8309000a00c4003802b0042067c0f888370636053c02e821900e1008600486d5000a00c441b878b00ce0104010803e80831b5400488370f164aec18486d70efe0014018831b047600fca7d823d0562000c00d81db02c2045201fc00901e603ec04b400d80121b540028031000e00ac41b878b1016212400b80cf01d21abc00640318046064a015c0010056013c00486d5107a1cf441b878b0faa011c0ba8005032a0504087849922fe1cbc0db806710ae14840f182cd1f5a114c070402b80121b540028029032a03ec09940218612553ca7d8020800b002436a86d70efe0c24002802b00aa03b407a80d7063500ae00286d5001220dc3c5880b10920c2401880f3000e067c79f802b000500c600380170062002401dc07306b600ea018c0090daa005c36b877f061204f418d80070062000c3108f13009500c600b83090daa002409e816700b500361ad806b164641cc02b40058d72000436a8009106e1e2c18486eb06b2553c00281b702023cfc0688002800b1b5400488370f16553c0d992bb0a8e07140028003001a05c424a94e315f23fea015c0cd026203f200bc007008a24240b580310476002405c801702d23bca00bc017008a00c41238de9000602e40188045002e091c11d8909001200ac814861f003a0c6c06a80550206037a015c031002e0b7400d401d82d608ba00bc007008a00ac109801d002e02349ec8e07073a24e431f80310006178407b82fd0476242400980b9005e062c220837f03f60d640dd803f01aa538c06f403f8636498ca864031808a24240049377003600c406680f30d9e08f401f80230bd602da01fc045006204e448480cd0d5a00240ca8537000e067c8f140318062512401f4031808a00ac00e801726ee006c1d282190082008c022855d0ab64e9c0cb92db09b6103c764803101590106022801d002e0bf404a821900360e940ad80410ab6008c26d84b50f821e2c3e387bb008a2424004855d274e11a42448481033608f403b842d01da02d406283fb00fa2092020c359121215742448481047a01dc0768097016a0314080853d08d500fe022937700360e94484816b001200fc06a823d03c100fe00493708057011448480f50d9e002401f8041004600aa01fc06f00fe125c022890901ea1b3c0048e2b007e3fea022c0c1008a013407586d5001220f43e48185210204da026c04d018203c401180450212007400b821900ca01743e0887f24e1019610c8045001201c202ec78b093206dc08e813a809b011406081370612137c026405b803601662788cde80af0274001404b8476034c493808880771abc36a883712fe1e2c30f86211646135c001402b81420522012c0e9118a043a010c1b3038a000a004c0090033001c0bc817702c6006430e802f013d0066003802f0115002601280190042002400d861b01e603b401584df012d00ae00d860d0006186c00d83a5012e453c3e0878b121e2c3435e828f164602d2012c0090036186c0624021921200660b680098012000c3088019121203b401080ef012e03cc08092d7000e032a00cc0090006184400c80f0804300240018611003201040784009803215ac06d8045026e125c01280090b3200ac024853d0042187c97188490fae14741fd88688043006406d8045026e009401580490a7a15ac30083fb00b2006406d8045026e00843ec87c5092e008c26f84b0805715ac00485990d7219143018ee70dd1002600c80db008a) (q (ReplayFast.packedGroup 4 0x497080030012002c5e1400980020034007861325c20014367800905362e9407d8194801f0004970932715ba00145cd813d00062f2c3678ba71c7603ea006c023000600140ca813d0985000e000890900064b84016400380024b840068005000638ec00786d516fa001c5bb400f8002052c006c00125c2000401b8adb000a04141848195223e136c5d2840900063cea005c29b0085001e30983a503aa0162002c00125c2041c0004003a64e000600280070002002c00186b90ad22bf409f827918ba01a46e6898705b2018c01e4003800e2424005815500061ae400d8563001a05942e583091c9203c2006c00d0036001c00080051212003c05f815b021a08f4003809701de139448480c3028e002c00186d102aa040485a8017209e08141008623059204b2007c00b0006006c83087f70da2001c48481551045003600386b9001637c40018909048e028438d85e7033a40ea005c0d1000d002601c8042800f00140e480070016005400580d902d6002400680cf01ca139423b80490e450036003800d0016002400780eb01de185c012400f8172126c06c814509ca003c0298003002611dc0588173002200ca009c4e502be02f4a14400f83e2030c0b7400d801600240608105026a037423b84e502be50a430f881f014d002e0b580070012) (ReplayFast.packedGroup 1 0x24b848b6802d00024b840018005001e184c0048477000e2e8c0a68b948013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37040 : (runProg 6 (evenMask 217) (s37040,get4 s37040 0) p37040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h36 h46 h64 h94 h96 h100 h107 h111 h115
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s37040 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,Z7364,(R u1 Z4 1)⟩,⟨Z762,Z4684,Z762,Z762⟩,⟨Z1879,(R Z5260 u86 86),Z1879,Z1879⟩,⟨(R (R Z2766 u118 118) u125 125),Z6755,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4015 u107 107),Z7654,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1015,(R Z4820 u93 93),Z1015,Z1015⟩,⟨Z2064,Z5472,Z2064,Z2064⟩,⟨(R u57 Z2938 57),Z6892,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4184 u20 20),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u96 Z1228 96),(R Z4959 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2261,(R Z5723 u107 107),Z2261,Z2261⟩,⟨Z3351,Z7029,Z3351,Z3351⟩⟩,⟨⟨(R u28 Z554 28),(R Z4419 u93 93),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1659,(R (R Z5112 u20 20) u93 93),Z1659,Z1659⟩,⟨(R Z2581 u58 58),Z5826,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3581,(R Z7155 u111 111),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3837,Z7455,(R u65 Z26 65)⟩,⟨(R u1 Z814 1),Z4732,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1923,(R (R Z5279 u86 86) u107 107),Z1923,Z1923⟩,⟨Z2827,Z6786,Z2827,Z2827⟩⟩,⟨⟨Z270,(R (R Z4051 u20 20) u78 78),Z7719,Z270⟩,⟨Z1049,(R Z4868 u107 107),Z1049,Z1049⟩,⟨(R u121 Z2119 121),Z5492,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),Z6912,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4240 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1344 28),(R Z5020 u78 78),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R Z2320 u46 46),(R Z5753 u107 107),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3422,Z7051,Z3422,Z3422⟩⟩,⟨⟨Z583,Z4560,Z583,Z583⟩,⟨(R u36 Z1723 36),(R Z5155 u20 20),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u115 Z2643 115),Z5862,(R u115 Z2643 115),(R u115 Z2643 115)⟩,⟨Z3612,Z7197,Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,Z7520,(R u1 Z44 1)⟩,⟨Z894,(R Z4758 u20 20),Z894,Z894⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5302 u86 86),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2859,(R Z6826 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z319 71),(R Z4099 u78 78),Z7804,(R u71 Z319 71)⟩,⟨Z1129,Z4892,Z1129,Z1129⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5544 u93 93),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u28 Z3081 28),Z6938,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z462,Z4342,Z462,Z462⟩,⟨(R Z1390 u92 92),(R Z5052 u78 78),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2423,Z5773,Z2423,Z2423⟩,⟨Z3469,Z7074,Z3469,Z3469⟩⟩,⟨⟨Z625,(R Z4600 u107 107),Z625,Z625⟩,⟨(R Z1764 u100 100),(R Z5176 u20 20),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u115 Z2663 115),Z6427,(R u115 Z2663 115),(R u115 Z2663 115)⟩,⟨Z3707,(R Z7262 u111 111),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3979 u20 20),(R Z7585 u111 111),(R u71 (R u65 Z125 65) 71)⟩,⟨Z948,(R Z4778 u86 86),Z948,Z948⟩,⟨(R u71 Z2013 71),(R Z5430 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2890,Z6870,Z2890,Z2890⟩⟩,⟨⟨(R u7 Z336 7),(R Z4151 u20 20),(R Z7843 u111 111),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R (R Z4918 u20 20) u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2245,(R Z5575 u93 93),Z2245,Z2245⟩,⟨(R Z3234 u64 64),Z6986,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z518,(R Z4384 u93 93),Z518,Z518⟩,⟨(R Z1574 u32 32),(R (R Z5088 u20 20) u93 93),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2507,(R Z5800 u107 107),Z2507,Z2507⟩,⟨Z3524,Z7112,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z710 7),Z4642,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1826 36),(R Z5215 u86 86),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2705,Z6731,Z2705,Z2705⟩,⟨Z3750,Z7295,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3809,(R Z7380 u111 111),(R u1 Z13 1)⟩,⟨Z780,Z4691,Z780,Z780⟩,⟨Z1897,(R Z5265 u86 86),Z1897,Z1897⟩,⟨(R Z2771 u125 125),Z6759,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4020,Z7674,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1020 u92 92),Z4852,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2076,(R Z5477 u107 107),Z2076,Z2076⟩,⟨(R u57 Z2942 57),Z6896,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z387,(R Z4196 u86 86),Z387,Z387⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z4964 u78 78),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2284,Z5732,Z2284,Z2284⟩,⟨Z3357,Z7038,Z3357,Z3357⟩⟩,⟨⟨(R u28 Z558 28),Z4524,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u1 Z1678 1),(R (R Z5139 u20 20) u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2586 u58 58),Z5837,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3587,(R Z7167 u111 111),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,Z7474,(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R (R Z4737 u78 78) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,(R (R Z5284 u86 86) u107 107),Z1931,Z1931⟩,⟨Z2834,Z6794,Z2834,Z2834⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4056 u78 78) u86 86),Z7728,(R (R Z297 u78 78) u86 86)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z4874 u107 107),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2136,Z5497,Z2136,Z2136⟩,⟨(R u57 Z3021 57),Z6920,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z436,(R Z4247 u86 86),Z436,Z436⟩,⟨(R u28 Z1349 28),(R Z5029 u78 78),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5758 u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3430,Z7056,Z3430,Z3430⟩⟩,⟨⟨(R Z593 u92 92),Z4580,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1743,(R (R Z5161 u20 20) u107 107),Z1743,Z1743⟩,⟨(R u115 Z2647 115),Z5872,(R u115 Z2647 115),(R u115 Z2647 115)⟩,⟨Z3645,Z7209,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,Z7542,(R u65 Z65 65)⟩,⟨(R Z913 u86 86),(R Z4762 u20 20),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u7 Z1981 7),(R Z5310 u86 86),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u115 Z2864 115),Z6857,(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4113 u78 78),(R Z7812 u111 111),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),Z4902,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2193,(R (R Z5553 u93 93) u107 107),Z2193,Z2193⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6951,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R Z488 u78 78),Z4348,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u28 (R u26 Z1398 26) 28),(R (R Z5058 u20 20) u86 86),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨Z2461,Z5778,Z2461,Z2461⟩,⟨Z3473,Z7078,Z3473,Z3473⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4611 u107 107),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u36 Z1770 36),(R Z5181 u20 20),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2677,Z6713,Z2677,Z2677⟩,⟨Z3713,Z7272,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3984 u86 86),Z7606,(R Z162 u20 20)⟩,⟨(R u115 Z958 115),(R Z4783 u86 86),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z2030,Z5458,Z2030,Z2030⟩,⟨(R Z2902 u64 64),Z6876,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4160 u20 20),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z4923 u78 78) u86 86) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2249,(R Z5583 u93 93),Z2249,Z2249⟩,⟨(R (R Z3259 u125 125) u128 128),Z7009,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z531,(R Z4391 u93 93),Z531,Z531⟩,⟨(R u96 Z1584 96),(R Z5094 u20 20),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 (R u115 Z2535 115) 121),(R Z5805 u107 107),(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,⟨Z3534,Z7138,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z719 7),Z4648,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1830 36),(R Z5220 u86 86),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2719,Z6735,Z2719,Z2719⟩,⟨Z3759,Z7301,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,Z7386,(R u1 Z17 1)⟩,⟨(R u96 Z790 96),Z4719,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1903,(R Z5270 u86 86),Z1903,Z1903⟩,⟨(R u62 Z2781 62),Z6766,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z262,Z4028,(R Z7682 u111 111),Z262⟩,⟨Z1025,Z4858,Z1025,Z1025⟩,⟨(R Z2081 u100 100),Z5482,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2946 57),Z6900,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4215 u86 86),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1276 121),(R (R Z4977 u78 78) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2291 u107 107),Z5739,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3382,Z7042,Z3382,Z3382⟩⟩,⟨⟨(R u28 Z565 28),Z4544,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u65 Z1695 65),(R Z5146 u20 20),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2602,Z5848,Z2602,Z2602⟩,⟨Z3594,Z7176,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,(R Z7480 u111 111),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R Z4745 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1949 u46 46),(R Z5292 u86 86),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2851 u51 51),(R Z6803 u111 111),(R Z2851 u51 51),(R Z2851 u51 51)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4082 u78 78),Z7782,(R u7 Z305 7)⟩,⟨Z1082,Z4879,Z1082,Z1082⟩,⟨(R (R Z2159 u46 46) u58 58),Z5505,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),Z6926,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4316 u93 93),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1379,(R Z5036 u78 78),Z1379,Z1379⟩,⟨Z2404,Z5762,Z2404,Z2404⟩,⟨Z3446,Z7062,Z3446,Z3446⟩⟩,⟨⟨(R Z598 u92 92),Z4584,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1756,(R Z5165 u20 20),Z1756,Z1756⟩,⟨(R u115 Z2655 115),Z6083,(R u115 Z2655 115),(R u115 Z2655 115)⟩,⟨Z3663,Z7227,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R Z7558 u111 111),(R u65 Z69 65)⟩,⟨Z917,(R Z4767 u20 20),Z917,Z917⟩,⟨(R u7 Z1990 7),(R Z5421 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u115 Z2869 115),Z6861,(R u115 Z2869 115),(R u115 Z2869 115)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4118 u78 78),Z7819,(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z4907 u20 20) u78 78) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2204,(R Z5562 u93 93),Z2204,Z2204⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6963,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4358,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1469 u30 30),(R (R (R Z5064 u20 20) u86 86) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5787,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3501,Z7088,Z3501,Z3501⟩⟩,⟨⟨Z657,(R Z4618 u107 107),Z657,Z657⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5190 u20 20),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2688 u20 20) u51 51),Z6717,(R (R Z2688 u20 20) u51 51),(R (R Z2688 u20 20) u51 51)⟩,⟨Z3719,Z7279,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z188,(R Z3995 u93 93),Z7619,Z188⟩,⟨Z999,(R Z4804 u107 107),Z999,Z999⟩,⟨(R u36 Z2041 36),Z5463,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2911,(R Z6882 u111 111),Z2911,Z2911⟩⟩,⟨⟨(R u7 Z344 7),(R Z4166 u20 20),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1205 u20 20),(R (R Z4930 u78 78) u86 86),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u36 Z2253 36),(R Z5708 u107 107),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3318,Z7014,Z3318,Z3318⟩⟩,⟨⟨(R Z544 u107 107),(R Z4400 u93 93),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u96 Z1589 96),(R Z5099 u20 20),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u121 (R u115 Z2544 115) 121),(R Z5814 u107 107),(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,⟨Z3548,Z7145,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z725 7),Z4665,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1834 36),(R (R Z5228 u86 86) u93 93),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2740,Z6742,Z2740,Z2740⟩,⟨Z3775,(R Z7317 u111 111),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R Z7408 u111 111),(R u65 Z21 65)⟩,⟨(R u96 Z803 96),Z4724,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1919,(R Z5275 u86 86),Z1919,Z1919⟩,⟨(R u62 Z2789 62),(R Z6776 u111 111),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z266,Z4042,Z7706,Z266⟩,⟨Z1041,Z4864,Z1041,Z1041⟩,⟨(R u57 Z2089 57),Z5487,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),Z6905,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4227 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R Z5010 u78 78),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨Z2295,Z5747,Z2295,Z2295⟩,⟨Z3388,Z7047,Z3388,Z3388⟩⟩,⟨⟨Z576,(R Z4554 u107 107),Z576,Z576⟩,⟨(R u65 Z1703 65),(R Z5150 u20 20),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z5857,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3608,(R Z7185 u111 111),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,Z7508,(R u1 Z38 1)⟩,⟨Z859,(R (R Z4751 u20 20) u86 86),Z859,Z859⟩,⟨Z1963,(R Z5297 u86 86),Z1963,Z1963⟩,⟨Z2855,(R Z6815 u111 111),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z315 7),(R Z4091 u78 78),Z7798,(R u7 Z315 7)⟩,⟨Z1092,Z4886,Z1092,Z1092⟩,⟨Z2166,(R Z5538 u93 93),Z2166,Z2166⟩,⟨(R u121 (R u115 Z3055 115) 121),Z6932,(R u121 (R u115 Z3055 115) 121),(R u121 (R u115 Z3055 115) 121)⟩⟩,⟨⟨(R u26 Z457 26),(R Z4334 u107 107),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨Z1386,(R Z5041 u78 78),Z1386,Z1386⟩,⟨Z2408,Z5768,Z2408,Z2408⟩,⟨Z3454,Z7068,Z3454,Z3454⟩⟩,⟨⟨Z615,(R Z4594 u107 107),Z615,Z615⟩,⟨(R Z1760 u100 100),(R Z5171 u20 20),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u115 Z2659 115),Z6155,(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3674,(R Z7235 u111 111),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3974 u78 78),Z7569,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z942 u20 20) u51 51),(R Z4774 u86 86),(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨(R u7 Z1996 7),(R Z5425 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2881,(R Z6866 u111 111),Z2881,Z2881⟩⟩,⟨⟨(R u71 Z332 71),(R Z4131 u20 20),(R Z7827 u111 111),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R (R Z4913 u20 20) u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2212,(R Z5570 u93 93),Z2212,Z2212⟩,⟨Z3211,Z6977,Z3211,Z3211⟩⟩,⟨⟨Z503,Z4364,Z503,Z503⟩,⟨Z1553,(R (R Z5069 u20 20) u86 86),Z1553,Z1553⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),(R Z5793 u107 107),(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,⟨Z3517,(R Z7092 u111 111),Z3517,Z3517⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4628,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u36 Z1822 36),(R Z5211 u86 86),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u115 Z2697 115),Z6725,(R u115 Z2697 115),(R u115 Z2697 115)⟩,⟨Z3737,(R Z7284 u111 111),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4010,(R Z7627 u111 111),(R Z192 u100 100)⟩,⟨Z1006,Z4809,Z1006,Z1006⟩,⟨(R u36 Z2049 36),Z5467,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6887,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4179 u20 20),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u96 Z1217 96),(R (R Z4952 u78 78) u93 93),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u36 Z2257 36),Z5714,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3325,(R Z7024 u111 111),Z3325,Z3325⟩⟩,⟨⟨Z548,(R Z4414 u93 93),Z548,Z548⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R (R Z5106 u20 20) u93 93) u107 107),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u121 Z2551 121),Z5821,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3566,(R Z7149 u111 111),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z742 71),Z4670,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1838 36),(R (R Z5233 u86 86) u93 93),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2757,Z6747,Z2757,Z2757⟩,⟨Z3782,Z7334,Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3805,Z7371,(R u1 Z5 1)⟩,⟨Z771,Z4686,Z771,Z771⟩,⟨Z1888,(R Z5261 u86 86),Z1888,Z1888⟩,⟨(R (R Z2767 u118 118) u125 125),Z6756,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4016 u107 107),Z7662,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1017 u92 92),(R Z4822 u93 93),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2070,(R Z5473 u107 107),Z2070,Z2070⟩,⟨(R u57 Z2939 57),Z6893,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4186 u20 20),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1231 u86 86),(R Z4960 u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u36 Z2262 36),(R Z5724 u107 107),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3352,(R Z7031 u111 111),Z3352,Z3352⟩⟩,⟨⟨Z555,(R Z4420 u93 93),Z555,Z555⟩,⟨(R u1 Z1663 1),(R (R Z5113 u20 20) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2582 u58 58),Z5833,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3582,Z7158,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3840,Z7461,(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R (R Z4733 u20 20) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,(R (R Z5281 u86 86) u107 107),Z1924,Z1924⟩,⟨Z2828,Z6787,Z2828,Z2828⟩⟩,⟨⟨Z286,(R (R Z4052 u20 20) u78 78),(R Z7720 u111 111),Z286⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z4869 u107 107),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2126 121),Z5493,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6914 u111 111),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4244 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1346 28),(R (R Z5021 u78 78) u107 107),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z5754 u107 107),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3425,Z7052,Z3425,Z3425⟩⟩,⟨⟨Z585,Z4564,Z585,Z585⟩,⟨(R u36 Z1724 36),(R Z5156 u20 20),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u115 Z2644 115),Z5869,(R u115 Z2644 115),(R u115 Z2644 115)⟩,⟨Z3613,(R Z7199 u111 111),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,Z7533,(R u65 Z62 65)⟩,⟨Z906,(R (R Z4759 u20 20) u107 107),Z906,Z906⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5307 u86 86),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2860,Z6833,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z320 71),(R Z4100 u78 78),Z7808,(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),Z4893,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2186 u122 122),(R Z5547 u93 93),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u28 Z3091 28),Z6939,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z470,Z4344,Z470,Z470⟩,⟨(R Z1391 u92 92),(R Z5054 u78 78),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2425,Z5775,Z2425,Z2425⟩,⟨Z3470,Z7075,Z3470,Z3470⟩⟩,⟨⟨Z638,(R Z4607 u107 107),Z638,Z638⟩,⟨Z1765,(R Z5177 u20 20),Z1765,Z1765⟩,⟨(R u115 Z2664 115),Z6471,(R u115 Z2664 115),(R u115 Z2664 115)⟩,⟨Z3708,Z7265,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3980 u20 20),Z7599,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u115 Z950 115),(R Z4780 u86 86),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u71 Z2016 71),Z5454,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2897,(R Z6871 u111 111),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z337 7),(R Z4152 u20 20),Z7844,(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R (R Z4919 u20 20) u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2246,(R Z5576 u93 93),Z2246,Z2246⟩,⟨(R Z3235 u64 64),Z6988,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z519,(R (R Z4386 u93 93) u107 107),Z519,Z519⟩,⟨(R Z1577 u32 32),(R Z5091 u20 20),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u57 Z2512 57),(R Z5801 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3527,Z7114,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z713 7),Z4643,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1827 36),(R Z5216 u86 86),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2707,Z6732,Z2707,Z2707⟩,⟨Z3754,Z7298,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3818,Z7383,(R u1 Z14 1)⟩,⟨(R Z782 u32 32),Z4712,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1899,(R Z5266 u86 86),Z1899,Z1899⟩,⟨(R u62 Z2774 62),Z6760,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4023,(R Z7675 u111 111),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1021 u92 92),Z4853,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z2077 u100 100),(R Z5479 u107 107),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2943 57),Z6897,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4199 u86 86) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R Z4965 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2287,Z5734,Z2287,Z2287⟩,⟨Z3373,Z7039,Z3373,Z3373⟩⟩,⟨⟨(R u28 Z560 28),Z4528,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1689 65),(R Z5141 u20 20),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2589,Z5840,Z2589,Z2589⟩,⟨Z3589,Z7168,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,Z7475,(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R (R Z4742 u78 78) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,(R Z5285 u86 86),Z1937,Z1937⟩,⟨Z2839,Z6795,Z2839,Z2839⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4064 u78 78),Z7770,(R (R Z298 u78 78) u86 86)⟩,⟨Z1077,(R Z4875 u107 107),Z1077,Z1077⟩,⟨Z2145,Z5498,Z2145,Z2145⟩,⟨(R u57 Z3022 57),Z6923,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z440,(R Z4248 u86 86),Z440,Z440⟩,⟨(R u28 Z1351 28),(R Z5033 u78 78),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z5759 u107 107),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3441,Z7059,Z3441,Z3441⟩⟩,⟨⟨(R Z595 u92 92),Z4581,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1744,(R (R Z5162 u20 20) u107 107),Z1744,Z1744⟩,⟨(R u115 Z2649 115),Z6007,(R u115 Z2649 115),(R u115 Z2649 115)⟩,⟨Z3647,(R Z7212 u111 111),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,Z7544,(R u65 Z66 65)⟩,⟨(R Z914 u90 90),(R Z4764 u20 20),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u7 Z1984 7),(R Z5311 u86 86),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2865,Z6858,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z325 71),(R Z4114 u78 78),Z7813,(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),Z4903,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2194,(R (R Z5556 u93 93) u107 107),Z2194,Z2194⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6953,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4354,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u28 (R u26 Z1410 26) 28),(R (R (R Z5059 u20 20) u86 86) u93 93),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨Z2463,Z5783,Z2463,Z2463⟩,⟨Z3489,Z7083,Z3489,Z3489⟩⟩,⟨⟨(R Z651 u93 93),(R Z4614 u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1776,(R Z5182 u20 20),Z1776,Z1776⟩,⟨(R u36 Z2678 36),Z6714,(R u36 Z2678 36),(R u36 Z2678 36)⟩,⟨Z3715,Z7273,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z179,Z3990,Z7612,Z179⟩,⟨(R u115 Z961 115),(R Z4799 u93 93),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z2033,Z5460,Z2033,Z2033⟩,⟨(R Z2903 u64 64),(R Z6878 u111 111),(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4162 u20 20),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,(R (R Z4926 u78 78) u86 86),Z1182,Z1182⟩,⟨(R u36 Z2250 36),(R Z5584 u93 93),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7010,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z540,(R Z4392 u93 93),Z540,Z540⟩,⟨(R u96 Z1585 96),(R Z5095 u20 20),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u121 Z2538 121),(R Z5806 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3545,Z7139,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z720 7),Z4651,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1831 36),(R Z5221 u86 86),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2729,Z6739,Z2729,Z2729⟩,⟨Z3760,Z7303,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R Z7389 u111 111),(R u1 Z18 1)⟩,⟨(R u96 Z794 96),Z4720,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1905,(R Z5271 u86 86),Z1905,Z1905⟩,⟨(R u62 Z2783 62),Z6767,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z263,Z4036,(R Z7685 u111 111),Z263⟩,⟨Z1028,(R Z4859 u107 107),Z1028,Z1028⟩,⟨(R Z2082 u100 100),Z5484,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2947 57),Z6901,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4216 u86 86),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1277 121),(R (R Z4978 u78 78) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2292 u100 100) u107 107),Z5740,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3384,Z7044,Z3384,Z3384⟩⟩,⟨⟨(R u28 Z566 28),Z4547,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u65 Z1698 65),(R Z5147 u20 20),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2607 u118 118) u122 122),Z5850,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3595,Z7180,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z7495,Z35⟩,⟨(R u65 Z851 65),(R Z4748 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1950 u46 46),(R Z5294 u86 86),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u115 Z2852 115),Z6810,(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4084 u78 78),Z7783,(R u7 Z306 7)⟩,⟨Z1083,Z4880,Z1083,Z1083⟩,⟨(R (R Z2161 u46 46) u58 58),Z5506,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3045 121),Z6927,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u26 Z452 26),Z4328,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1381,(R Z5038 u78 78),Z1381,Z1381⟩,⟨Z2405,Z5764,Z2405,Z2405⟩,⟨Z3447,Z7064,Z3447,Z3447⟩⟩,⟨⟨Z599,Z4587,Z599,Z599⟩,⟨Z1757,(R Z5166 u20 20),Z1757,Z1757⟩,⟨(R u115 Z2656 115),Z6095,(R u115 Z2656 115),(R u115 Z2656 115)⟩,⟨Z3665,Z7229,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3914,Z7559,(R u65 Z70 65)⟩,⟨(R Z938 u20 20),(R Z4769 u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1992 7),(R (R Z5422 u93 93) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2875,Z6863,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z329 71),(R Z4120 u78 78),Z7823,(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R (R Z4910 u20 20) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,(R Z5564 u93 93),Z2207,Z2207⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6965,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z493,Z4359,Z493,Z493⟩,⟨(R Z1470 u30 30),(R (R Z5065 u20 20) u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5788,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3503,Z7089,Z3503,Z3503⟩⟩,⟨⟨Z663,(R Z4620 u107 107),Z663,Z663⟩,⟨(R u36 Z1819 36),(R Z5191 u20 20),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u115 Z2693 115),Z6719,(R u115 Z2693 115),(R u115 Z2693 115)⟩,⟨Z3722,(R Z7280 u111 111),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3996 u93 93),(R Z7620 u111 111),(R Z189 u100 100)⟩,⟨Z1000,Z4805,Z1000,Z1000⟩,⟨(R u36 Z2042 36),(R Z5464 u107 107),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2914,Z6884,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z361 71),(R Z4168 u20 20),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z4931 u78 78) u86 86),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2254,Z5710,Z2254,Z2254⟩,⟨Z3319,Z7016,Z3319,Z3319⟩⟩,⟨⟨(R Z545 u107 107),(R Z4408 u93 93),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1598,(R Z5100 u20 20),Z1598,Z1598⟩,⟨(R u121 (R u115 Z2547 115) 121),(R Z5815 u107 107),(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,⟨Z3550,Z7146,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z733 71),Z4666,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1835 36),(R (R Z5229 u86 86) u93 93),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2741,Z6743,Z2741,Z2741⟩,⟨Z3776,Z7320,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,Z7417,(R u65 Z22 65)⟩,⟨(R u96 Z804 96),Z4727,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1920,(R Z5276 u86 86),Z1920,Z1920⟩,⟨(R u62 Z2790 62),Z6778,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z267,Z4044,Z7708,Z267⟩,⟨Z1044,Z4865,Z1044,Z1044⟩,⟨(R u57 Z2095 57),Z5488,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),Z6906,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4228 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R Z5014 u78 78),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨Z2310,Z5748,Z2310,Z2310⟩,⟨Z3390,Z7048,Z3390,Z3390⟩⟩,⟨⟨Z577,(R Z4555 u107 107),Z577,Z577⟩,⟨(R u65 Z1704 65),(R Z5151 u20 20),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2612 u118 118) u122 122),Z5858,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3609,Z7190,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,Z7510,(R u1 Z39 1)⟩,⟨Z864,(R Z4753 u20 20),Z864,Z864⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5299 u86 86),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u115 Z2856 115),Z6818,(R u115 Z2856 115),(R u115 Z2856 115)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4092 u78 78),Z7799,(R u7 Z316 7)⟩,⟨(R Z1098 u30 30),Z4887,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2171,(R Z5539 u93 93),Z2171,Z2171⟩,⟨(R u121 Z3057 121),Z6933,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z458,(R Z4336 u107 107),Z458,Z458⟩,⟨Z1387,(R Z5044 u78 78),Z1387,Z1387⟩,⟨Z2412,Z5770,Z2412,Z2412⟩,⟨Z3455,Z7069,Z3455,Z3455⟩⟩,⟨⟨Z620,(R Z4595 u107 107),Z620,Z620⟩,⟨(R Z1761 u100 100),(R Z5172 u20 20),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u115 Z2660 115),Z6271,(R u115 Z2660 115),(R u115 Z2660 115)⟩,⟨Z3675,Z7242,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3975 u78 78),Z7572,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z943 u51 51),(R (R Z4775 u86 86) u107 107),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u7 Z1997 7),(R Z5427 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2884,Z6867,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4136 u20 20) u93 93),Z7828,(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),(R (R Z4914 u20 20) u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2242,(R Z5571 u93 93),Z2242,Z2242⟩,⟨Z3231,Z6978,Z3231,Z3231⟩⟩,⟨⟨Z514,Z4366,Z514,Z514⟩,⟨Z1566,(R (R Z5070 u20 20) u86 86),Z1566,Z1566⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),(R Z5794 u107 107),(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,⟨Z3519,Z7101,Z3519,Z3519⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4635,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u36 Z1823 36),(R Z5212 u86 86),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u115 Z2699 115),Z6726,(R u115 Z2699 115),(R u115 Z2699 115)⟩,⟨Z3738,(R Z7287 u111 111),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z194,Z4011,Z7637,Z194⟩,⟨Z1008,Z4810,Z1008,Z1008⟩,⟨Z2054,Z5469,Z2054,Z2054⟩,⟨(R Z2927 u118 118),Z6888,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4181 u20 20),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 Z1225 96),(R Z4955 u78 78),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2258,Z5715,Z2258,Z2258⟩,⟨Z3326,Z7025,Z3326,Z3326⟩⟩,⟨⟨(R u28 Z549 28),(R Z4415 u93 93),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u96 Z1640 96),(R (R Z5108 u20 20) u93 93),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2560,Z5822,Z2560,Z2560⟩,⟨Z3568,Z7152,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z745 71),Z4671,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,(R (R Z5234 u86 86) u93 93),Z1871,Z1871⟩,⟨Z2758,Z6748,Z2758,Z2758⟩,⟨Z3783,Z7337,Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3806,Z7372,(R u1 Z6 1)⟩,⟨Z773,Z4687,Z773,Z773⟩,⟨Z1893,(R Z5262 u86 86),Z1893,Z1893⟩,⟨(R (R Z2769 u118 118) u125 125),Z6757,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4018,Z7667,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1018 u92 92),(R Z4824 u93 93),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2071,(R Z5474 u107 107),Z2071,Z2071⟩,⟨(R u57 Z2940 57),Z6894,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4188 u20 20),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,(R Z4962 u78 78),Z1235,Z1235⟩,⟨Z2280,Z5729,Z2280,Z2280⟩,⟨Z3353,Z7032,Z3353,Z3353⟩⟩,⟨⟨(R u28 Z556 28),Z4515,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u1 Z1666 1),(R (R Z5114 u20 20) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2584 u58 58),Z5835,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3583,Z7161,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,Z7462,(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R (R Z4734 u78 78) u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,(R (R Z5282 u86 86) u107 107),Z1925,Z1925⟩,⟨Z2829,Z6788,Z2829,Z2829⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4053 u78 78) u86 86),Z7721,(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1072 u86 86),(R Z4870 u107 107),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2128 121),Z5495,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,Z6918,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z430 65),(R Z4245 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1347 28),(R (R Z5022 u78 78) u107 107),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z5755 u107 107),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3427,Z7054,Z3427,Z3427⟩⟩,⟨⟨Z587,Z4567,Z587,Z587⟩,⟨(R u36 Z1726 36),(R (R Z5158 u20 20) u107 107),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u115 Z2645 115),Z5870,(R u115 Z2645 115),(R u115 Z2645 115)⟩,⟨Z3620,Z7203,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,Z7535,(R u65 Z63 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z4760 u20 20),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5308 u86 86),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u115 Z2862 115),Z6850,(R u115 Z2862 115),(R u115 Z2862 115)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4108 u78 78),(R Z7809 u111 111),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),Z4899,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5549 u93 93),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6940,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z481,Z4346,Z481,Z481⟩,⟨(R Z1392 u92 92),(R Z5055 u78 78),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2427,Z5776,Z2427,Z2427⟩,⟨Z3471,Z7076,Z3471,Z3471⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4608 u107 107),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u36 Z1766 36),(R Z5179 u20 20),(R u36 Z1766 36),(R u36 Z1766 36)⟩,⟨(R u115 Z2665 115),(R Z6691 u111 111),(R u115 Z2665 115),(R u115 Z2665 115)⟩,⟨Z3710,Z7266,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3982 u86 86),(R Z7602 u111 111),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u115 Z952 115),(R Z4781 u86 86),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨(R u71 Z2019 71),Z5456,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2899 u64 64),Z6874,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4154 u20 20) u107 107),(R Z7849 u111 111),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R (R Z4920 u20 20) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2247 36),(R Z5581 u93 93),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3255,Z6990,Z3255,Z3255⟩⟩,⟨⟨Z522,(R (R Z4387 u93 93) u107 107),Z522,Z522⟩,⟨(R Z1578 u32 32),(R Z5092 u20 20),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u57 Z2515 57),(R Z5803 u107 107),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3530,Z7122,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z714 7),Z4644,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1828 36),(R Z5218 u86 86),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2710,Z6733,Z2710,Z2710⟩,⟨Z3756,Z7299,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3822,Z7384,(R u1 Z15 1)⟩,⟨(R Z783 u32 32),Z4715,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1900,(R Z5267 u86 86),Z1900,Z1900⟩,⟨(R u62 Z2777 62),(R Z6761 u111 111),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z247,Z4024,Z7676,Z247⟩,⟨(R Z1022 u92 92),Z4856,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R Z2078 u100 100),(R Z5480 u107 107),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2944 57),(R Z6898 u111 111),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4200 u86 86) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1253 57),(R (R Z4972 u78 78) u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2289 u100 100) u107 107),Z5735,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3376,Z7040,Z3376,Z3376⟩⟩,⟨⟨(R u28 Z562 28),Z4532,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u65 Z1692 65),(R Z5142 u20 20),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2590,Z5841,Z2590,Z2590⟩,⟨Z3591,(R Z7170 u111 111),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R Z7476 u111 111),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R Z4743 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1945 u46 46),(R Z5289 u86 86),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2848 u51 51),Z6800,(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4067 u78 78) u93 93),Z7772,(R u7 Z302 7)⟩,⟨Z1079,Z4876,Z1079,Z1079⟩,⟨Z2151,Z5503,Z2151,Z2151⟩,⟨(R u57 Z3030 57),Z6924,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4252 u86 86),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1358,(R Z5034 u78 78),Z1358,Z1358⟩,⟨Z2402,(R Z5760 u107 107),Z2402,Z2402⟩,⟨Z3443,Z7060,Z3443,Z3443⟩⟩,⟨⟨(R Z596 u92 92),Z4582,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1746,(R (R Z5163 u20 20) u107 107),Z1746,Z1746⟩,⟨(R u115 Z2651 115),Z6031,(R u115 Z2651 115),(R u115 Z2651 115)⟩,⟨Z3649,Z7221,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,Z7550,(R u65 Z67 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4765 u20 20),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u7 Z1986 7),(R Z5312 u86 86),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2866,Z6859,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z326 71),(R Z4115 u78 78),Z7814,(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z4904 u20 20) u78 78) u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2196,(R (R Z5557 u93 93) u107 107),Z2196,Z2196⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6955,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R Z490 u90 90),Z4355,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R Z5062 u20 20) u86 86),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2472,Z5784,Z2472,Z2472⟩,⟨Z3498,Z7084,Z3498,Z3498⟩⟩,⟨⟨Z653,(R Z4615 u107 107),Z653,Z653⟩,⟨(R Z1791 u51 51),(R Z5187 u20 20),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u36 Z2680 36),Z6715,(R u36 Z2680 36),(R u36 Z2680 36)⟩,⟨Z3716,(R Z7275 u111 111),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z181,Z3991,(R Z7615 u111 111),Z181⟩,⟨Z964,Z4802,Z964,Z964⟩,⟨(R u36 Z2036 36),Z5461,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2904 u64 64),Z6879,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4163 u20 20),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z4927 u78 78) u86 86),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u36 Z2251 36),(R Z5585 u93 93),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7011,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4396 u93 93),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u96 Z1586 96),(R Z5096 u20 20),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u121 Z2541 121),(R Z5811 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3546,(R Z7142 u111 111),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z722 7),Z4659,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1832 36),(R (R Z5224 u86 86) u93 93),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2731,Z6740,Z2731,Z2731⟩,⟨Z3762,Z7314,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R Z7392 u111 111),(R u65 Z19 65)⟩,⟨(R u96 Z801 96),Z4722,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1911,(R Z5273 u86 86),Z1911,Z1911⟩,⟨(R u62 Z2786 62),Z6771,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z264,Z4040,Z7699,Z264⟩,⟨Z1032,Z4860,Z1032,Z1032⟩,⟨Z2083,Z5485,Z2083,Z2083⟩,⟨(R (R u57 Z2948 57) u58 58),Z6902,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4220 u86 86) u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5005 u78 78),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2293 u100 100) u107 107),Z5741,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3385,Z7045,Z3385,Z3385⟩⟩,⟨⟨Z573,Z4548,Z573,Z573⟩,⟨(R u65 Z1700 65),(R (R Z5148 u20 20) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2608 u118 118) u122 122),Z5851,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3596,Z7182,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R Z7498 u111 111),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),(R Z4749 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1951,(R Z5295 u86 86),Z1951,Z1951⟩,⟨Z2853,Z6812,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4086 u78 78) u107 107),(R Z7784 u111 111),(R u7 Z308 7)⟩,⟨Z1086,Z4881,Z1086,Z1086⟩,⟨(R (R Z2162 u46 46) u58 58),Z5507,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 (R u115 Z3046 115) 121),Z6928,(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨Z453,Z4331,Z453,Z453⟩,⟨Z1384,(R Z5039 u78 78),Z1384,Z1384⟩,⟨Z2406,Z5765,Z2406,Z2406⟩,⟨Z3451,(R Z7065 u111 111),Z3451,Z3451⟩⟩,⟨⟨Z605,(R Z4590 u107 107),Z605,Z605⟩,⟨Z1758,(R Z5169 u20 20),Z1758,Z1758⟩,⟨(R u115 Z2657 115),Z6115,(R u115 Z2657 115),(R u115 Z2657 115)⟩,⟨Z3666,Z7232,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3942,(R Z7561 u111 111),(R u65 Z71 65)⟩,⟨(R (R Z940 u20 20) u51 51),(R (R Z4770 u86 86) u93 93),(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨(R u7 Z1993 7),(R Z5423 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2878,Z6864,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4124 u20 20) u86 86),(R Z7824 u111 111),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R (R Z4911 u20 20) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2209,(R Z5565 u93 93),Z2209,Z2209⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6968 u111 111),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z496,Z4360,Z496,Z496⟩,⟨(R Z1472 u30 30),(R (R Z5066 u20 20) u86 86),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5789 u107 107),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3505,Z7090,Z3505,Z3505⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4623,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u36 Z1820 36),(R Z5192 u20 20),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u115 Z2694 115),Z6720,(R u115 Z2694 115),(R u115 Z2694 115)⟩,⟨Z3733,Z7281,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4007,Z7621,(R Z190 u100 100)⟩,⟨Z1002,Z4806,Z1002,Z1002⟩,⟨Z2044,Z5465,Z2044,Z2044⟩,⟨Z2923,Z6885,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z362 71),(R Z4176 u20 20),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 Z1213 96),(R (R Z4934 u78 78) u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2255,Z5711,Z2255,Z2255⟩,⟨Z3322,Z7022,Z3322,Z3322⟩⟩,⟨⟨Z546,(R Z4411 u93 93),Z546,Z546⟩,⟨(R Z1605 u93 93),(R Z5101 u20 20),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u121 (R u115 Z2548 115) 121),(R Z5816 u107 107),(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,⟨Z3563,Z7147,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z736 71),Z4667,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1836 36),(R (R Z5231 u86 86) u93 93),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2743,Z6744,Z2743,Z2743⟩,⟨Z3778,Z7326,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,Z7428,(R u65 Z23 65)⟩,⟨(R Z806 u78 78),Z4730,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1921,(R (R Z5277 u86 86) u107 107),Z1921,Z1921⟩,⟨(R u62 Z2792 62),Z6779,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z268,Z4046,Z7712,Z268⟩,⟨Z1046,Z4866,Z1046,Z1046⟩,⟨(R u121 Z2115 121),Z5490,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),Z6909,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4231 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,(R Z5015 u78 78),Z1341,Z1341⟩,⟨(R Z2316 u46 46),Z5750,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3413,Z7049,Z3413,Z3413⟩⟩,⟨⟨Z579,(R Z4556 u107 107),Z579,Z579⟩,⟨Z1712,(R Z5153 u20 20),Z1712,Z1712⟩,⟨(R u115 Z2640 115),Z5860,(R u115 Z2640 115),(R u115 Z2640 115)⟩,⟨Z3610,Z7195,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,Z7516,(R u1 Z40 1)⟩,⟨(R u26 Z882 26),(R (R Z4754 u20 20) u93 93),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1972 u110 110),(R Z5300 u86 86),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u115 Z2857 115),Z6822,(R u115 Z2857 115),(R u115 Z2857 115)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4095 u78 78),Z7801,(R u7 Z317 7)⟩,⟨(R Z1101 u30 30),Z4888,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2177,(R Z5540 u93 93),Z2177,Z2177⟩,⟨(R u121 (R u115 Z3059 115) 121),Z6934,(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨(R u26 Z459 26),Z4338,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1388 u92 92),(R Z5045 u78 78),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2413,Z5771,Z2413,Z2413⟩,⟨Z3456,Z7070,Z3456,Z3456⟩⟩,⟨⟨Z621,(R Z4596 u107 107),Z621,Z621⟩,⟨(R Z1762 u100 100),(R Z5174 u20 20),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u115 Z2661 115),Z6383,(R u115 Z2661 115),(R u115 Z2661 115)⟩,⟨Z3677,(R Z7245 u111 111),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3976 u78 78),(R Z7575 u111 111),(R u7 (R u1 Z101 1) 7)⟩,⟨Z945,(R Z4776 u86 86),Z945,Z945⟩,⟨(R u71 Z2007 71),(R Z5428 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2885,Z6868,Z2885,Z2885⟩⟩,⟨⟨Z334,(R Z4148 u20 20),(R Z7830 u111 111),Z334⟩,⟨(R u71 Z1165 71),(R (R Z4915 u20 20) u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2243,(R Z5573 u93 93),Z2243,Z2243⟩,⟨(R Z3232 u64 64),Z6980,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z515,Z4368,Z515,Z515⟩,⟨Z1568,(R (R Z5071 u20 20) u86 86),Z1568,Z1568⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),(R Z5796 u107 107),(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,⟨Z3521,Z7106,Z3521,Z3521⟩⟩,⟨⟨Z705,Z4636,Z705,Z705⟩,⟨(R u36 Z1824 36),(R (R Z5213 u86 86) u107 107),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u115 Z2701 115),(R Z6728 u111 111),(R u115 Z2701 115),(R u115 Z2701 115)⟩,⟨Z3739,Z7293,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4012,Z7639,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1009,Z4811,Z1009,Z1009⟩,⟨Z2058,Z5470,Z2058,Z2058⟩,⟨(R (R Z2928 u118 118) u128 128),Z6889,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4182 u20 20),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1226 96),(R Z4956 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u36 Z2259 36),(R Z5718 u107 107),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3335,Z7027,Z3335,Z3335⟩⟩,⟨⟨Z551,(R Z4416 u93 93),Z551,Z551⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z5109 u20 20) u93 93),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2567,Z5824,Z2567,Z2567⟩,⟨Z3569,Z7153,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z748 71),Z4672,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1873,(R Z5258 u86 86),Z1873,Z1873⟩,⟨Z2761,Z6749,Z2761,Z2761⟩,⟨Z3800,(R Z7340 u111 111),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3808,Z7377,(R u1 Z12 1)⟩,⟨(R Z779 u32 32),Z4688,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1895,(R Z5264 u86 86),Z1895,Z1895⟩,⟨(R (R Z2770 u118 118) u125 125),Z6758,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4019,Z7673,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1019,Z4849,Z1019,Z1019⟩,⟨Z2072,(R Z5475 u107 107),Z2072,Z2072⟩,⟨(R u57 Z2941 57),Z6895,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z386,(R Z4195 u86 86),Z386,Z386⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z4963 u78 78),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2281,Z5730,Z2281,Z2281⟩,⟨Z3355,Z7037,Z3355,Z3355⟩⟩,⟨⟨Z557,(R Z4520 u107 107),Z557,Z557⟩,⟨(R u1 Z1672 1),(R Z5138 u20 20),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2585 u58 58),Z5836,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3585,Z7163,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,Z7468,(R u65 Z29 65)⟩,⟨(R u1 Z830 1),(R Z4736 u78 78),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1928,(R (R Z5283 u86 86) u107 107),Z1928,Z1928⟩,⟨Z2833,(R Z6790 u111 111),Z2833,Z2833⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4055 u78 78) u86 86),Z7722,(R Z295 u78 78)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z4873 u107 107),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R Z2131 u107 107),Z5496,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3019 57),Z6919,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4246 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1348 28),(R (R Z5027 u78 78) u107 107),(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z5757 u107 107),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3428,Z7055,Z3428,Z3428⟩⟩,⟨⟨Z590,Z4575,Z590,Z590⟩,⟨Z1729,(R (R Z5159 u20 20) u107 107),Z1729,Z1729⟩,⟨(R u115 Z2646 115),Z5871,(R u115 Z2646 115),(R u115 Z2646 115)⟩,⟨Z3644,Z7204,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,Z7541,(R u65 Z64 65)⟩,⟨(R (R Z912 u86 86) u90 90),(R Z4761 u20 20),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1977,(R Z5309 u86 86),Z1977,Z1977⟩,⟨(R u115 Z2863 115),Z6856,(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4112 u78 78),Z7810,(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),Z4901,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5550 u93 93),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3105,Z6942,Z3105,Z3105⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4347,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u28 (R u26 Z1397 26) 28),(R Z5056 u78 78),(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨Z2454,Z5777,Z2454,Z2454⟩,⟨Z3472,Z7077,Z3472,Z3472⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4610 u107 107),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u36 Z1767 36),(R Z5180 u20 20),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2666,Z6695,Z2666,Z2666⟩,⟨Z3712,Z7267,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z141,(R Z3983 u86 86),Z7605,Z141⟩,⟨(R u115 Z956 115),(R Z4782 u86 86),(R u115 Z956 115),(R u115 Z956 115)⟩,⟨(R u71 Z2022 71),Z5457,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2900 u64 64),(R Z6875 u111 111),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4156 u20 20) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R (R Z4922 u78 78) u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2248,(R Z5582 u93 93),Z2248,Z2248⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7003,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z525,(R (R Z4388 u93 93) u107 107),Z525,Z525⟩,⟨Z1579,(R (R Z5093 u20 20) u107 107),Z1579,Z1579⟩,⟨(R u57 Z2516 57),(R Z5804 u107 107),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3531,Z7124,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z716 7),Z4646,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1829 36),(R Z5219 u86 86),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2718 u100 100),Z6734,(R Z2718 u100 100),(R Z2718 u100 100)⟩,⟨Z3758,Z7300,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R Z7385 u111 111),(R u1 Z16 1)⟩,⟨(R Z784 u32 32),Z4716,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1902,(R (R Z5268 u86 86) u107 107),Z1902,Z1902⟩,⟨(R u62 Z2780 62),Z6764,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z261,Z4027,(R Z7679 u111 111),Z261⟩,⟨Z1023,Z4857,Z1023,Z1023⟩,⟨(R Z2079 u100 100),Z5481,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2945 57),Z6899,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4212 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1254 57),(R (R Z4975 u78 78) u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2290 u100 100) u107 107),Z5736,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3378,Z7041,Z3378,Z3378⟩⟩,⟨⟨(R u28 Z563 28),Z4540,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u65 Z1694 65),(R Z5145 u20 20),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,Z5842,Z2596,Z2596⟩,⟨Z3593,Z7173,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3862,Z7479,(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z4744 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1948 u46 46),(R Z5290 u86 86),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2850 u51 51),Z6801,(R Z2850 u51 51),(R Z2850 u51 51)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4068 u78 78) u93 93),Z7776,(R u7 Z304 7)⟩,⟨Z1080,Z4877,Z1080,Z1080⟩,⟨(R (R Z2157 u46 46) u58 58),Z5504,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),Z6925,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z447,(R Z4315 u93 93),Z447,Z447⟩,⟨Z1378,(R Z5035 u78 78),Z1378,Z1378⟩,⟨Z2403,Z5761,Z2403,Z2403⟩,⟨Z3445,Z7061,Z3445,Z3445⟩⟩,⟨⟨(R Z597 u92 92),Z4583,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1755,(R (R Z5164 u20 20) u107 107),Z1755,Z1755⟩,⟨(R u115 Z2652 115),Z6047,(R u115 Z2652 115),(R u115 Z2652 115)⟩,⟨Z3651,(R Z7224 u111 111),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,Z7552,(R u65 Z68 65)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z4766 u20 20),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u7 Z1987 7),(R Z5420 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u115 Z2868 115),(R Z6860 u111 111),(R u115 Z2868 115),(R u115 Z2868 115)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4116 u78 78),Z7818,(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R (R Z4906 u20 20) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2198,(R Z5560 u93 93),Z2198,Z2198⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6957,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4356,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1461,(R (R Z5063 u20 20) u86 86),Z1461,Z1461⟩,⟨(R (R Z2475 u46 46) u64 64),Z5786,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3500,Z7086,Z3500,Z3500⟩⟩,⟨⟨Z654,(R Z4616 u107 107),Z654,Z654⟩,⟨(R u115 Z1803 115),(R Z5188 u20 20),(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R u36 Z2683 36),Z6716,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3718,Z7278,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z184,Z3992,Z7618,Z184⟩,⟨Z997,Z4803,Z997,Z997⟩,⟨Z2038,Z5462,Z2038,Z2038⟩,⟨Z2910,(R Z6881 u111 111),Z2910,Z2910⟩⟩,⟨⟨(R u7 Z343 7),(R Z4164 u20 20),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R (R Z4928 u78 78) u86 86) u107 107),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2252,(R Z5586 u93 93),Z2252,Z2252⟩,⟨(R (R Z3263 u111 111) u125 125),Z7012,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4399 u93 93),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u96 Z1588 96),(R Z5098 u20 20),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u121 Z2542 121),(R Z5812 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3547,Z7143,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z723 7),Z4663,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1833 36),(R (R Z5227 u86 86) u93 93),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2735,Z6741,Z2735,Z2735⟩,⟨Z3763,Z7316,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,Z7405,(R u65 Z20 65)⟩,⟨Z802,Z4723,Z802,Z802⟩,⟨Z1914,(R Z5274 u86 86),Z1914,Z1914⟩,⟨(R u62 Z2787 62),Z6773,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z265,Z4041,Z7705,Z265⟩,⟨Z1038,Z4862,Z1038,Z1038⟩,⟨(R u57 Z2086 57),Z5486,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),Z6903,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4224 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 (R u26 Z1291 26) 28),(R Z5006 u78 78),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨(R Z2294 u100 100),Z5742,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3386,Z7046,Z3386,Z3386⟩⟩,⟨⟨Z574,Z4551,Z574,Z574⟩,⟨(R u65 Z1701 65),(R Z5149 u20 20),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2610 u122 122),Z5852,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3606,Z7183,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,Z7506,(R u1 Z37 1)⟩,⟨(R u65 Z856 65),(R Z4750 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1954,(R Z5296 u86 86),Z1954,Z1954⟩,⟨Z2854,Z6814,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4088 u78 78) u107 107),(R Z7788 u111 111),(R u7 Z314 7)⟩,⟨Z1088,Z4882,Z1088,Z1088⟩,⟨Z2164,Z5508,Z2164,Z2164⟩,⟨(R u121 Z3048 121),(R Z6929 u111 111),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u26 Z456 26),Z4332,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1385,(R Z5040 u78 78),Z1385,Z1385⟩,⟨Z2407,Z5766,Z2407,Z2407⟩,⟨Z3452,Z7066,Z3452,Z3452⟩⟩,⟨⟨Z609,(R Z4592 u107 107),Z609,Z609⟩,⟨(R Z1759 u100 100),(R Z5170 u20 20),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u115 Z2658 115),Z6151,(R u115 Z2658 115),(R u115 Z2658 115)⟩,⟨Z3670,Z7233,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3973 u78 78),Z7563,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z941 u20 20) u51 51),(R Z4773 u86 86),(R (R Z941 u20 20) u51 51),(R (R Z941 u20 20) u51 51)⟩,⟨(R u7 Z1995 7),(R Z5424 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2879,Z6865,Z2879,Z2879⟩⟩,⟨⟨(R u71 Z331 71),(R Z4130 u20 20),Z7825,(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z4912 u20 20) u78 78) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2210,(R Z5566 u93 93),Z2210,Z2210⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6976,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z499,Z4362,Z499,Z499⟩,⟨Z1473,(R (R Z5067 u20 20) u86 86),Z1473,Z1473⟩,⟨Z2498,(R Z5790 u107 107),Z2498,Z2498⟩,⟨Z3506,Z7091,Z3506,Z3506⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4624,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u36 Z1821 36),(R (R Z5208 u86 86) u93 93),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u115 Z2696 115),Z6723,(R u115 Z2696 115),(R u115 Z2696 115)⟩,⟨Z3735,Z7283,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4008,(R Z7624 u111 111),(R Z191 u100 100)⟩,⟨Z1003,Z4807,Z1003,Z1003⟩,⟨(R u36 Z2047 36),Z5466,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6886,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4178 u20 20),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1215,(R (R Z4935 u78 78) u86 86),Z1215,Z1215⟩,⟨(R u36 Z2256 36),Z5713,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3323,Z7023,Z3323,Z3323⟩⟩,⟨⟨Z547,(R Z4412 u93 93),Z547,Z547⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5105 u20 20) u93 93),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u121 Z2550 121),Z5820,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3564,Z7148,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z739 71),Z4668,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1837 36),(R (R Z5232 u86 86) u93 93),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2744,(R Z6745 u111 111),Z2744,Z2744⟩,⟨Z3780,(R Z7329 u111 111),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,Z7438,(R u65 Z25 65)⟩,⟨Z811,Z4731,Z811,Z811⟩,⟨Z1922,(R (R Z5278 u86 86) u107 107),Z1922,Z1922⟩,⟨Z2825,Z6785,Z2825,Z2825⟩⟩,⟨⟨Z269,Z4048,Z7718,Z269⟩,⟨Z1047,Z4867,Z1047,Z1047⟩,⟨(R u121 Z2117 121),Z5491,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),Z6911,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4232 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1343 28),(R Z5019 u78 78),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R Z2318 u46 46),Z5752,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3415,(R Z7050 u111 111),Z3415,Z3415⟩⟩,⟨⟨Z581,Z4559,Z581,Z581⟩,⟨(R u36 Z1715 36),(R Z5154 u20 20),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u115 Z2642 115),Z5861,(R u115 Z2642 115),(R u115 Z2642 115)⟩,⟨Z3611,Z7196,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,Z7518,(R u1 Z41 1)⟩,⟨(R Z887 u20 20),(R Z4757 u20 20),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1973 u118 118),(R Z5301 u86 86),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u115 Z2858 115),Z6823,(R u115 Z2858 115),(R u115 Z2858 115)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4096 u78 78),Z7803,(R u71 Z318 71)⟩,⟨(R Z1102 u30 30),Z4891,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5541 u93 93),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3071,Z6937,Z3071,Z3071⟩⟩,⟨⟨(R u26 Z460 26),Z4340,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1389 u92 92),(R Z5046 u78 78),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2415,Z5772,Z2415,Z2415⟩,⟨Z3458,Z7073,Z3458,Z3458⟩⟩,⟨⟨Z623,(R Z4598 u107 107),Z623,Z623⟩,⟨Z1763,(R Z5175 u20 20),Z1763,Z1763⟩,⟨(R u115 Z2662 115),Z6395,(R u115 Z2662 115),(R u115 Z2662 115)⟩,⟨Z3696,Z7259,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3978 u20 20),Z7582,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u115 Z947 115),(R Z4777 u86 86),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R u71 Z2010 71),(R Z5429 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2888,Z6869,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z335 7),(R Z4150 u20 20),Z7833,(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R (R Z4917 u20 20) u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2244 36),(R Z5574 u93 93),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R Z3233 u64 64),Z6984,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z517,(R Z4383 u93 93),Z517,Z517⟩,⟨Z1569,(R (R Z5072 u20 20) u86 86),Z1569,Z1569⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5799 u107 107),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3522,Z7107,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z707 7),Z4640,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1825 36),(R Z5214 u86 86),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2703,Z6730,Z2703,Z2703⟩,⟨Z3741,Z7294,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4014 u107 107),Z7641,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1012,Z4812,Z1012,Z1012⟩,⟨Z2059,Z5471,Z2059,Z2059⟩,⟨(R (R Z2930 u118 118) u128 128),Z6890,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4183 u20 20),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1227,(R Z4958 u78 78),Z1227,Z1227⟩,⟨(R u36 Z2260 36),(R Z5719 u107 107),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3337,(R Z7028 u111 111),Z3337,Z3337⟩⟩,⟨⟨(R u28 Z552 28),(R Z4418 u93 93),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R Z5111 u20 20) u93 93),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2576,Z5825,Z2576,Z2576⟩,⟨Z3570,Z7154,Z3570,Z3570⟩⟩,⟨⟨Z758,Z4680,Z758,Z758⟩,⟨Z1876,(R (R Z5259 u86 86) u107 107),Z1876,Z1876⟩,⟨Z2764,Z6752,Z2764,Z2764⟩,⟨Z3801,Z7347,Z3801,Z3801⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37040 ok37040)
