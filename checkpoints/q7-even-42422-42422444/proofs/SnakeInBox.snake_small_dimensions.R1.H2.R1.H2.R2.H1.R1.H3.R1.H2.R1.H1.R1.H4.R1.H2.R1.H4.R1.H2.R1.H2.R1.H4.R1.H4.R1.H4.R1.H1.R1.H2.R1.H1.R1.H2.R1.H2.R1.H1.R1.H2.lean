import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s35246 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359035) (lf 90117) (lf 90117)) (node (lf 8265006124671624773776) (lf 1144031961552699416) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14161600707) (lf 8412670162993851039802) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 8781370836397368541204) (lf 1876069) (lf 1876069))) (node (node (lf 756683911430455428) (lf 3482023) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7046766631) (lf 9371981903129110954012) (lf 7046766631) (lf 7046766631)) (node (lf 99135754527527676485877768) (lf 8855392030659290234956) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 131407546245291) (lf 7969759141945038684196) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 10805715081) (lf 1053934681110429736) (lf 10805715081) (lf 10805715081)) (node (lf 3154468903) (lf 136350985551916) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 9150666050922397696102) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657386792259289136) (lf 936859780147445834) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 84628054144109948558278664) (lf 1035913683047514136) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8120705077) (lf 126456722931776) (lf 8120705077) (lf 8120705077)) (node (lf 48933972287513) (lf 7674755336560062316552) (lf 48933972287513) (lf 48933972287513)) (lf 3318163))) (node (node (node (lf 1138823) (lf 3227975) (lf 1138823) (lf 1138823)) (node (lf 8338730055520019054755) (lf 9150395794262824747036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377247941) (lf 1080969471201968192) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273252903) (lf 7969714098252183502870) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000833945388945089052676) (lf 3408255) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792726454291169416) (lf 125355600674856) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5436448843) (lf 9372062994310682837068) (lf 5436448843) (lf 5436448843)) (node (lf 16175177933) (lf 1071947978162110502) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161207443) (lf 1053941278180196404) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 105565196386356) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 7010429355525432049672) (lf 14295916691) (lf 14295916691)) (lf 2007251)) (node (node (lf 18143888187405) (lf 918828887084204056) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276699) (lf 117661435084876) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728715) (lf 7305577262904345001996) (lf 1728715) (lf 1728715)) (lf 3260687))) (node (node (node (lf 1409392645) (lf 3490133) (lf 1409392645) (lf 1409392645)) (node (lf 125905424130181) (lf 8265006121918684200988) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821735768159698950) (lf 1008922871206674504) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243941) (lf 7674755344256643710998) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 385055) (lf 116557292929048) (lf 385055) (lf 385055)) (node (lf 6862972516324592599178) (lf 7822338313941447966760) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 936861435992506508) (lf 9150621005030519259220) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 110620845065368920025317422) (lf 8781623053369664536624) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 810733704834072708) (lf 15704580202) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 97318390276241) (lf 1026919677798449204) (lf 97318390276241) (lf 97318390276241)) (node (lf 9002984002601856041108) (lf 7231844327605877866504) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8121147479)) (node (node (lf 4228112411) (lf 15435874328) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117051) (lf 123159664394326) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101255839) (lf 7969714092754625363980) (lf 15101255839) (lf 15101255839)) (lf 3244321))) (node (node (node (lf 188423) (lf 3309929) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 8265096193911231774748) (lf 127004935774371) (lf 127004935774371)) (node (lf 44535120453641) (lf 1080989262411497544) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642313) (lf 7231979448788838760480) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1695903) (lf 756690508633669660) (lf 1695903) (lf 1695903)) (node (lf 95119232770189) (lf 9150638995239772962856) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695947) (lf 9150621011627589025888) (lf 1695947) (lf 1695947)) (node (lf 140203773485231) (lf 972881980096708670) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117658348609670) (lf 131950724382792) (lf 117658348609670) (lf 117658348609670)) (node (lf 3959857203) (lf 12482838586) (lf 3959857203) (lf 3959857203)) (node (lf 135804116066455) (lf 7969786148149640167432) (lf 135804116066455) (lf 135804116066455)) (lf 16712106200)) (node (node (lf 35736342700049) (lf 131948912115736) (lf 35736342700049) (lf 35736342700049)) (node (lf 1441187619047604256) (lf 136354743648356) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101206689) (lf 972854492306014220) (lf 15101206689) (lf 15101206689)) (lf 3457325)))) (node (node (node (node (lf 155659) (lf 3522875) (lf 155659) (lf 155659)) (node (lf 2617548835) (lf 1080989262411497496) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 8486511182484352008250) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134550210374361710628) (lf 7674728321559367811092) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 92368641532038) (lf 3375481) (lf 92368641532038) (lf 92368641532038)) (node (lf 57727649128485) (lf 8412490009113151242280) (lf 57727649128485) (lf 57727649128485)) (node (lf 113813212455107) (lf 8634085144969901506636) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411765419) (lf 792723701350400036) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14027071633) (lf 11543830572) (lf 14027071633) (lf 14027071633)) (node (lf 7449468967) (lf 8486367059599694495788) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 9372063014101892137072) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057660081) (lf 1071971067906293840) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 102815008792731) (lf 837761893560287256) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362412057) (lf 139650862661696) (lf 4362412057) (lf 4362412057)) (node (lf 66526963769369) (lf 8781587002582412951560) (lf 66526963769369) (lf 66526963769369)) (lf 3178761))) (node (node (node (lf 1204363) (lf 3457353) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 112160655638556) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276964839618) (lf 8265096213702441074752) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407143526567) (lf 7305766419586253045782) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112710479093893) (lf 1105931) (lf 112710479093893) (lf 112710479093893)) (node (lf 96768366002312) (lf 7084387486198430908456) (lf 96768366002312) (lf 96768366002312)) (node (lf 44535388872717) (lf 9150548947436481200212) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 7969849217236121141290) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 12886007872) (lf 1220629) (lf 1220629)) (node (lf 62125695672337) (lf 117659824472116) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728707) (lf 7969660047360073564168) (lf 1728707) (lf 1728707)) (lf 2023603)) (node (node (lf 86322065875085) (lf 954862082686615576) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466155389082) (lf 128656551526476) (lf 104466155389082) (lf 104466155389082)) (node (lf 794709) (lf 666609717644263436) (lf 794709) (lf 794709)) (lf 3211543))) (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (node (lf 6641602578041397330052) (lf 954848888547246108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023109831) (lf 1117009263874179144) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 7010483408616565243930) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187979) (lf 123154631229464) (lf 1187979) (lf 1187979)) (node (lf 8633913991695749628042) (lf 8855355982071061905448) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 9371999948313946046548) (lf 1695823) (lf 1695823)) (node (lf 140203907735787) (lf 7969876249829001691198) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954862087519248516) (lf 17046790270) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 132503030833297) (lf 7822338320538517733428) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 720650714149552136) (lf 48934106488855) (lf 48934106488855)) (lf 17114800375)) (node (node (lf 12819112095) (lf 17046683672) (lf 12819112095) (lf 12819112095)) (node (lf 140200551866527) (lf 131955757547606) (lf 140200551866527) (lf 140200551866527)) (node (lf 2089175) (lf 7231889365801174908940) (lf 2089175) (lf 2089175)) (lf 3162407))) (node (node (node (lf 1237127) (lf 3441003) (lf 1237127) (lf 1237127)) (node (lf 1035920284480454790) (lf 8855392004271011168284) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 48933703852101) (lf 1117019159478976584) (lf 48933703852101) (lf 48933703852101)) (node (lf 108807751488355205487820840) (lf 855771897110446112) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1140957193) (lf 10470121500) (lf 1140957193) (lf 1140957193)) (node (lf 130304007577741) (lf 8264952087519248678956) (lf 130304007577741) (lf 130304007577741)) (node (lf 1958095) (lf 9371999954911015813216) (lf 1958095) (lf 1958095)) (node (lf 8855513644349823500462) (lf 7969885260326791331908) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214797335) (lf 1035953267681312868) (lf 2214797335) (lf 2214797335)) (node (lf 12550824099) (lf 123157785346106) (lf 12550824099) (lf 12550824099)) (node (lf 48934106603593) (lf 7674701293364533772296) (lf 48934106603593) (lf 48934106603593)) (lf 210015244697710)) (node (node (lf 87046201075363972919787536) (lf 1008918473160097816) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12953567392) (lf 136354877866086) (lf 12953567392) (lf 12953567392)) (node (lf 6913040483) (lf 7305586274501646270484) (lf 6913040483) (lf 6913040483)) (lf 3244337)))) (node (node (node (node (lf 548883) (lf 3309887) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 1117021358502264856) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 9150611983537613340730) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099008066820260036) (lf 891794097059708948) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 614411) (lf 3473785) (lf 614411) (lf 614411)) (node (lf 3288670217) (lf 8412526037910170271784) (lf 3288670217) (lf 3288670217)) (node (lf 129206375243971) (lf 8634103159368411021388) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071986469458493610) (lf 792724800862027814) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1543675923) (lf 1116987274648551468) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 9371864818334892130348) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 5534653800828964536328) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 132507124760752)) (node (node (lf 10671579283) (lf 1008898681950502936) (lf 10671579283) (lf 10671579283)) (node (lf 1405158271601672216) (lf 15033172040) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 136904298930391) (lf 5682263784414951669772) (lf 136904298930391) (lf 136904298930391)) (lf 3293449))) (node (node (node (lf 1597587) (lf 3342667) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 125354795368476) (lf 125905424130211) (lf 125905424130211)) (node (lf 8412670172895966150788) (lf 8855464081656258527296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143297191) (lf 8781505945485701529622) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7526974222789667537028) (lf 98965106622488) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90067113590792198824411146) (lf 963862685005971496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 9371954912317672259668) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574827) (lf 936842187961401386) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46732801187861) (lf 14228185172) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494649641645491159056) (lf 128654940913716) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 5704818709) (lf 7010438362724686807048) (lf 5704818709) (lf 5704818709)) (lf 1108019663920054450)) (node (node (lf 87971467575436) (lf 12482723864) (lf 87971467575436) (lf 87971467575436)) (node (lf 35738356244511) (lf 117661971955796) (lf 35738356244511) (lf 35738356244511)) (node (lf 696349) (lf 7674521151578461880332) (lf 696349) (lf 696349)) (lf 3326231))) (node (node (node (lf 10000375941) (lf 3424613) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113757855876) (lf 1116978477548503068) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1035945575865442438) (lf 1117010363385823304) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66527500754985) (lf 855768598575562778) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1695889) (lf 126453166161944) (lf 1695889) (lf 1695889)) (node (lf 24741897609229) (lf 8412679160297501147176) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 8412724221582542372950) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058063) (lf 7969885257028256448574) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10256524826167014998022) (lf 112159514787912) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 132504104607889) (lf 8634031088580233429044) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564384967) (lf 6272640657369000624136) (lf 14564384967) (lf 14564384967)) (lf 17114783959)) (node (node (lf 1302683) (lf 1026926274868150296) (lf 1302683) (lf 1302683)) (node (lf 9371810785588751483038) (lf 126458870415456) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17114521759) (lf 7969786150348663422988) (lf 17114521759) (lf 17114521759)) (lf 3309863))) (node (node (node (lf 40133852209157) (lf 3162479) (lf 40133852209157) (lf 40133852209157)) (node (lf 26940786663461) (lf 9150548916650155622428) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166948361) (lf 1144042956669141064) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807751488355205353373736) (lf 891800694129475616) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5435957257) (lf 954848892238331932) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907596) (lf 112161729380396) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843418185) (lf 8855473108646722584676) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 936856481612562500) (lf 1974385) (lf 1974385))) (node (node (lf 5972893719) (lf 1080992562758418538) (lf 5972893719) (lf 5972893719)) (node (lf 1387137825643986964) (lf 136351925076026) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769431) (lf 7305793433487435923464) (lf 66526963769431) (lf 66526963769431)) (lf 17114783983)) (node (node (lf 123708011454623) (lf 1008922871206674456) (lf 123708011454623) (lf 123708011454623)) (node (lf 4765294659) (lf 139653681234026) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 7010456383720266088468) (lf 15772459235) (lf 15772459235)) (lf 3391797)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 12013854883) (lf 94568469331996) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 9372062984415078187066) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099008066820014244) (lf 1071938082557460500) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1663115) (lf 3219847) (lf 1663115) (lf 1663115)) (node (lf 97318121824421) (lf 11274879016) (lf 97318121824421) (lf 97318121824421)) (node (lf 15772246211) (lf 8855473095452583051340) (lf 15772246211) (lf 15772246211)) (node (lf 15906726117) (lf 7969930279830390702118) (lf 15906726117) (lf 15906726117))) (node (node (lf 12013707411) (lf 864790093830291508) (lf 12013707411) (lf 12013707411)) (node (lf 16040452267) (lf 9371954890327439704108) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 7969624018563054534664) (lf 5839167571) (lf 5839167571)) (lf 811059)) (node (node (lf 1286173) (lf 1080956277062172696) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629418) (lf 16107044936) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1117015867454570708) (lf 6272559594774731063308) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3293453))) (node (node (node (lf 872488965) (lf 3244369) (lf 872488965) (lf 872488965)) (node (lf 95119098552453) (lf 136349911810076) (lf 95119098552453) (lf 95119098552453)) (node (lf 98530627489893313900199942) (lf 1026932871938015304) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071983720075411622) (lf 882787997316579350) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 253969) (lf 102263909990424) (lf 253969) (lf 253969)) (node (lf 102815948431523) (lf 1053934678895558696) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323589) (lf 9150611997831264501844) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324327) (lf 855780693203468336) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 99516339626117) (lf 15033524320) (lf 99516339626117) (lf 99516339626117)) (node (lf 106114751783081) (lf 864790089333997620) (lf 106114751783081) (lf 106114751783081)) (node (lf 117112149942421) (lf 7969669054559328321544) (lf 117112149942421) (lf 117112149942421)) (lf 2007221)) (node (node (lf 2214846491) (lf 14227767320) (lf 2214846491) (lf 2214846491)) (node (lf 11732696719620923834398) (lf 128657088397396) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 2089185) (lf 7969687071156861091852) (lf 2089185) (lf 2089185)) (lf 3277083))) (node (node (node (lf 13221666949) (lf 3359079) (lf 13221666949) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 8486421093999130017820) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 1117015860944044104) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454227497) (lf 747685506053357600) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1302663) (lf 131950724382744) (lf 1302663) (lf 1302663)) (node (lf 1351106279510409228) (lf 8486529186987256873000) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027448519) (lf 9150612004428334268512) (lf 14027448519) (lf 14027448519)) (node (lf 140203773485287) (lf 909831585313407038) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10256777031044682629126) (lf 125353386082376) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8855301943827497320592) (lf 8634103146174271488052) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311441649815) (lf 747672311913824264) (lf 119311441649815) (lf 119311441649815)) (lf 8121032793)) (node (node (lf 1318945) (lf 117653516124184) (lf 1318945) (lf 1318945)) (node (lf 4362592305) (lf 139653010145376) (lf 4362592305) (lf 4362592305)) (node (lf 53332287299617) (lf 855760901994168332) (lf 53332287299617) (lf 53332287299617)) (lf 3309867))) (node (node (node (lf 79791760605864921497911300) (lf 3375473) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288670247) (lf 8855446047466539712540) (lf 3288670247) (lf 3288670247)) (node (lf 57729796874249) (lf 8265096220299510841420) (lf 57729796874249) (lf 57729796874249)) (node (lf 1630363545429098538) (lf 972865487422292000) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 9731940489) (lf 810740301231980584) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 125355869110316) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 9150666049822886068324) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129454063665) (lf 936857581124190278) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214797321) (lf 10469212184) (lf 2214797321) (lf 2214797321)) (node (lf 1098977826827436180) (lf 116561118134336) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882073) (lf 882780300735184904) (lf 66526426882073) (lf 66526426882073)) (lf 140204243271870)) (node (node (lf 123708011454609) (lf 1117009263874179096) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624713411) (lf 7822338323837052616762) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 6272613642368306118676) (lf 15504007363) (lf 15504007363)) (lf 3178809))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 155653) (lf 155653)) (node (lf 1008911880453079184) (lf 1035951066443415576) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235342531) (lf 8486457139288823463994) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 7969759133148945661972) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 79174032212100) (lf 3359091) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727112241161) (lf 9371999917527620468764) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 9150539935839179931724) (lf 1663051) (lf 1663051)) (node (lf 130307900334283) (lf 765702103586127908) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 11879456905) (lf 1080956277062172679) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 139649520484396) (lf 4228243499) (lf 4228243499)) (node (lf 132505178595533) (lf 9372063008604333998182) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192107217) (lf 972888577166475338) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1269787) (lf 1053928081825431576) (lf 1269787) (lf 1269787)) (node (lf 3557105689) (lf 128655746220096) (lf 3557105689) (lf 3557105689)) (node (lf 66526426865689) (lf 909801898499457032) (lf 66526426865689) (lf 66526426865689)) (lf 3350935))) (node (node (node (lf 1204359) (lf 3260743) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 102265050841116) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 1116998268757803072) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 720658410730946582) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293082253) (lf 3441023) (lf 95118293082253) (lf 95118293082253)) (node (lf 96768366002340) (lf 131952670539816) (lf 96768366002340) (lf 96768366002340)) (node (lf 44535388921869) (lf 8265105231896812109908) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177901) (lf 7969786166841337839658) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013756563) (lf 1080962875944468532) (lf 12013756563) (lf 12013756563)) (node (lf 35737416605737) (lf 12080185396) (lf 35737416605737) (lf 35737416605737)) (node (lf 1761491) (lf 7231790284410349322248) (lf 1761491) (lf 1761491)) (lf 2007219)) (node (node (lf 2214830093) (lf 1116987273641295896) (lf 2214830093) (lf 2214830093)) (node (lf 105015911211163) (lf 123158993305676) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728667) (lf 7453151215494289850380) (lf 1728667) (lf 1728667)) (lf 3293455))) (node (node (node (lf 2483134469) (lf 3359063) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 8486367050803601473564) (lf 99517413499013) (lf 99517413499013)) (node (lf 118211393151171) (lf 1026937269984591944) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500755045) (lf 936831192845123606) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647199) (lf 116557561364504) (lf 647199) (lf 647199)) (node (lf 8633859947400709554314) (lf 8265060171711282511912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062963875027697804) (lf 9371981933915436531796) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 110621361578709332567638062) (lf 7305793463174249873470) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 954848892909928580) (lf 16107233392) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 132503030833321) (lf 1035926877187407924) (lf 132503030833321) (lf 132503030833321)) (node (lf 1098995421161226388) (lf 7305631303900850290696) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8523800679)) (node (node (lf 4228112407) (lf 15704342552) (lf 4228112407) (lf 4228112407)) (node (lf 140200686117039) (lf 125358687682646) (lf 140200686117039) (lf 140200686117039)) (node (lf 17114603727) (lf 720652913172807692) (lf 17114603727) (lf 17114603727)) (lf 3277089))) (node (node (node (lf 319495) (lf 3342697) (lf 319495) (lf 319495)) (node (lf 127005338443943) (lf 8412670146501176623132) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333745223) (lf 1117018059967332424) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642281) (lf 7305766425083811184672) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1695919) (lf 810733703893778460) (lf 1695919) (lf 1695919)) (node (lf 130303739125925) (lf 9150666016837537234984) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714443) (lf 9371981940512506298464) (lf 16040714443) (lf 16040714443)) (node (lf 140203773452495) (lf 8781623061066245931070) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13745439023113) (lf 139647037456456) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550840499) (lf 112162668904506) (lf 12550840499) (lf 12550840499)) (node (lf 9076770979996205891734) (lf 792708308187611144) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2007277)) (node (node (lf 53330676293657) (lf 136347495497752) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691323553) (lf 139653278580836) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709622460577) (lf 1071933684510949388) (lf 123709622460577) (lf 123709622460577)) (lf 3522861)))) (node (node (node (node (lf 286731) (lf 3162431) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 1117018059967332376) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 8855446063959214129210) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 882786897804951572) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 106507) (lf 3408249) (lf 106507) (lf 106507)) (node (lf 2751766537) (lf 98967321215016) (lf 2751766537) (lf 2751766537)) (node (lf 13893214411) (lf 8855446073854818779212) (lf 13893214411) (lf 13893214411)) (node (lf 129207851638955) (lf 972867686445547556) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14027202705) (lf 11543863340) (lf 14027202705) (lf 14027202705)) (node (lf 7449600047) (lf 9150449846254446313516) (lf 7449600047) (lf 7449600047)) (node (lf 132505178579089) (lf 1103463281961631756) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507124990160) (lf 1071975465952804952) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 102814874558611) (lf 92363808899096) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120705065) (lf 13690830920) (lf 8120705065) (lf 8120705065)) (node (lf 66526426767385) (lf 972852293282758664) (lf 66526426767385) (lf 66526426767385)) (lf 3211529))) (node (node (node (lf 1335435) (lf 3490121) (lf 1335435) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 116558702215196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 954875284410613892) (lf 8634085138372831739968) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 127008828350631) (lf 7674701301061115166742) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112711552835717) (lf 85770966892568) (lf 112711552835717) (lf 112711552835717)) (node (lf 96768365985928) (lf 8486367057400671240232) (lf 96768365985928) (lf 96768365985928)) (node (lf 12248998395249496195084) (lf 8634085149367948017748) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8855504637150434525356) (lf 855777394668585002) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 29139004497941) (lf 12886040640) (lf 29139004497941) (lf 29139004497941)) (node (lf 91880723694654925561987088) (lf 123157382692916) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728659) (lf 666607518621007880) (lf 1728659) (lf 1728659)) (lf 1859795)) (node (node (lf 88521223348365) (lf 1008905279020367896) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816283967642) (lf 131955086458956) (lf 102816283967642) (lf 102816283967642)) (node (lf 794701) (lf 8781316788803793485836) (lf 794701) (lf 794701)) (lf 3227927))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113757855906) (lf 1008892084880998428) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 963883583311200390) (lf 1144030862041055304) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129454243913) (lf 7969714100451206758426) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1187975) (lf 125353386082328) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 9150503887250951602216) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 9150666041026793046100) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090831) (lf 882809987549134910) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1237015) (lf 864793392365174842) (lf 1237015) (lf 1237015)) (node (lf 106114751733905) (lf 8855355988668131672116) (lf 106114751733905) (lf 106114751733905)) (node (lf 12618104419557713788998) (lf 6125057697579801018376) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 16712130791)) (node (node (lf 1319071) (lf 1116994970222805016) (lf 1319071) (lf 1319071)) (node (lf 864796144299262110) (lf 136353804124246) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1761439) (lf 7674611223571009454092) (lf 1761439) (lf 1761439)) (lf 3211559))) (node (node (node (lf 1368199) (lf 3457387) (lf 1368199) (lf 1368199)) (node (lf 1035923583082487942) (lf 9150539909450900865052) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 57729796874309) (lf 1144040757645852744) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 8781505950983259668512) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2214731789) (lf 85770967253020) (lf 2214731789) (lf 2214731789)) (node (lf 130303739076749) (lf 102266124582956) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 9150666047623862812768) (lf 1712209) (lf 1712209)) (node (lf 9372026984762365821102) (lf 891820485338775620) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 48930482233367) (lf 1080989263955099748) (lf 48930482233367) (lf 48930482233367)) (node (lf 12550824083) (lf 125356808634426) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882133) (lf 7969849198544423469064) (lf 66526426882133) (lf 66526426882133)) (lf 1720444884563640382)) (node (node (lf 87046201075363972785569808) (lf 1080976068271767576) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 106115624206496) (lf 139653412798566) (lf 106115624206496) (lf 106115624206496)) (node (lf 7181475939) (lf 7674521155976508391444) (lf 7181475939) (lf 7181475939)) (lf 3260721)))) (node (node (node (node (lf 548899) (lf 3350935) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 1117024657037197336) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 8855473085556978401338) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820260004) (lf 7674755343157132083220) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1155211) (lf 3506553) (lf 1155211) (lf 1155211)) (node (lf 7046832169) (lf 8486313014205142695976) (lf 7046832169) (lf 7046832169)) (node (lf 15772262603) (lf 8855464088253328293964) (lf 15772262603) (lf 15772262603)) (node (lf 1062978719843958954) (lf 8781505954281794551846) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1812127763) (lf 12080701492) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 8412670155297269645356) (lf 16040468655) (lf 16040468655)) (node (lf 1080978823360118928) (lf 7231754255613330292744) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 132506990543024)) (node (node (lf 12550660251) (lf 1026913080728420376) (lf 12550660251) (lf 12550660251)) (node (lf 1405189058732556312) (lf 15301640264) (lf 1405189058732556312) (lf 1405189058732556312)) (node (lf 136904298930389) (lf 5903624713299868942348) (lf 136904298930389) (lf 136904298930389)) (lf 3326217))) (node (node (node (lf 1597603) (lf 3490125) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 126454307012636) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026937276964839556) (lf 9150611986836148224064) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 135805189808295) (lf 7305793441184017317910) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7527046280383705464964) (lf 98965375057944) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884478223274941366282) (lf 1008898681950765096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871749) (lf 8486529211176512684116) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856929871) (lf 972870984980430890) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 99516339626131) (lf 14228217940) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318524526761) (lf 131953475846196) (lf 97318524526761) (lf 97318524526761)) (node (lf 12544182333624451366932) (lf 7231799291609604079624) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 2040053)) (node (node (lf 86321998758028) (lf 12885426200) (lf 86321998758028) (lf 86321998758028)) (node (lf 69823350956091) (lf 123159530176596) (lf 69823350956091) (lf 69823350956091)) (node (lf 630813) (lf 7969669056758351577100) (lf 630813) (lf 630813)) (lf 3490073))) (node (node (node (lf 11074117765) (lf 3457381) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 7822338307344378200092) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 1035951066443415624) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273269289) (lf 8781505947684724785178) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1302667) (lf 128651921014808) (lf 1302667) (lf 1302667)) (node (lf 26941055082509) (lf 9150548923247225389096) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 9150593984532266614870) (lf 7449731147) (lf 7449731147)) (node (lf 132507192058031) (lf 891817186803892286) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84023517438318590189256710) (lf 116557292929096) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7084346957107568115856) (lf 8855392017465150701620) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16577667287) (lf 6494001586253917896712) (lf 16577667287) (lf 16577667287)) (lf 16577781975)) (node (node (lf 12819095703) (lf 1116998268757737496) (lf 12819095703) (lf 12819095703)) (node (lf 1144019871287591070) (lf 128657893703776) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1144037465017401502) (lf 792710507210866700) (lf 1144037465017401502) (lf 1144037465017401502)) (lf 3326247))) (node (node (node (lf 40134926082057) (lf 3285391) (lf 40134926082057) (lf 40134926082057)) (node (lf 2751782949) (lf 8412724189696705167388) (lf 2751782949) (lf 2751782949)) (node (lf 57729259970569) (lf 1117024657037197384) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 909815092638990368) (lf 1925227) (lf 1925227))) (node (node (lf 3288604689) (lf 1008892087766876188) (lf 3288604689) (lf 3288604689)) (node (lf 1062944631225090188) (lf 116559775957036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192781) (lf 9150621013826612281444) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 972885278631592004) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214797333) (lf 1117021359777448042) (lf 2214797333) (lf 2214797333)) (node (lf 99517816152213) (lf 139650460008506) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348761) (lf 7453367386077380771848) (lf 53332287348761) (lf 53332287348761)) (lf 140204310388927)) (node (node (lf 106113677893777) (lf 1026937269984591896) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033730115) (lf 136355548954736) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 7453178241490100633620) (lf 15369789635) (lf 15369789635)) (lf 3424565)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 7822194192156302082076) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 954868679756546112) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 7010483406417541988374) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 92919941079177) (lf 112161460944936) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634004080183119200394) (lf 9150621000632472748108) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726093) (lf 936839988938145830) (lf 15906726093) (lf 15906726093))) (node (node (lf 14161191059) (lf 954862086109429812) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 9150611975841031946284) (lf 12819226791) (lf 12819226791)) (node (lf 14430150867) (lf 630578721601978376) (lf 14430150867) (lf 14430150867)) (lf 1666396739890462770)) (node (node (lf 18143888236565) (lf 1116985074618007576) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814629402) (lf 16643981384) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136354006221012) (lf 6493920523659648335884) (lf 136354006221012) (lf 136354006221012)) (lf 3162383))) (node (node (node (lf 1409359877) (lf 3293521) (lf 1409359877) (lf 1409359877)) (node (lf 125905692598437) (lf 139648446742556) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 1053954470104891464) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108012517094375590) (lf 7674737329858134196246) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 385041) (lf 9060286488) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 1080956277062434856) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323533) (lf 9371972926716181774420) (lf 130306155323533) (lf 130306155323533)) (node (lf 61030076833871) (lf 7969930285327948841008) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 117108525670533) (lf 15301927012) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030849705) (lf 8633941016587685855284) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311307415701) (lf 675614717875765256) (lf 119311307415701) (lf 119311307415701)) (lf 2023543)) (node (node (lf 2214846487) (lf 14362001432) (lf 2214846487) (lf 2214846487)) (node (lf 11732696719070832476190) (lf 131955623329876) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1843359) (lf 6272613637970259607564) (lf 1843359) (lf 1843359)) (lf 3293467))) (node (node (node (lf 13221798021) (lf 3457383) (lf 13221798021) (lf 13221798021)) (node (lf 10847144904496058220550) (lf 8855355975473992138780) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 40136939708425) (lf 1144037459110920264) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 7674638256163890004000) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433735) (lf 136348770959384) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 8855464068462118993960) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712335) (lf 9371972933313251541088) (lf 1712335) (lf 1712335)) (node (lf 131407411994831) (lf 7969930293024530235454) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 86871553228934) (lf 125353654517832) (lf 86871553228934) (lf 86871553228934)) (node (lf 8855301943827497287824) (lf 9150611980239078457396) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14430134471) (lf 8781397851398063046664) (lf 14430134471) (lf 14430134471)) (lf 1693419988264484952)) (node (node (lf 35736342732825) (lf 123151745351704) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592289) (lf 126459138850916) (lf 4362592289) (lf 4362592289)) (node (lf 1585320401054597152) (lf 7969903243938975268876) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3375405))) (node (node (node (lf 79791760605869319544422404) (lf 3408241) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26940786663433) (lf 9150593952646429409308) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333745161) (lf 8412670172889455689804) (lf 57730333745161) (lf 57730333745161)) (node (lf 1630363545428901930) (lf 1071944679627227168) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10805715085) (lf 11275395112) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 126455380754476) (lf 3288719399) (lf 3288719399)) (node (lf 101553901283135817486237712) (lf 9372063007504822370404) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1657386792662138960) (lf 8781587036667273412678) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 48930482233353) (lf 837755296490422296) (lf 48930482233353) (lf 48930482233353)) (node (lf 134152566636692) (lf 117660629778496) (lf 134152566636692) (lf 134152566636692)) (node (lf 53332287332425) (lf 7674737322161552801800) (lf 53332287332425) (lf 53332287332425)) (lf 3187075)) (node (node (lf 864779649745649808) (lf 1026938369496236056) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14161584323) (lf 8265060181606887161914) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 7010483405318030360596) (lf 15504007331) (lf 15504007331)) (lf 3227961))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 286725) (lf 286725)) (node (lf 1008911880453062800) (lf 1080987063388209176) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14161633475) (lf 8855392020763685584954) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727339076) (lf 7969786154746709934100) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 756683911430455428) (lf 3391859) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288670245) (lf 94569274638376) (lf 3288670245) (lf 3288670245)) (node (lf 99740291179273090748661770) (lf 9371900864724097204300) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962059) (lf 7010555471708161441828) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14026940553) (lf 1080956277062172683) (lf 14026940553) (lf 14026940553)) (node (lf 7449468971) (lf 7822284272944942678060) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353743) (lf 9150666053121420951658) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107185) (lf 972891875701358672) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 85231410240267290920763402) (lf 1116978477548142616) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120606761) (lf 131954281152576) (lf 8120606761) (lf 8120606761)) (node (lf 66526963769417) (lf 7969930263337716285448) (lf 66526963769417) (lf 66526963769417)) (lf 3482023))) (node (node (node (lf 1335431) (lf 3293511) (lf 1335431) (lf 1335431)) (node (lf 55528357404707) (lf 105563585773596) (lf 55528357404707) (lf 55528357404707)) (node (lf 125907840311429) (lf 8265060184905422045248) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798918) (lf 7969759134248457289750) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112710479126669) (lf 3473791) (lf 112710479126669) (lf 112710479126669)) (node (lf 792726454291169416) (lf 136350717116456) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 42336231399437) (lf 8412679184486756958292) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 792726999885283370) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161240211) (lf 1116991672695062580) (lf 14161240211) (lf 14161240211)) (node (lf 62125695672361) (lf 112162266251316) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134467) (lf 7305577260705321746440) (lf 14430134467) (lf 14430134467)) (lf 2023651)) (node (node (lf 88521223397525) (lf 12080021528) (lf 88521223397525) (lf 88521223397525)) (node (lf 104466155454634) (lf 125358016593996) (lf 104466155454634) (lf 104466155454634)) (node (lf 1663131) (lf 7674512144379207122956) (lf 1663131) (lf 1663131)) (lf 3326223))) (node (node (node (lf 4630618117) (lf 3408215) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 9150449837458353291292) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007486173379) (lf 1053958868151468104) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273498697) (lf 972859989864153110) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647215) (lf 117656804573208) (lf 647215) (lf 647215)) (node (lf 8633913991695816810634) (lf 8412634124301227360296) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1062962225558880396) (lf 8855491114249139077204) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 110621361578709332299202606) (lf 7453367415764194721854) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 954862087519248530) (lf 16644104312) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106114751766673) (lf 1080962874132201524) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098997070629994644) (lf 7674566185375712411656) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 8523800663)) (node (node (lf 10805829787) (lf 16107044888) (lf 10805829787) (lf 10805829787)) (node (lf 140200686117023) (lf 126458199326806) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114603679) (lf 7969732107153134878732) (lf 17114603679) (lf 17114603679)) (lf 3178789))) (node (node (node (lf 581639) (lf 3359083) (lf 581639) (lf 581639)) (node (lf 783718705347707014) (lf 8486457122796149047324) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 48933166964745) (lf 1053968763756265544) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129453998121) (lf 7674701306558673305632) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7600842271574581133446) (lf 810733704162213916) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390243469) (lf 98967589650476) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695943) (lf 8855491120846208843872) (lf 1695943) (lf 1695943)) (node (lf 9372026984762366017742) (lf 1071961172301643838) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1677910037) (lf 954875280517398604) (lf 1677910037) (lf 1677910037)) (node (lf 12148170915) (lf 116560715481146) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 7231979435594699227144) (lf 1777753) (lf 1777753)) (lf 1999084)) (node (node (lf 87045020344130017658339344) (lf 954875276826345496) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115624206496) (lf 128658296356966) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709555343520) (lf 5903633724897170210836) (lf 123709555343520) (lf 123709555343520)) (lf 3178801)))) (node (node (node (node (lf 548875) (lf 3244351) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 1144039658134208536) (lf 2886000675) (lf 2886000675)) (node (lf 55530236715075) (lf 9150593969139103825978) (lf 55530236715075) (lf 55530236715075)) (node (lf 1603338648727093284) (lf 7674737328758622568468) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 221195) (lf 3424633) (lf 221195) (lf 221195)) (node (lf 7046766629) (lf 810740296735686696) (lf 7046766629) (lf 7046766629)) (node (lf 129206509478091) (lf 9150593979034708475980) (lf 129206509478091) (lf 129206509478091)) (node (lf 1071986469458690250) (lf 765703203097755686) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 7674638256168252833928) (lf 864785690750451719) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702699) (lf 1035922479140896812) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353681) (lf 1103500669920936016) (lf 132506252353681) (lf 132506252353681)) (lf 132507124990128)) (node (node (lf 10537361555) (lf 954855485616750616) (lf 10537361555) (lf 10537361555)) (node (lf 8120705049) (lf 14227767368) (lf 8120705049) (lf 8120705049)) (node (lf 123709622509781) (lf 1071931485487693832) (lf 123709622509781) (lf 123709622509781)) (lf 3227913))) (node (node (node (lf 1597579) (lf 3162443) (lf 1597579) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 117658213859356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026932878448541828) (lf 9150593972437638709312) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805726941383) (lf 7969849206241004863510) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552966797) (lf 85771235328024) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 918826688061177896) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 8855446078252865290324) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 8781505956480817807402) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 1105992) (lf 46731190542357) (lf 46731190542357)) (node (lf 91882494649641645491191848) (lf 125356405981236) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 5973385285) (lf 5903633718300100444168) (lf 5973385285) (lf 5973385285)) (lf 1859763)) (node (node (lf 720662262378037388) (lf 1026919677798285336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 855786745484361882) (lf 136353133035596) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 794653) (lf 7231799293808627335180) (lf 794653) (lf 794653)) (lf 3277079))) (node (node (node (lf 11074084997) (lf 3375461) (lf 11074084997) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 1035913683047874588) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035941177349128326) (lf 1008923970718318664) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454243881) (lf 7231979445490303877146) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1302673) (lf 125353654517784) (lf 1302673) (lf 1302673)) (node (lf 26941055131685) (lf 8412670153098246389800) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 9372026969911710318676) (lf 5436465223) (lf 5436465223)) (node (lf 132507192090799) (lf 8781532989073698357310) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47830433718291) (lf 918836587893719098) (lf 47830433718291) (lf 47830433718291)) (node (lf 132504104607913) (lf 9150503893848021368884) (lf 132504104607913) (lf 132504104607913)) (node (lf 14564384979) (lf 6493992579054663139336) (lf 14564384979) (lf 14564384979)) (lf 16712130775)) (node (node (lf 10671579287) (lf 105557948629016) (lf 10671579287) (lf 10671579287)) (node (lf 1144019871287689390) (lf 139652339056726) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 2089167) (lf 7969759128750899150860) (lf 2089167) (lf 2089167)) (lf 3227943))) (node (node (node (lf 1630343) (lf 3506539) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 9371900838335818137628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 1080992560946430024) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751456828358694338600) (lf 882793494874718240) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2214731785) (lf 918820095219302428) (lf 2214731785) (lf 2214731785)) (node (lf 792728653582860428) (lf 105564659515436) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843434569) (lf 9372026976508780085344) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762097385646) (lf 909834883848290372) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1677910025) (lf 1080989264223535204) (lf 1677910025) (lf 1677910025)) (node (lf 837768498751226002) (lf 126456320278586) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106603545) (lf 855758702970912776) (lf 48934106603545) (lf 48934106603545)) (lf 210015244697662)) (node (node (lf 106113677910173) (lf 1117004865827602456) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953452704) (lf 131957099724906) (lf 12953452704) (lf 12953452704)) (node (lf 7181492323) (lf 7969669061156398088212) (lf 7181492323) (lf 7181492323)) (lf 3309873)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 1144050653250650136) (lf 15235063971) (lf 15235063971)) (node (lf 55530236715013) (lf 9150620990736868098106) (lf 55530236715013) (lf 55530236715013)) (node (lf 1099004218327990436) (lf 936830093333495828) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1269899) (lf 3539321) (lf 1269899) (lf 1269899)) (node (lf 57727649128457) (lf 102265856147496) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893198019) (lf 9150611993433217990732) (lf 13893198019) (lf 13893198019)) (node (lf 1071985919098699946) (lf 7969876236634862157862) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10134659219) (lf 12080734260) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 9150539918246993887276) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670224) (lf 7453115184498247565320) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 974947)) (node (node (lf 12550627475) (lf 1035920280117379096) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 15435874376) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570708) (lf 6051198665889813790732) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3195149))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 128653330300956) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 954875276826345544) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846534) (lf 7453367393773962166294) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 7527046286980976582794) (lf 1105944) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90068884532267569981440010) (lf 1026913080728682536) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 8634103163766457532500) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929839) (lf 7231979457584931782704) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 117108525670547) (lf 14362402902) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751783085) (lf 136351522422836) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307530437) (lf 7305586267904576503816) (lf 119311307530437) (lf 119311307530437)) (lf 2007269)) (node (node (lf 87971467526284) (lf 589848) (lf 87971467526284) (lf 87971467526284)) (node (lf 69823350956063) (lf 125358553464916) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843415) (lf 6272586616372495335436) (lf 1843415) (lf 1843415)) (lf 3195163))) (node (node (node (lf 13221601413) (lf 3506533) (lf 13221601413) (lf 13221601413)) (node (lf 56628003282983) (lf 8265060165114212745244) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120453701) (lf 1053965465221333064) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642341) (lf 936833391868379162) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1433739) (lf 128652189450264) (lf 1433739) (lf 1433739)) (node (lf 1351106279510458404) (lf 8855446054063609479208) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731143) (lf 8486529217773582450784) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735759) (lf 8781541996272953114686) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10256777027746147745798) (lf 117656804573256) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8855301943827497320616) (lf 9150539922645040398388) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14564384919) (lf 7453232278088559411208) (lf 14564384919) (lf 14564384919)) (lf 1144050661371723990)) (node (node (lf 1302679) (lf 112155286896664) (lf 1302679) (lf 1302679)) (node (lf 1144019321196232862) (lf 131956428636256) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1843297) (lf 7231979437793722482700) (lf 1843297) (lf 1843297)) (lf 3162411))) (node (node (node (lf 79790579942186610048679940) (lf 3309935) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 8486511165991677591580) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333810761) (lf 1144046255204073544) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030076604459) (lf 936836690403262496) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436088337) (lf 1080949681804935196) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693858444) (lf 117659287601196) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192777) (lf 8855491123045232099428) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913457) (lf 1071964470836527172) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1677893641) (lf 756690501989793816) (lf 1677893641) (lf 1677893641)) (node (lf 134152566751396) (lf 12885491776) (lf 134152566751396) (lf 134152566751396)) (node (lf 66526426882121) (lf 7674728314962298044424) (lf 66526426882121) (lf 66526426882121)) (lf 17114783935)) (node (node (lf 123705863938193) (lf 1053958868151468056) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033746499) (lf 139654083887216) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 7969687075554907602964) (lf 15369789603) (lf 15369789603)) (lf 3473717)))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 98966515908636) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 1008911876090298432) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616135) (lf 7231844335302459260950) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318121824393) (lf 116559507521576) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679437) (lf 9150639015030982262860) (lf 1679437) (lf 1679437)) (node (lf 15906726061) (lf 8781587019075087368230) (lf 15906726061) (lf 15906726061))) (node (node (lf 10403111059) (lf 954862086377865268) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 8855473077860397006892) (lf 16040452263) (lf 16040452263)) (node (lf 1745107) (lf 5534689829625983565832) (lf 1745107) (lf 1745107)) (lf 2023669)) (node (node (lf 18143888236557) (lf 1144006672784883736) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414162721943142426) (lf 17046683720) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136354476007638) (lf 7010429357724455305228) (lf 136354476007638) (lf 136354476007638)) (lf 3211535))) (node (node (node (lf 2483101701) (lf 3342673) (lf 2483101701) (lf 2483101701)) (node (lf 99517145063557) (lf 7527136358968959959068) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217821732469624815622) (lf 1080976068271767624) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365720617126) (lf 7969885235038023893014) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 647185) (lf 9328721944) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 1116985074618269736) (lf 102816082649251) (lf 102816082649251)) (node (lf 130305886822541) (lf 8634112170965712289876) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324303) (lf 936845486496284720) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117110136348821) (lf 15436144742) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607919) (lf 954862082686779444) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098997070630109380) (lf 8781325793804024987656) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 8523817079)) (node (node (lf 4228128799) (lf 15033171992) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405487) (lf 136353669906516) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101255887) (lf 7010483400919983849484) (lf 15101255887) (lf 15101255887)) (lf 3178785))) (node (node (node (lf 1105927) (lf 3178857) (lf 1105927) (lf 1105927)) (node (lf 10847144907794660253702) (lf 9150503880653881835548) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 48933703852103) (lf 1035953265466703944) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738601) (lf 7969786161343779700768) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1695879) (lf 139647037456408) (lf 1695879) (lf 1695879)) (node (lf 97318390292621) (lf 9150611973642008690728) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 8634112177562782056544) (lf 16040730831) (lf 16040730831)) (node (lf 131407411994799) (lf 936853183077679166) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 963857191810515078) (lf 126452897726536) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8855301943827363070096) (lf 8855473082258443518004) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16577650887) (lf 7969759126551875895304) (lf 16577650887) (lf 16577650887)) (lf 16712122612)) (node (node (lf 53328528777241) (lf 125351037042712) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356162593) (lf 128658162139236) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101272273) (lf 936825695286984716) (lf 15101272273) (lf 15101272273)) (lf 3391789))) (node (node (node (lf 79791760605869320014209030) (lf 3441009) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128487) (lf 9150611967044938924060) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877828) (lf 8486457149184428113996) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1630361895557480490) (lf 6494001601647080685604) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11879456909) (lf 918826692289069096) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 128654404042796) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298487312) (lf 8855491124144743727206) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1657386792662138928) (lf 972886378143219782) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5972959257) (lf 85766739034136) (lf 5972959257) (lf 5972959257)) (node (lf 4362510377) (lf 123158187999296) (lf 4362510377) (lf 4362510377)) (node (lf 66526963769429) (lf 7969885227341442498568) (lf 66526963769429) (lf 66526963769429)) (lf 3195139)) (node (node (lf 1008894837821505680) (lf 1053959967663112216) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235326147) (lf 9371864826031473524794) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 7453205263087864905748) (lf 15772442819) (lf 15772442819)) (lf 3277113))))) (node (node (node (node (node (lf 548869) (lf 3473723) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 1117015860944044056) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 9150539925943575281722) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727339044) (lf 7305793440084505690132) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 92368171745412) (lf 3252619) (lf 92368171745412) (lf 92368171745412)) (node (lf 26940786647049) (lf 774711499716657192) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175328513094792527882) (lf 8412724216084984234060) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407411962027) (lf 7969786163542802956324) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 11879587985) (lf 810742500255236140) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 8265006130714777223212) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353741) (lf 9372063010803357253738) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507191877809) (lf 8781623070961850581072) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10404224882845061103626) (lf 11274616856) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8120606745) (lf 136352327729216) (lf 8120606745) (lf 8120606745)) (node (lf 53332287234073) (lf 936823496263729160) (lf 53332287234073) (lf 53332287234073)) (lf 3514795))) (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 10469572636) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377182341) (lf 8412634137495366893632) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526599) (lf 7969786155846221561878) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552868493) (lf 3539327) (lf 112711552868493) (lf 112711552868493)) (node (lf 92919873962120) (lf 139649252048936) (lf 92919873962120) (lf 92919873962120)) (node (lf 5436448837) (lf 8634040113371674230868) (lf 5436448837) (lf 5436448837)) (node (lf 15906676909) (lf 7231979454286396899370) (lf 15906676909) (lf 15906676909))) (node (node (lf 7748434236364146507923) (lf 1116991672963498036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 116560312827956) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134419) (lf 7674512142180183867400) (lf 14430134419) (lf 14430134419)) (lf 2023635)) (node (node (lf 88521223397517) (lf 98960878764056) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466155454618) (lf 126457528238156) (lf 104466155454618) (lf 104466155454618)) (node (lf 14094516378) (lf 7969660049559096819724) (lf 14094516378) (lf 14094516378)) (lf 3162391))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 918820090991411228) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023044291) (lf 1080980466318344264) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498665) (lf 6272613645666841002010) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 81605370723245044590002182) (lf 123154362794008) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633913990596238000266) (lf 8633995053186144632872) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1062963875027648652) (lf 9150639019429028773972) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507192090855) (lf 7674728344649111994430) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 954862087049461892) (lf 16644137080) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 132504104607917) (lf 1116991671688036404) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761367) (lf 7969714090555602108424) (lf 1761367) (lf 1761367)) (lf 7986798679)) (node (node (lf 10805829783) (lf 16643981336) (lf 10805829783) (lf 10805829783)) (node (lf 140200551866543) (lf 128657222615126) (lf 140200551866543) (lf 140200551866543)) (node (lf 1761487) (lf 738667311682322444) (lf 1761487) (lf 1761487)) (lf 3195173))) (node (node (node (lf 1122439) (lf 3391851) (lf 1122439) (lf 1122439)) (node (lf 8486285992611741450374) (lf 8634031075386093895708) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259986953) (lf 1080990361923141704) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 7969849211738563002400) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1187857) (lf 10470088732) (lf 1187857) (lf 1187857)) (node (lf 130304007577765) (lf 7822230229749414133804) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 9150639026026098540640) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762366017710) (lf 7674737355146901635140) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 18143619768329) (lf 1008922874092453972) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170899) (lf 117660227125306) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 7305766411889671651336) (lf 53332287348821) (lf 53332287348821)) (lf 2089087)) (node (node (lf 87046200935750735069642768) (lf 963882476215304216) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12953567408) (lf 131956831289446) (lf 12953567408) (lf 12953567408)) (node (lf 1859683) (lf 7010438369321756573716) (lf 1859683) (lf 1859683)) (lf 3211569)))) (node (node (node (node (lf 286739) (lf 3277119) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 1117019159478976536) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 9371954898024021098554) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307497435301) (lf 7969885233938512265236) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 352267) (lf 3449251) (lf 352267) (lf 352267)) (node (lf 57727112224777) (lf 7822230227550390878248) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980291) (lf 9371954907919625748556) (lf 13758980291) (lf 13758980291)) (node (lf 1071986469458690218) (lf 7969786164642314584102) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1204243) (lf 1080958477897957420) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 9150503889449974857772) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898670284) (lf 5460866824533992112136) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1085498367919390896)) (node (node (lf 12550643867) (lf 963862685005709336) (lf 12550643867) (lf 12550643867)) (node (lf 8120508441) (lf 14362001480) (lf 8120508441) (lf 8120508441)) (node (lf 136903762043093) (lf 5534689831825006821388) (lf 136903762043093) (lf 136903762043093)) (lf 3260681))) (node (node (node (lf 1335443) (lf 3195211) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 123155772080156) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026937276495052932) (lf 9371954901322555981888) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805726941351) (lf 855766399552307222) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 6346382602072256233604) (lf 92368305192984) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 58827831877675) (lf 954855485617012776) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323595) (lf 9150593983432754987092) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856929895) (lf 882798992432857130) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46732801155093) (lf 13691314252) (lf 46732801155093) (lf 46732801155093)) (node (lf 91882494582086001678942224) (lf 126455917625396) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5973385237) (lf 6124994647185017716744) (lf 5973385237) (lf 5973385237)) (lf 1728691)) (node (node (lf 87971467575444) (lf 1116991671687872536) (lf 87971467575444) (lf 87971467575444)) (node (lf 1564735) (lf 139651667968076) (lf 1564735) (lf 1564735)) (node (lf 696397) (lf 7453160222693544607756) (lf 696397) (lf 696397)) (lf 3293463))) (node (node (node (lf 13221568645) (lf 3391845) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 1053928081825792028) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 1053959967663112264) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500755017) (lf 7969849208440028119066) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433745) (lf 126452897726488) (lf 1433745) (lf 1433745)) (node (lf 26941055131661) (lf 9150539916047970631720) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 9372062998708729348180) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735783) (lf 7674737351848366751806) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 47830836387863) (lf 1080966174479351866) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030800529) (lf 8265096207105371308084) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311441748167) (lf 738665112659066888) (lf 119311441748167) (lf 119311441748167)) (lf 17114783975)) (node (node (lf 12819095707) (lf 1008911876090232856) (lf 12819095707) (lf 12819095707)) (node (lf 1144019871287689374) (lf 125359358771296) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 17114521807) (lf 765688909446594572) (lf 17114521807) (lf 17114521807)) (lf 3260711))) (node (node (node (lf 1122313) (lf 3539307) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 8634040082585348653084) (lf 1384489) (lf 1384489)) (node (lf 57730333745221) (lf 1117021358502264904) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751488355205487591464) (lf 7969885240535582031904) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3288473609) (lf 954848891969896476) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693907620) (lf 11543314476) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750395977) (lf 9372063005305799114848) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372022478413690945710) (lf 7969930296323065118788) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 48929945346057) (lf 1080990363466727526) (lf 48929945346057) (lf 48929945346057)) (node (lf 1482805) (lf 128655343566906) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 8781505937789120135176) (lf 53332287348809) (lf 53332287348809)) (lf 210015244632126)) (node (node (lf 123705863954589) (lf 963886874261880856) (lf 123705863954589) (lf 123705863954589)) (node (lf 1597507) (lf 136355146301546) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 6272586620770541846548) (lf 15504023779) (lf 15504023779)) (lf 3326257)))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 92369446043676) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 9150639005135377612858) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 972858890352525332) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1400971) (lf 3187075) (lf 1400971) (lf 1400971)) (node (lf 7046766601) (lf 105564391079976) (lf 7046766601) (lf 7046766601)) (node (lf 129206509461699) (lf 9371972922318135263308) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175177963) (lf 909818391173873702) (lf 16175177963) (lf 16175177963))) (node (node (lf 10403094675) (lf 837768496066019380) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 9150593961442522431532) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898653840) (lf 7674476113383164837896) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 811091)) (node (node (lf 6862900449933387776138) (lf 1053934678895296536) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 15704342600) (lf 34638576050203) (lf 34638576050203)) (node (lf 123159866687700) (lf 6124985642184786214924) (lf 123159866687700) (lf 123159866687700)) (lf 3244301))) (node (node (node (lf 1089541) (lf 3211601) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 131951865233436) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687899719) (lf 1008918473160097864) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720846502) (lf 7674728322658879438870) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7527046286980775231620) (lf 1138712) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129204361732267) (lf 1035920280117641256) (lf 129204361732267) (lf 129204361732267)) (node (lf 130305886871693) (lf 8855464092651374805076) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574823) (lf 7969849220534656024624) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136283283) (lf 15033491552) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849709) (lf 139650057355316) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307530389) (lf 7674521149379438624776) (lf 119311307530389) (lf 119311307530389)) (lf 2007253)) (node (node (lf 1302559) (lf 13690830872) (lf 1302559) (lf 1302559)) (node (lf 11732417495893935505438) (lf 126458065109076) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1843407) (lf 7010456379322219577356) (lf 1843407) (lf 1843407)) (lf 3244315))) (node (node (node (lf 11074183301) (lf 3539301) (lf 11074183301) (lf 11074183301)) (node (lf 10846892702916925472774) (lf 8412634117704157593628) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 48933166964805) (lf 1080987063388209224) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129454227529) (lf 972862188887408666) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1695883) (lf 131950455947288) (lf 1695883) (lf 1695883)) (node (lf 1351104630041640972) (lf 9150593959243499175976) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448523) (lf 8855464099248444571744) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735727) (lf 7969903271426765963326) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10256777031044749778950) (lf 123154631229512) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8855234388183685070992) (lf 9371900851529957670964) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804250415303) (lf 7969741112153366380552) (lf 135804250415303) (lf 135804250415303)) (lf 2039929)) (node (node (lf 1564831) (lf 116553870278680) (lf 1564831) (lf 1564831)) (node (lf 1581121) (lf 136354475212896) (lf 1581121) (lf 1581121)) (node (lf 6510223393) (lf 7969849200743446724620) (lf 6510223393) (lf 6510223393)) (lf 3195179))) (node (node (node (lf 79791760533807327459983364) (lf 3342703) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112241189) (lf 8634085118581622439964) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852041) (lf 1144050653250650184) (lf 48933703852041) (lf 48933703852041)) (node (lf 1630363545429098570) (lf 8781587015776552484896) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5436219409) (lf 774711504212951080) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 123156845821996) (lf 1433647) (lf 1433647)) (node (lf 62127843385361) (lf 9150639028225121796196) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856716849) (lf 7969930297422576746566) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5972893717) (lf 774704900767711256) (lf 5972893717) (lf 5972893717)) (node (lf 134152566751380) (lf 112163071557696) (lf 134152566751380) (lf 134152566751380)) (node (lf 48934106505241) (lf 7969876220142187741192) (lf 48934106505241) (lf 48934106505241)) (lf 17114718399)) (node (node (lf 123708011454621) (lf 1080980466318344216) (lf 123708011454621) (lf 123708011454621)) (node (lf 13356277955) (lf 139654620758136) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 8781343814799604269076) (lf 15772475619) (lf 15772475619)) (lf 3522869)))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 810733699665920028) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 1035933474257174592) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616103) (lf 7674566193072293806102) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318121808009) (lf 123156577386536) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388921925) (lf 9150666036628746534988) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177957) (lf 972868785957175334) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013723795) (lf 1035926879670681652) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 102266661453876) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 5903624711100845686792) (lf 14295916739) (lf 14295916739)) (lf 2007267)) (node (node (lf 15944730714125) (lf 11543085080) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276715) (lf 116561923440716) (lf 105015911276715) (lf 105015911276715)) (node (lf 136354476007636) (lf 7231790286609372577804) (lf 136354476007636) (lf 136354476007636)) (lf 3244303))) (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (node (lf 125906229469349) (lf 7822284264148849655836) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821735768226848774) (lf 1117004865827602504) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 891795196571336726) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385035) (lf 112159246352408) (lf 385035) (lf 385035)) (node (lf 129205167022243) (lf 1144006672785145896) (lf 129205167022243) (lf 129205167022243)) (node (lf 1062963875027697860) (lf 8855473099850629562452) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 110621361578709332567834670) (lf 972874283515314224) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 117110136283269) (lf 15435874315) (lf 117110136283269) (lf 117110136283269)) (node (lf 106114751766697) (lf 1008905279020531764) (lf 106114751766697) (lf 106114751766697)) (node (lf 1098997070630109332) (lf 7010483398720960593928) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 8121147495)) (node (node (lf 2080595991) (lf 15301640216) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405471) (lf 139652204838996) (lf 106115691405471) (lf 106115691405471)) (node (lf 17114603735) (lf 7453205258689818394636) (lf 17114603735) (lf 17114603735)) (lf 3211553))) (node (node (node (lf 73735) (lf 3228009) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 9371864809538799108124) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874311) (lf 1053967664244621384) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731139051561) (lf 8781442900588476366880) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1433759) (lf 139647305891864) (lf 1433759) (lf 1433759)) (node (lf 130304007577771) (lf 9150620980841263448104) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893198023) (lf 8855473106447699329120) (lf 13893198023) (lf 13893198023)) (node (lf 140203773485263) (lf 8781587032269226901566) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117657878806662) (lf 131950455947336) (lf 117657878806662) (lf 117657878806662)) (node (lf 1466419) (lf 9372062981116543303732) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 765686710423339016) (lf 14430036119) (lf 14430036119)) (lf 136905708437720)) (node (node (lf 53330676293661) (lf 128649974579224) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362477601) (lf 131956697071716) (lf 4362477601) (lf 4362477601)) (node (lf 15101272225) (lf 8781587004781436207116) (lf 15101272225) (lf 15101272225)) (lf 3440941))) (node (node (node (lf 92918464454789) (lf 3457393) (lf 92918464454789) (lf 92918464454789)) (node (lf 2751782921) (lf 8634112140179386712092) (lf 2751782921) (lf 2751782921)) (node (lf 99135754527523827993837576) (lf 8634031101774372962380) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 131407546245323) (lf 747687705076613156) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14026940557) (lf 1026913083346157608) (lf 14026940557) (lf 14026940557)) (node (lf 7449485359) (lf 131952938975276) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461298454544) (lf 9150639029324633423974) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1657386792661942320) (lf 1071965570348154950) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5972893705) (lf 963856087935844376) (lf 5972893705) (lf 5972893705)) (node (lf 4362510361) (lf 125357211287616) (lf 4362510361) (lf 4362510361)) (node (lf 66526426865737) (lf 891787499989942280) (lf 66526426865737) (lf 66526426865737)) (lf 3252619)) (node (node (lf 1008911880453079196) (lf 1117010363385823256) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13624729795) (lf 8265096210403906191418) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 7969714097152671875092) (lf 15772442787) (lf 15772442787)) (lf 3309881))))))
set_option maxRecDepth 524288 in
private def p35246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d2a806c1c100c64032837c02300621132836c1cb0bbe07f2835c5df03fd114e03684529f5709ec7d550698ba6419e29185a6a02f04242894811908e20427d5c0ef20311f3618380630382405c3e68faa901b0c1c0e083971f560eec3e6c7cd110e2032832c1c30fa120c64098830a0c702540e89050a0c3040c0404085809a021282fc29d020e01ac044505d838e039282dc4e920694166107824c9e57025c7955057809e3cd212fc06304bd415632585168f43013479a40c78f42031a829c10b09b20392828c10b2097136c072479b80be031c02f879b112e1e248258074a09f1bdc27d504d8bbe158a825c26f04c9412640e87888f07017c04887832055411e27f90458b5613ea821d00903d141061fa90229f773eec063503f86023eaa81ec10b2075207e40f882f913220ba81dc097061a039281cc05f018e1e6c44b878900f2001480d43498692039281bc10703f93f2e0638fcb02a540d6035830f01c940ce03e8feb03d140c62ea84fea05f1abc638502181de1344810502b8996017c1fa902aa05b017c815c46108751e7e3cf80c6a05320d427d50278a1603923cfc79f0f1a01e23d2c7a5018d409602f816702a5408e33a8486a0430a54233877f80be1dfa80fc79b018d40763f283df0661406e1288258a03305b43e848859136221438d4a9587662a5280bc397076d3f463c687e89f93059c076827b05f61f427dbc3dd06611f4602f8fc9108e1f4412b800f000a3eda7e4c05f0f221ebc7e84fbb9f920972407c873101d1df63d587b6802b00540638fbb0ef91f6642387d8a02b0c4c377501380d207542aa815c904f204c413479d8f3a031a808c3130e15403e7f581e48f2f1e343cb500d82260542158c39705613e860358fa0a017023c15848039136200a804c7ab0f811e663ec88470f313f7604980fd05ca3f723c0c7811079401e18782649f430c3c7d0488d911e22323d1c7a3018d20fe44d883ea00b2ee42d48bd2a00707dc1f55001839e0f527ffc38713853ff64e1838716613fee7d283ec9ff3012407c8f489f4b03ec7d2489d913e22747ca4ff7809a021a7fac4dd01c93fce02580868fab225c3ea4ff187ae0cc27f7c20d0c46097a7f6c8870f993fae3e0878d910e1e327f4c16703c93f9e03080c71f960562400c89f10013f9607083d49fc71f5c3f3832e8f2b22643ca4fe19f520cba7efcf1d10993ec638d8fb110993f7602980ae9faf22643eb4fc99f921f327e2c1f707d92a060318fd68f931ac45404783904e1e0606387830f491dee3e487d10ef61e043c488251f8920863cf80c68eff031c3cd879f0ef61dfc3c488211f8b3f1403c4fdb910e20827ecc7d1108e20927ebc20d04b1304e1578c129fab05b47d34fd380963d2a7e8c075000605423f3c8990fcd3f3e04c84d701c93f367e580c69f8f3f1c06347ab910e1eaa7e5c7ab1f93221c3cf4fc78f423d6c0a847ed8f021fb27e2c00708753e9604981ab1f491e9e44b87a69f87018401e80ed02ce3e9e03a80c71f4e1e223dcc8730f713f061ea81c907d93ece7d987c89f7f06fc0a84fbd912e1f22040c06701011ed644c87b4903b225c40e4fbb91321e727dcc11502b51eb63d688730f9d3ede0a880751f6b1e9c7d9c8970f113ec644f88829f5f1e043e84fad9142219e44d886684a31f4406387810f45092e125801d04a13eae10682569f53031c3f28fa7912e1e6a7d2c051015d3e8e035831b1f43083c132408780ce021a7cfc06b0636083c133487f914a1bf43c2c78510fd3e7639e876b1e3f3c7c3ad4f39809e3ce21e7c23f06e90f361e780df07993e6e36787788ebf1cdc2c7875e8437086410d87309f331cdc3b24f978e7e193c3ad4f958e7a1db23f8c89b0fe13e4e3a384370a953e467aa80349f1f1ccc28d858f027a14fa77dc6b7086e3bea7c6c7330ebd3e2e285870e9f131d243bc47b38b863dfa3c3c7870f653e1e399874b0eb93e160fb85e49087227c4214f83874e0ea41b482c28fe7223c3f94f8187d63dfe1a8833d01c93df605281f503613dee10f831905853de60f980a503613dde38f87649eeb0c5c1604f73862a0b0a7b8c6a5084212fa7b7c69b092612fa28bc7690df6227444f88788a1f143c06885169edb1cd429e4f6b803600c42154213842608441d54f69874e0eac04b8211062e0b0a7b3c55f0ab6049a1bac73906e93d967b28d8508be35f27b2cf5d1b0e118c6bd4f63865e3d863e488970fc9202e44b880a9ebf034407081fc9ebb11d422e8d7e9eb721cc3d64f5986c60dd27abc0d701ba00d27aac213042a1cc27a9c06d09be112a041c0670212020a7a8c70b0e263d3e1898f4d89d203927a5c1011e93019c0414205822a050a0ffc205019a07fa3b0c7330ec13d1e39987490ebd3d162f08f4389b61452042c06702060a7c0424f4186261bb279fc739047e186279ec4d91e7701b41fb844c9e73019c08280849e6f019c26c844c9e6b019c08280829e6713642254f318a4a149c397872106ea3cbe123823500693cb639087649e570c641624f29842e0b02793c88b109f226c4274f258e423c8e35487649e4318c478a4f1f91123c7644f889c9e371cac393863b0c6a0c741324f198a3e148401a4f17864e1c0278ac217062a09b2789cf13171e16145e04f138ae215d45c84f11864e0b52787c4f109ea3232786c43708f9) (ReplayFast.packedGroup 6 0xfa28b1c5f50069458639c9138a2bf0d341f6481b903620da8aec73520f9456e09d8542869317d42f98034866f0cdc1a451598dae03920fac1f503de03928abc13d06f145561a383eca2a70d1c1f5515185761a3a8a7c7350ec9453615d83a4a2970d8c1d25149868e1c3a8a3c2110585451609e837aa2870cfc1f351418eea0e9a89fc4db0a1a039289ec5eb0cf944ee09e853ea2731a743b25001862e0e8c800513780c620947ed8faf1042002c12c51358122134c4255133812603ec07251319ef2039404981b0a25f0e5c1dd50e182124382896c3f508ce44ae04f9049a09201e2894c1cb0212412a893c03f01de0a542398078a24b17dc346512385fa0f743d18811076d448601f845b013e447e8248076a23b01240584dfd823a37f288dc6a90989428606880cf214217dc37551198de6187436051178ea21de288ac12306c6065a889c1c302a1444608b81c5034a065a887c24b049a0d941bb510d88ea1d6433750758d3241d27f1c2cd04163f8a885c35701c6144a884c71d0ec941e62ff90788c4f189c3168730a20f157c0ae51058806100439851038206226a880cfb304b1403680687ad04ad43fe13f903ea1fb136422650fb8a3614f2807c3db201d43e67d98256a1ef1c943ae50f589ce11323dfc55f0f7d43ce03481d301c943c60ea815aa1df1a6c34950ed8be21842875c6c90d214276180820d011e018c3d187d9213943a61378080a0bb01a482e50e78bd2182a872c7090ec9438e1738764a1c3178410050df83ae0f2a86ec3970382061286dc1c903f543661df80e4a1af0c440eb9050a17f075c85f50d58286052408c8374a1a7040c7a450d18d960392867c54702b9433635087648f7f0574018844a8f2b1e543df50cba04a10ba864cdfd218f006c7a450c584b2004c04f50b589d242d2861c3f70895430617d861f0dea1b0285fc31f1e9942e627290b8a17b1eb412e50bb8d2e1a4a85cc55f08a1079e7f581e6a16f13942255093a12640fa85ac7772141010e1688042a1670d841cc50b1885e1a9426150af8abe112a856c4d90a2142ae1fb8551089542a61fb842aa14f00cc21650a588ee01f2851c7330ec93d8e17d861f0dea3d8c12c5029909640a2850c31f0dd9427e1fb8452a13b0ad41ca83caa1373d5412750998f1a01e284bc4e71e7542560e98fb8a1271f3c3fe8390a1230c7c847c4e701c93f8e17c8fe3056542363bb831f07a5422e017811f06ee093a844d03f0f5a3efa843c7a71f7d41ce1ca83d70795414e3c6807ca0830fdc2174799899a212a021c0430416022c3cc82b2a0670134040502d82ea01d2812c3fd07f61cc2811c05305d612f4059502180ea3ed47df501f85d61d9280dc1090a213fbe0268f489f93059c7df4fc380a241ca7ddc75907251e6e035879a9f6f017c8194f5d80c6406a44fc0631f75226e0258f4891330244810478389a21e0a3bdc0650ef5225e0dd8fc2901b018c40642b1811e0ac2447c2fd1f6d221e048902291070244820488180ca3fba43bc06d20a521d60dd902490e706ec7e44871899a40b221ec4771eb901e602f807880eb017c03a407b80be01ea03bc05f00ed01f602f807c830b02340c2425780c6095a159c08f0565061e04681868877019421e409f80ca10ea045c08b013d121604884848873019421c444180ca110221fc065087d096e031825a84b3018c12c425d80c609720acc06102b1054e030815282ab01840aa415780c2055a0a8c06102a1028604580a0856b023c15a44878122121a428c88f10a11f7644d87dc90bf221c42f47fb910e1fea425c897203d20b644b88709033225c41648179032205a404c81910111fde40c87f68fc720643f1484990962122420c84b108120ce42588329057212c415486b910221aa42dc88110b520a6440882890a72204429471b913e1c6a432c89f10c9216644f88589027204c43b48639026218a41ec8131079211e423887490c3211c43047ff908e1ffa3fec8730ff91f0e43987c29037226440d47c791321f1a38dc8830e35403e076805f201d42161cb81c106060eda841c3170d920f04164503f80c640fa7dfc11300c23efa803c06b200d1d7e3a6875e9ef7025c7bd4f73812e3dca7bac0971ee93cce0368f329e8b04247a240b7812602da059c0930165184e39a861286f31ce41bc4f2180d63c82132c06b04c9126e04c849a84db01ac136426980d609a2133c06b04cd09ae035826a8593025c16442c1812e0b02161c09705850b1604b82c49e53025c79442c7812e0b1a29fc7370a7d1136036844c82b701a40ad416180d20582044c067011102c604980b0815f024c05740b5812602d20afc06902bd0576034815c8c231cd430846198e6a186230ac7350c29185e39a86168a8b1cdc2a245418e6e150229ec7370a79150e39b854286ef1ce41bb437b8e720dea3aec7330eb9065e04a8196889f01b4227445180da1142225c06d089542063a58f8c9eb31ce47ac4f5387fe3d4a83fc04f1e953c560358f14a0e706ac839507d8d4a1d92807d00f00e941ee0e38fb980d23ee2819c5d908ee40ca83cc5fd006941de34d87648fc322043f050758be21a4a25dc4bb0ec941ce07d809301623c8c0574dfd80d2071c0ad4dbf9b7e06740cd8da29b7f36fc0cf8dfc8fcf0bf407983dd06551f5e3f387d6a01340240f25071809a)) (q (ReplayFast.packedGroup 6 0x24dc27a8942a2430fc489052b58e9a01b4034851b0ac54aae9558760a567148c2b14d2d82e234b2955d2a125554abe6f292af02e64ac60b48d1ca55f01a46f280671a3f34b40b28d1e9bcb05e40ba816d1bc94ab612f87ad02b14aae06e80d90ba6154c3ae52a98d32126a953c6a10a21358e1388d62a54b005c01286a50d52093a951c18f035d238e036806b0d9e18f2460c8e311814a863a4875ca53f233c45d84371189463e3538245231e0dd294ec6a522d54a6e0a1837aa53322d447d83831225387e03480671c3e34dc0b48d449c3f05e40b68e1ea52f17bc31d5295841220947d7825aa5270a74040801d04c94a463c7882308c210e400380768d171a243458634a51f0f6413c8330a51b18a4398528b85f63d723bdc77b04b14a26395872f04414a1e1f8845708714a1610492838612096227cc4f92133426441c5281809e021a93fcf57089949f607080d1040549ee06880cf0eee1bba93cc21b04c949de1ec8293066149d60df811302b149ce2038730a4e3046400e8365028149be180825ea4db0164216526b83860562917d22f0d8149a62d88bbaa4cf1ce4791491b871a2712477c4e30d0a101c24d48c19156230409888b091c7246c471812f11dd246e096812b12354996034815d00520392931c99f013a25e2930c73f0eb5497e209925d8bd6181292dc1c923b1496633b8fad0ed1495e39e875aa4ab06c40d780510165494e24984c4a32f1ac42f591970ced49461b3813706f1493e2f5884d10ca19da926c6af0bda19da925c6a9015a0bc2924c055016d491e1f3924586421bf2921c733233521f6428887ca483024c04b86a7048a0bca8c6c23705d944068808078a1630264049802d003242c42604f9b81ae035404c80970e4a1d2c3a4923c9b631d3c7cd4dad89e21bea49cc9391b62127c6d649398946129471b493386ae0fb2474c8e91272247492148e991d224cc4a345918b224632499c0d701aa034c04c80950b6a16e42d383d50e4e3e3490983e891d3490492288e9123a16c449952358132025c83a8093005a006434d92349c931a5c7245245a45a24e2920c5ad11d24904921c5a9126549060498095036604f491fc8b7070e245291ec6930d2a1a5c376523b8d8e1c3291cc23f246f1cb41ba4df98d4237e291ac42f098948ce42987f4a43f024c04b8347243d48b60498095245948c62c69174a45f211c3d14df98132024c28384c29b7717ac3034db5855e067e04b8db51b7606740cf8df89b7736d404980971b32066c6dd522d83ee06c2915c5eb055e19e248ec099012a48a2461d22b123a22cc09888c2923b04b4095891ca45722b4472812f11e148a628e85a6a44f00e403a521f8d460bc2723c2af073a19e46f7c86b100d36d60498097012a36d472381a11bdd25264a483b3125544b6268912ca1d7489c1c84e498132025c8754dbd846e0bca6dbcdbd1b6d37ee01480d302b536f690f8dfb033e36f26dbcdb71c91489e3ff8790a44b02141f652238a2a130a727ce4f1cce06746eb5067813202548335221812602540d84df181ae032428a4db79be206846db521f833606746ce4dc1833e370290ec315042e099a90dcfb502a148660838299041e0c3c12683570d3e1d92560c30f041e0a641334aaf80aa02ca38bcacd15821044557454b8e2a1c5c2a5421d843a087c39852178e62087c1d55215811e0be43d1481f89a20fd4220881f090d484e2ef85d2a423134c1fa86230881483e311843e9cc3044c7e54e4d9cc20674726416f82de055a16ec0fd05ba02ca906c1cf0746065a905c7430ed54826083920783920392902c1072407072c072520189ce11428ffc30d05b647f610882c0a3f347e46b1827f1d2147ee0809032a3f30a4c13c82911ab147de32d865518cd47d6324864f0c86318244ec89d111147ce292855d08061cc28f8c58d2277146c89d51ef8bd6182a8f6d1d901ca02541d551eb8946127c6cf51e98dfa479e3c28890a3cb17a42f68bdca23f447c21c51e39b4e05bc6c751e1821203ec6d25049899a1184824843ea3bf015c0a351dd8c6209b2021c3010cea010a3cbc0cf0405022e3cb808aa3b719d436151d9812e0c5c07251d78222044c6c84fcb80c23f2a8eac05b0069474e06880cf0eee1baa8e8c3450d52029c17851cf85f20cac3eb900aa39b0be410582cd0565472e26a861d013d472607180d104ce471e00e8080a38b1bdc19851c3839a470608e815ca37f15448dec4e508a1467626f919c9f9b06ec7e68156a377073c1d18317079546e61d18f74a36f1c543b451b585d20d7607e80b286ab0d740678354a3670abc3588eaca3630c441ea51ada35a0fb28d7c4e91e8146b686b85e4a35717a430351a990b221328d3c65d0eb5469639483768293045c0cb41458292006c0a251a38d621daa8d0c31707a5467e34b8764a33b0ffc226519b8d4e1d928ccc51d0a79465e302885110d146561118374a3271a7c38944338d5210a6214801f0865464607f80b2a31f1cb430b518d8e9a3e328c5c51d0a7d46261b183aaa30f14742a15185848a0de28c1c36306f146061b18376a2ff10842a1517d854617c418e86eea2f70d3438645418a3615028bcc23f06f545de34f914ea2eb146c29f517390ca1f6a8b8c18f22df124c2d3516d8842185a8b5c7390ec945a6358867aa2cf17c4346516583ee) (q (ReplayFast.packedGroup 6 0x18929dcc5ed0d724d428b1c6190c2610948b153b7869a0f9a808d0110e25405680a8712a76b037c0fd53b38b5229ea9d8c5a919cd4ebe097897ca75b16a451753ab869e039263cc0a518f14ea67bf83eca74f141c38553a5869e0cec072525f8cb6497a9d1c5b318f54e862d78a56a73f16c42d78a28a73b014c05b539b8e521d72939c40524e533462b5857d19a14e662f686b90ced4e5e1e98f8298f3051c0d94a618b5a28aa52ac3470e25294e52a8c7914a616ac5304c798b5a16cc63c4a558b5e16a42d88a54a72b29ac2d98c82a6ef2ef49bb8b26a72748cc1b8539184760bba700cf2724ad37de6fb8e01033a36aa9aac4d726a94e3e1d783e6a71b15ac2bf8c4ea7171d4c31a538987fe137c24d53878ea21cc29c2c74b0c7d4e0e333864f15b1273e1c389cea703026478c853d0a7e0fe409a8034a6ff1d6c92b874117994df607083d2a6f7195432b8c6ea2b7108c8ad53798062007c0a3537787022de29bac38116fd4dce19f82f490ab149401a4841908221529b8c74f0c7d316e2be857f18b531562be857f18a949863249260a6df19843ad536d8bde18d29b5c6b70c923e729b4c1090a294d9e32a86fca6cb138c37553638e861adc3b4535da6ba33129b0c2a905b60a9a9afc74b0c694d7635b8cbc98cf1ac435c8c66a6b70c1c80c53598d621ae466f4cbf8d621ae465f4f658d621ae45ae45278a4e1cc221ecf6508794d5e02d842ea05303dc814535589c61c3a9a9d03b07cd330e3578cc2a6a310dc312534f8d62195478f5329a65231b29a6c6b11f394d2e1c08b828ed721ac452876aa4171adc9054fcd80c23f329a4c34707cd4bce10b83150591159e2bd857d0ace3142100c1c50401079e07681e689f303c427c4fb781e23eda845c1152115403e0bc900ea5db1d0c979529181e24a42947c2fd251d406613f9018a4ef0bf493b51c581ee4712824c0f1209144be181912ea233135488c500d860e40327b1c27d1ec53eae17d8faaa05f041444d478381e21e0a816c4eb205d00ee01d902ca5270c3c94951e788ce479a909d2eb25d9483e26a920ea3ef190c8fb520986224822447c1cb24250ac618182b0910703cc447488189a2220a050c3051101010602080a0a68f071c0ae53458c8246aa8eec31d23b942360eb908ca1c3072c87051678d32459a95ac58f25693dee3438f7a9e530c54794534380b610b29a0c49b0a3a0fe42a1533f8c461dea99ec4e906320392855c4e521554cee19f83eaa6730c841f653378c8e089c8d55335861e09aa999c20f04d14cc6396863aa65f17c434c8612a65b059c31e4fb381de1dea088c16d04fe044401d932d02a2030405c825d1f6601d2996c03b04fe1ebc7ad8faf0f1e097405d902ca4df3ed403b512b86c60e9a7d0c2991f41392e1f8843a8fcf0b343f3477ba2561dea6e0c20904e6095a694c20d24dd066e0cd8dc11c9534766f28d3902ca34a20bbc1771a3927de50489eb082e27da992c65726494cae32b864b0cc233ca817c46125f931ae994902f18d54ca635b86b118c9193632686490cc62ada326cabd0c9a31a27b2d2dd1ec94ba61d582db1ed12ce69748b39070e2732974c381071a269a21ed2dd1b0e10f46c552dda5d24b72993d32518c6198c55a53258cca198456e5323882e104c55653218c82195c32a8c68a3eb318c8fa8c5c811700e4045531f818a030c12b90098f5a055a089c169022606740759008a63b08241838256a23b03e488e531b8422093298cc1d102914c5e3989025262b17ec01a4f1f8e7a3c7c3b4531387ee3cca988c3ab07a93dce10b8f72a61f0c1c44f408b81d2022c03a530d82020222985c17901da01d220cc04708d6180c20c500983760f6c8048150a6131a6c2fe84910d194c1e1a986a306b5403e0de900e8dcf083c13646e58dca038c373477d8efa061a982c055015d37b6694816d1bd94c0e2b685730af232ba980c01f08954a0e3119282a5eb01a497a845b08c238da954c0dd004e005c25992a9085936e60dd80f31f95066e0d0819b1b714bfe256918b08554bf697e846d08e63be297ecee708f23baa050c1a101d6028297dc72b0a854be62cf859d25ef146c2a14d459a82351422a8d42a5eb01a40338d3325b3115469b51e788be4b6241fd1e70df5079e0b381e700e91e0641f853289fb1e0427e52f38d6e1892415c82b08f94bc6077827b05f6212c7e58789000601d2977c46308de35c2976d2ed1dd211ec77552ed88e211cc77e52eb88b6119c2328ef2a5d3119423084671e094b9e1068f5c95030c0454052c581ba032c25c92c50a254b966bf84571af14b8e0088440a5c31a8c3b24d818046005c39c8737028d345e6c084a51a2d4b7e0138017085e1a9421552dda5ba11dc23c8efca5bb3bdc23d8ef8a5b71c6c44452d988b235d296bc5ef0c254b5639587250ac5358e6b18d58905720ac44952d3905e1f2a968c5e90c0918f618387d08c7318f43928638a59f06ec6c752cd8f4e05428bfc51b22fd4b2e39e8768a593124c34652c78d5202b426352c5804e005c350869f0859238e3a788e2a587037401392be9cc306fc73052c18452183295fc6a10d2e126a895c013000a44aa95ec69f0c213e4e28c8f92a57701b495d846108da381a95dc06d00ce349669284551a454abe0348067255d4ae63a6875c918f231c27a88d6a56f) (ReplayFast.packedGroup 6 0x13949c28ce31f5a2f62671d35919c633b25a8c0a9293a2d449509405244614742d48bb496a33d945a8836f01524a84a0292230e561cbc28e85a9295252ac5dc54a9831e488c39793e30a3a52a2a55c18f07563dcc15683a7077e0ebc9f18f69289e1ccc3b286ab1ef20af427484e51f5a4e1465f4f65a542488c28e8f64a9534f2ca4754a38b5233227b2c5a9177d2d4605494a3290e4a84a02818f24461cac397851d289e0e9c1d593e3004a2d449e58b4896a33dcc15683bf075e1ccc3b2818f0d563de48ec90bf09ca4e142d48b511eca3eb2a51d2a1290e488c28e85a916ad5276a43874d0e66063c83385230b8e172c2d3921725560daca4bc15b28de3de407283bd26a60ea2a37c74d2712126c2b1801f0b1e51ba9fdcfdf1b753eb6a1b8fad0edd46de8db8678a56b1d34399851b27f64ad409d949d242d51a619383e128fe525c7884f83835e506406f81c91f051dae3b59436a847508c1bf837d130d50de2f586788f2f08a416b94a71b7502a69508733031e02a43cb874d0a46171c2d3921709360d8c1b5801f07f2516c9fd81468f2f488c397851d28d102a60c792a10e6650dc3a690670a46172c2d392ab091e485ca1280a9272e1e5c0d85217a42e4f8aa1bc18f2542528c39793e3003a3da4295851d1eb250da911c18f0b4e488c6515469831e3da47ac9468a94f1f8c42b54a5891e5092a51c18f0b4e122c91185d2a943063c1b19317a89e4c5c8d0549f896e06c2a4ec41b284951de0c79476a93713a47c44c798b9a513c9f183ab074e0074012802f062e08741e480e50a3a31e2a34d46927c5423e036908ea933063ca0e5229831e48a2a4bc2231eb15256812842ca927441422954918d561d92a47c01d005e51baa46c1af036201440a3548b863a49e2a44c0d10ba5521e0c79478902b1e1440a548581c21442a41c12102bd520611f8f58a8ff0ebc156914aa70f14949c3547d847e1852a3dd3b1198d51e61b194779ed23d62a3ac75d0ec21d342cb5473a8b601540d954718936007ca37c14728b546861d591a1074d51b619386fca8d300740179436996316bc5d9485990b221e2647ccb10b5e323a671c6af19c5519e107863a969316a42d58b48991b519c6465405a2ba51a4a02946b8b5216ac5cf541d87825072a34d46922ba16bc5d15469a80a2ecaa33c5a90b56320a646ccaf0b5e3232a32c4e10935518e1089412a8c317bc30a545f8d3e4b5aa2ec69f0c31516e0d781b301f602caa2cc01d006610aaa2bcc350b563102a2ac2410c31308e2be8c22a8a72a2c1c58b20a5b71cfc2f692db24c1312e658858518950c9619282d4a89b2f5c2bd8b9aa86f051ca1b4b4f8ca22d0a59fcb3f0afe2d3aa14cbb3184715fc5c84b3996722d1c4f1837f18454c0e1c08385152d488e0699316994713842e94c4d8126026406480d724450af60128221057a03922b3cc4d0ace50a44fc9303195131366518c4d2899328e6518caf0aea3102626c56b0afe3132a28c44b0c71513e04a802b27c54196183816301de4192a26cc590ad2334aa25c73d0e7e2faaa24c06700d60aa2a23c5890b0a269aa02d43922ba5014a22cb2b288716ac5925441826a150aa1fc5ed0d5e19e2a1ec741165150ee31d863504c61baaa1cc363027a0dda41fc4f1107d50dea0c83a7286b07240d75433a36a0fb2a18c661168550be2ce853ca85b1ac478f542b812a025c1d454298b1215c42c289d8a84f032406982032441062e0c593e2a84b0da41b58034a823025404981b2a80b501428e891d031e17342d3915d093600cc9f1872928224a84a0d542393660e0c54b54218e822deaa0ec3a9074e025c3949410a8375074a0d541f87820fa2a0ec3d727be0dfc4e3541ba7be2e1aa0cc1af036603ec1015417954a0df45c35415937a0dfc5be5413861a0b0aa08c3c11f060ea418c8778a81b1d045e054058a3a063c2d384e12812150c09d891d262e174c29e8553280604d49fd9405281a251401a848f0b562eb2a06d40d281f0e1c2d589b6a81b4f8c396940b8d4a1842a02c51d031e169c270891d262e174ca0493fb28095026210940787f2126aa02ca7717ad4b2e35892caa8071cd41b485f50e6150061c389c8a7ff07cc1f553fd8d3e428a9fdc51b0b1e14f29fccbd707022df29fbc63b0c6e4fd6273844aa62f037c0eb8f8294ef0e1c4de4a6794ee16a42d68a6694ef32ac2d88a7699eb1d3c98b4c6d886e4bb262fcc6d0caa198462f4c6d99ea196c63653f38e7a2fc29f8c71906e14fbe02893ed81fa02ba9f5c7530b394fa61c689a4a7cf196c59c53e58352150a9f1c3ab074e0c5c16153e1870e26fa9efc381070e26ca9eecf270eb5307632d8c1ca7b71cdc86653d988ea11bc2318ee6a7af1fcc428837114e6182a9eac5b3175929ee28e8a7aa7a717d41188612a4db1a7c2f78610990f16b45eb4c258ea61cc253dc53d23160fe49364a73881604a42a14a5d94e629742d58a7a94e716cc2d68c8c94af29cc2d585ad14ad28f651e8c250b66290251ec5ab0b5a28f2539cc870b6629ca64bccdb0b56325a9e8c51d00b6015c2a153cf869a0a8a8a4c6a322914f3633b8fad25954e669cc8fad27894f2e35090a2a793105c2098c3aa78f380492e53c58d721d0c3b44c2f870230ba9e1c10325254f062d78a5ca77f218441253bd870228e29ddc89110b6)))) (q (q (ReplayFast.packedGroup 6 0x2d6498b4c7b819e03341e94c1d8e5e2474a5285a696b324445a98f4729592d5e3948f8c96a702a41b589110b2652b25a4c3f7089d2cee282850d23d919de2f58676950b0aa47f782a2922350e41b547b38c8a3402297c65b0cba195455d43a9815207dc1d487230e522a143b2436b81520dac297872f0e461d945a480a906d614bc39187650e5e07dc59f86aa8a5f0dac16ec18f096a0b721d4c0a9245a07dc1d483c1074a0fac19e82c3004a1eca1b5c36b0a5e0d8c59d852f122214bc1b580a90b720d8c3ab941b166e4d3c5994b51871a275a59dcb3b07022cc259dd34b16750f1e6d88b51078e44fa5a8c6cf1b62170c38883c72755227644e9256969b52741ba44178d6247a492b4369882e0da25a4c18f0b4e4b0c91681f70b7616dc9d44a8587820fac382877892231c8c8668a8486d714bc488836b16912cfe0c7949f0b4d0dae05481f706c60dac59f4b4986c652b259fc18f291924464888a8586c60dac39780a9031e169c2db9470939f00640a39410933f1abc9a849118152428c394872f031e169c25b81b10bbe3e32297c52f12210b7605481f727c60eac0d8801d05ba0fb2488c18f1ed24f8c1ba948e85b3529c16c45718e8a2f2a297c0a9031e0e9c1d583170b760f22280d3390df912d60c783a7077a0efc1e4d44f0152063c9f18f7d004a16dc072418b831602a40c794a1234207bca4643a9879206241d34369882630fa15ec5090a02039210fc5b901530da4a028bcf06d2501410f85a9196a50140548369043e33dc28e818f0b4e138425a813d1ffe2d6210fc21f06c60ea41b4940510d1087e29794ab289e14bc1d48369280a4ad42d485ab197631ec0c7821f24463da41d393e307563de42b887210e4e1cac1df8f73057a433465b942d0c9213a42728635196521a69f08b2c8a5f0ea41b494050a5e52ba2b8ccd10ae23292297c3630a5b4dd459643a986d250140548be086d30da45e9891110d214bc2968369139e0d7c397818f2446169c2e38483096a2bdc09483a890d30da4054818f283a4fe4488452f81520da45eb452d950a267c1b489cf06be2cfc5d9852d0a5e21a259fc36915ed2a161b489cf06c64e5c59f899fa72e4ad41b489cf0e462ecc5ec85af269e2e8c8668bd492230da44e7836316550da61b489111ffe0da40548bee9223273c1b18369166121a6114939323dd0da65428911139e0d7c397818f0b4e171c5a484b502520da40c785a7090617244cf83a98bd608a49eb837110d2228c3fa913d10a60ab46dd83a90cb60ebc7ca8b9c86d31cbc2e3818f0b4e12d424190670b9217ac1b18b37279a4e64356836312260da45974b4992222d242d4838713712d264e7891106c62d242c4857d13512d264e78a850b9224441b187230b522d245ab90cd269e2d4a542c9cf0e5e2a14054941b139e0d8c676872f244616ac592891d06c61ca4391891316a10da61b583690e5a1ca409d8035124f111c31a4911924e4e5c4e7836306d60da4396835f0e5e02a40c785a70b92171c25a812902762cd448e8b4d122200d424785ab161d2d36241891d0bd608a49eb837110d21fd433b85ab10a61ab48f7840b0a7a15444a2938b006a123c65093991935249e4e789270e5e2a160c7941d2445249e90b8926896b150c0d984b52681249e9cb89cf06c61ca4391872f0152249c492922316a216ac5a649cf983a52ac9ac947707024d64a3b8a85139d4d665429358a79f1d4c39893158bf24c5260ed3cf183a02a410f8566a79f4ad460e9397150a063c1d583a7075e3da4a3b838517b22a7c44e92570caa4f3c5ea4c2f8bf6098431d4c1d81524ad49cb9477150a063ca5483a7075e159c617889d24ae0e0460e54ab843e52aaa3bd477150a2caaa5cc18f074d52de1c789bca96b106c2a154b380b610b4a3cc0330499267e1c3899ea7d3196c5464b5fa7d22c82542d4af043e52aca578b5f28f251dc0c78f69074e0eaca588a850ae215f45d84a85a9660ebc44e838524ae2a1432a93cf15fd52ce39e82290b522ee47c183850caa2a749e78bbaa96316a459354a9831e52a2a57d4af29614c5e0c79316a96352c40c785c9295152c6a559478a95b506c59a4b5f96be52b410fd44f031e3da49f183ab1ee6087a5afcb5f295f063c3b3931696bf51dc5af92178152506a5afd39701522d7c0c785c9242d52b69cb94ab831e485aa54c5cb2341485e1d387370a3a488c3ba9216a93b08bc11e8034a9333da40d28376a8f316a4a3c53cf9ee64f3aa3cd2b5177d4e5e054947917ad087e0c783ab043e00cc1d383bf0a46171c2d382bd1ef2126a676c18f256a1cbc1b5922320ce172c9cb80cf19d9525e35084c6a8f316a40548bbc99b333642d48cb8a8df1b3c38690d70e154e1607b86f705fe3f8295ad499256a2df49ac8381290e4ad4595535981522f5a95ac5a90152521c9bb4f838eb63c9c6dd4f6596f20e344dc4c79882e104c61e4b51831e147463c85a722b65292054cb51280a2f3c5a880a917a5062e017818a81531ccc0c780a90e9a17248338523242e171c2e5906906c60dac95594970e66148c0c7874d242e0dac1b185c70b92172c8349067272e033c7c1815b19da4ad4a374ced84065232054c18f16a21ccca0280a9283a51e43b294a924461aac395872f1ef2513c1d383ab27c60ebc1df83bd055a3dcc01280e509d2) (ReplayFast.packedGroup 6 0x41403381d72095543e04b831501c9543626883f50871542e08285dd260554260358067069a0aa2a83c6c90d1d5406a80891329f64a844a25505916a0dfc494550381de01e2a80c0dd01b2174a8a0c729031e45027f5c6730dd1079607681e51fd601daa7fc45b1de153f64a2891329f70e1c45a52458f0a491238dc3610e3553e6a1b8223055a0bbaa7bc6a3068e1c32a7ac32107cd454634e9150a9e718c46204fc38ec63f0a8e2c2ff238944be0e0912ea94b1a5ca5254f1815a446a8b6c6a522d9494e34d9252a68f04549a3529589723e62908c28d25293f1e0308fc6a24706f48914fd98c4648447ec825ca9df11b401f8076a5231f3c3c78075000a096288fc167252211847ad88750022000c88f4e61811a3982a76c343046e0aaaa75c345066a0392a74c0591ed6050aa73c7410af21d6aa72c23706e9538e08583eca9c328d42d88bb8a9bf016421554dd86ce0ddaa6dc1091fe95366111860ca9af07e462a515997060e344e143e1864e0f8236ac6d522b1535611b8f58a9a731543bc83e929a30f9c80ac313240931561e283c301c931160fc83ea951f405438549ef93de16d462a8c450b0a32aa4d4c9a9070e0e3c54749a993520e144c654cf819e034437554cd81be038437554cb8126026426254c9812a02642d353aba42635dc9d58d8aa98f3d241555069812a02640699068a7171124368938aa95b1c9c394812681f303e405946118be6107c30854559e9606d2a0dc1f722bd397672e8eb707be399a9fcd3f916552d7ea56941b16bd255e34f842728a9232646485850b1222f2464c8c90b16255a92cc5ed24b153163178730a98707dc0da49b1876626c2a60c5a70b8e07440725457a8ae16a42d78c36a3f307cc1f6457d8afa47e295ac427256952fe36386d30591477e0da81b1022e477a9ccc059028d419e8339399006952f60e481aca977155c88254af8a4a1022a55ce8b1b1609d474f5351848e4d42a54c38f13653a8e0da81b102663a8a16ac2af05a9529e20f851f0a855296363868ea89f063c0d845278ea6149a751c09500693a1e04a8097075533be98b8710991f33bc6474e818132513a6e8c05906f537360eb83a69b8b37147518dd105a23a1a6e2cdc5059a0b4c6e64dc59b8a0b3c7404aeb87662baa583c3b307352c1658285a9160d0d4e06580db06a5528631c888d1ea551464469450a91b038ca46549f861a0c4c3475499861a0b02a47c5ed0d72391aa42c0cd290952360688352a8ef0844163547187062cd26f6cded02ea059469c5453839a04740ad544f87f200d2a26c0e3058150b60a98009109550a61a382ef07d6508e18b82c8856719d4159541d827a505e2a194058e5e0dda2bed4290b0a15f29f4c5072321328e65185a6a7c30c7c37753df89ca11329e6ca9d0b522a7a4c4c39713114eae22c8d7ca1fb43f487a8710a73314ac0c69397a8ca169a559c5a9156515f65c68b910afa2e6a9a8cf2f26724d427becf7d170d4e4e1d98b60a71b219433c537587ee4ce254aca95152d4d660908730a6a304cc1bb534fa46e184a9a5c6930d9a0b029a0c13300694ce61b2836700694ad620f92b4a62f033c06886eea607136c28852f18dde1c42620c31d04cd160e2c189d70b1231022c1c5830afa276a961c06325e14ad609e92b4994f329ca0c52b5a4a20de41b28034982f14443874c15982e1ae460a4cef8b5216ac6424c5b9e3200d409a853e989733bc62d8c4aa55302b42615223936a485e2ba89ba96cf0ecc5b351f9a89a2ef2677cc77199e15ec67751eda8961d6a8f4c4f11e1939761ec83db1cb9469e3aa8730a27b2e1c86cc9c707122a927ffc38d0716261a7cacb89071a27227bec3b316e132a66548ceda3f20a5c14982811aa532a6a118a8a8233046408d87308ae31cf42b84ca7839606ba650c36116d1313e08b81b0983b13bc60e4b5392222d4a60ec40f0af63bba5a9d41716692446981945289770ef486c42dda9320dd20c5c36b031602a42b281f70bca063c16e81b10e4612ea2c0c5811221062e0c58b53287232925a9c0a903160dac2da8b3e914715fc45149cf8052273a59fcb3f0afe15ac5c74b3f971a15d45d849efa71a31142ba8ca69147162c4f7418b9146062ca564925895e1d920c5d0a3043e0dac2b2818b0a3a4c5c60e8ca1255214f20c5c21f06d615945ab818a8b0316044fe856913bd228e10f94a0911b1d4c31b476d911a228c3b645818b0215b46274911994e27d42bb8c44914716042b68b8e911b32a44fc857718911db64f1856913fd12d60c791a08753451c8a5436b86d61cdc4888b530eca12d449286ab075202a40fb8387070a457c4c343a9875202a40fb87371f2a1634a1e8b3707d2457c1d7876d1146223492b91a727d12496054836b16a607dc39b87650a3a2cfa25acb5301520dac39b8765124a12d435581f71efa02a40fb859319d93de671b8d3308c238ca676d15f138e0e0c55244b5815233b42c98945096924961b5873716a61d9448889250d563de47cac0a903ee3df62f290e507d93de6054836b1222164c59a4925924a33b605487370eca07dc2f284b9233124960548593124a12d660e84b499a343c42b14c1d8e5e456c0c78c1c96a72d4c4888ca497eb1cf45fa4ca5a7be2d7a650c18f0b4d2d663558f9883df07bc0d291a096a72444a568b5316ae)) (q (ReplayFast.packedGroup 6 0x13ee24f84fa9257013c040492386860d1c5a94921860a476a48fc1932255246648c8e7f052e352a48cc28b051a356248bc3ab039e0e92483c9b1136524065958af704522f3a343c72d0d0e4c4247fc3b316d123e6091819691ef358c47c8e7d11ee358c47c8e7d1a9923e66b18289051e09dc6a948f784fa352a47ac697293e1b3438641739bca05cc68f48f388c211546bc41139caa3b747218e7502263772472c46b1ded238634b90a2918716c42d98c7c9173146c61248b3869a0aaa309c13d282106b604c80972175067eadd8093012a24ac91f88f3120256ac45988b91246248401086630c9206b447c891f11ca17bc0cf8613055e241a45cc92b0042240492088b3072a56ac30088f3125656ec47a866311c208fcade8378916722cc4b8938d1172252a459c9012b5623cc91f892b2b76035c06a8093012a245c490891d00424a8c46188e51b7e067c4598675123237dca1583c10dd523860498095035a238447b8db511fd243e35295c2920323ccadd89010cb619544b04901ab7623cc4b6866112b523d60498095035a23d4487819e91670e3445948b9ab7625c445c48f3925623b2478c093012e1a8c6de41a18126025c6de419b83360682476c093012a247401081ad11da16c42d985ad12ca37e44b348ed91e216bc2d488ed1bf223ca47fc9012b5623fa6dfc099012602546df8df2a47f56ec1b7923eab871084a6555c181ee473a45cc38d1171566606a80d307aa4622495c92b01a603240fd80950132169c3979598925756ecae081f712560e3445b55c1812a02642d3872f01a60324acc8202804324740108093005a00a400c802b02863a8c0a3506981ae41a29c6c97111d13866394872d0c6919c616a82af271a1f6a01cc0390ce238644318792a5fb119c97e4e7d85060a541478e7cab7f1a9462655bd8e5e5322addc947247a1d72adcc0d501a623a41e553318e524cc28d2d1a50eb956de6ca86031b3d48f604c80950e4e169a6adc0d701aa026404b923c9aa3354433a8d5aab6b14ec2175189a85623a24b8c097012a46224a7c3c111d1243e4878971055e253aabfc74f0bee55faad9c02d003224742184d4382d2350a8b1c6a522c54bee21092fb22d956c632d87412b5d552e01885291853552c2d34a3f985216b451f55afa7ba4972ad6c65b2af14ece35886550e7a1d6c20b94f9112129ae9d98a6aab57025c04c9074ab5303f4058519b8e6a466aad3c23705dd569632b887cab4716a45eb55a19ff206d2657c5ad195d567e2418676ab3b1234346559b8e46566674388e8ab2f139c82e4f279e4e4d12acac0550985564e1c28b2a96a71ccc39c8b52ab230e144c94fb19f621812ac7c26d05412886535812f144156360ad958b805e09b236bc6d70e19562636994da9f5303dc7d454d186c20abc1ce53fba7f6468aa4dc3c129363e24a68941ea9f30c84a7c55878aa23d4aac2c31b24f1560e1e083e6ab03147429f9319a632169aabfc6d90c69429e00e90a6aafb014405b557b8d4e091496b49ab94ee26aa309c23b0d4e184a80ac4e9202937360e88dcc9d231d3c36c8636933f192c4cf4d639d22358c6a74e919d2209ec13a8e889d2339fc1438e9081f3554c1438fd08093012407c5579a4be15fc9ee5577a4621634abac0590a7955ce3588678aabf13a4aaf54a58bee529230cc6a50c3155c632086b70e86145aab7c507097d55b63639124aad7025c18c94daaad30c1c12e556785960e541604c2f8ea630bca918034849f3dd4161918122ce093aab2c31b04c94cfe26a933e9c3303a403c4dff86320b226fac4d908a11e56208860483d718843118e188343369c6fa819d1bfd03ae32f8cf8808303ac0d080410f2a07aaaa9c03d2aa5558e14a807caac300f403b555f863e1baa69cc16902f205f469c529184f64a42aaec1190281556e10e82c0aab306ec0b381e4aaaf11942338e16aaab0ff42164fd19fa20caaaa9c28700e955463b284b921ca553e0858512aa9b03340708512a80f135ca034de988c237a2aa4c01b2a91552e0e88196a56307540b0417382e607646f292b09f530bfc7d491c4a39f082c16691ceaa9300c4216436d806600c41b6554782060fb21b6c36d2049410e0dd904302a1551617c8330aa87082412c4a75820a0222521c69d2145260653a898103c6290aaa0c217062a0992a9fc103061e0d6aa0cd419038e06baa9ec04b028d431e0b0815f019a431aa9dc4df07fe114aa9cc61f250a1f4c431866aa4231884908809eaa6f44dc04f9535801a004c7ae553387f25192a98c69f22f554be35182eeaa5b04540af552b863a09aaa94c1d302c14d4e25d9353229513ee26584fa908b016c1274781908a102c3c05527847e4e6e9cd8374a47308fc34f92390c25549613180e4aa4717e4223863aaa4304f48c5551f8d36428a923c6b723563f7c42783af10f6491a43ec4f108221bec43e8604aa3b1ca41ba5355a416468a922c3e5248a2242365d3550d961a32a8dc85b1149546620b920b875e53d2415c82b0eb545f61a6945f0e261c3430984dd22f93f7e9058fdf2689545e78a82a2a9f317ac429886b29f2181a280c6b10e7a0fa41d791a3114a1e14280439b90020e6aa8ac05b1d013ece17d8fb2a09f03dc827479f80be1e7aa89c21b04d1092612491811ee9544614d820f04c9106624f8418a097) (q (ReplayFast.packedGroup 6 0x1e243d3815502ae00440618438872705c41c984cd08ba03dc21c800d1f9a364c8868da8872701ac0b88da52422030c26a84d102ae36ac6d187af063a0264a4f88110fda1ffc8948d9d1b260f641dc888307263eec39e8516a42315949438d9f009e36a4231950d0872368c1f792fe8c0705c417d8603041237046d5931f0f9e1f4c7de8f5b104e1e2493a896102aa055c6c88d930022000c05c81c3012a10e403a8d9d2ba2343c18f904b1b49206e1ca83d48c070bfc26a95c50c4609743e787d31eb6209c971815488330fc4ae884cd033e499490886031b3603dc37c93bf0c42365c18e95d709c6368c27d881b0831575e08080672405574e0788078a77f4efc04f5211a0fe367c1f895d1099a02146ca92112786365a932d07f1b3e0fc46d5885f0de6366c04292651b2944368868d9f07e2575a932c28d2b9544360cf810100ce013caeb800d00260fd46d1910d2ba6138c93286211b2e0c7490152658202574403384cd087e151c2a48d8f038e021c8e19265202a42fc1378d91063a366c6ce81c11b2e03dc945510d809e57442668dab0c3a443421f95db8a8e15249588d8ea21b1bcc30e8101104a2184874910cabaf5744aeb8dab10be18748e586f31b362094430910d05020a346cb95d99f423652aebc1012ba21334ae9809f087218842a385491b2e363c18e81c709d24992ae9c19f0202019c4128faf09d2575cae98d9aabaf019c80a55d581ee1be427f55d38396039417b8319063a36646cb820d0c4209f412c55d188c2115468795cfa0fe367a138c2cd04e20cbaae6c29107b25512949c0e32a22034426c84d709ba36846d18dab2526366c6d483f51b2a1bd414490572b9718746cf95b708b2472c9dfd3bf0cd557261f9892b1b3d4b9e04792e6ab8f36648dd8d90ab8b09f46d455c381ee0c2413d8461267d501e2569406ab7b019c08295bba17e569e0cf8da8a93f13442668da31b4a02648255099895a367a3dfc6ad064213943df8f5d01ee03cc6d28d930bc2426480d86a10e191efe27281d70dea187c13e82fb23b636440df87bf1b1d476e8ed8d9915021f4c40986c10cea4e162d28da2a3b713940eb806723b204046c981bb1b1e157c8e14ff18172187c13e8a810fa6204c129867523b6368a446c6f504fa067c17d8063040e002c0098005041a366418b82c305920b2c1d1832f1b221fa47ed878d239601e46d08d0f00da0c5c27281d7209647646d28101099e4e140dc8d9284a71bd430f827d033e0bec86086bf09aa133c26987671b4236946d181d704a600141068d99062e412c68780790f221fb47f883d284a70ffc37a861f0d5a09f417d825304b21f4c431866f293e343c7998f372b0e156c4468da70a7e17dc4f7549f8fa6218c3378fed0fd20cc47de878924ef0e34ab14f5d8dea187c13e82fb1eba023c046800b1b3236447b1825907460c5c16587d3058a204c33986c09ebb0bec0318f5d0f463f84103820d108e0b2c6cc86c123723dd4339839f27c5476e0db80c323b613ac91f91e11b2606e47f4523f89be01b437a861f04fa0bec8ec8d99041a2a047b187d31f7a0b3440987891b2a1b043399389095a367c8938fef1a1d476e6d2885f1b4206dc2d28d91037e363c2af8160a203369430d82fb217640e426684cf1b4236ac8508d9310e6363c2af8f52a17700040059100a143186c0e584e500da18c46cb8da905f609f40cf90a1225203946d281011a1e11e489090bb1b45448604884cb207142ee27281cb00da36a40cf90a101ca040468786311b2e3d4c2af8fab9f56363a850cda90c62365c13e861b063e0c643698d9d1b322a047f687e91e8a369437c9276a13303dc7a28da48fa3363c8f187d09fd316946c84f7d9a161d9279ac15b1b1d39fe42f8da89cab55046cc4e21850e365242fc2930c3a117c37b80f7099a217c04f8fdb1c41217e37b80f708be133442f8e219072388242fc3f11b3e004c00386f705fe03dc72a832f0596187422f84cd0f1a3fb442f807904b219ac6878d970c02013c73f8d95059a36647b98673223220b441a8e209cff0a6c82c4e5588be0bfc26687e90fca1fbc7ed882d107a472c88c904f07de0fd4339849d28ca368a362cd9b05fe1bdc266826f01ee11846d48e551cfa1fb419782cb066249dc1ef8d9d1b2607243624e7d904a1e448e5800700f11b1699f8d9706360f5c107861d10c2211c335866f0d8a18041c6876722420f446cf91811089395603782aa9c43413c2d584fe9c3b0cc4709c3df1b2537de0e9816102b6155400d8da708ba11946d28df39e6a343a477c4cd09aa36946d590bf0eee23bc28590a09bcb02146dfc2731b2936f60cf86f30dea36946cd831110ed028e05181b49b6b1a8492a4c2381ca1b5426d870e93e327c46bb84611ddd27c622a845b1b09160e2c18c230b1616144f84d6380ae050a6acc6a30686569a6a9cb7f07662daa5b6cb8107662db22a7c5570a9e1cc2575caed15d62c0a6a3c55b0aba086a68fcd1f04d5241e48389c89a5b34b46a3816d1c4134b60bf8d2c9a9b3df45fb4d4b81da3fa268fc6e7055531f6318920096a705e40b68e1c936326c470984a51b4926c6254849f1b4525b6078909909f5259e1ed8aaa92cb139ca7986310066114a4b0c1bb0a92055a4adc4cd0bb2117427f494b803e113241bc49f09f619d441b882f0909) (ReplayFast.packedGroup 6 0x4c34137819f00ce44a406f885d1502363c3e988271c96151c0b0485da07e1f4c41385491c9503de1298d971b52067c0808067221a36842738ce71b32480c129930d04de365c6d4831f062636746cd80f70df24a3c336cf61207d19a612984e7261a36a40cf81010cd2363c82e8fef06260a8a334c2531b5241fc6cf846f02023fbc7a495b7003e43d4a30817113b9094e83f8da91b2e36ac30f8309261a09bc6cf866d0cd2369c23790c9053e366c3ac866f10ba3ef4416956904b224946ce888d0ce6094a334cdab0cda367c6d48d970c3e4c3413790711b2a56dc864928508d61f4c6d288630bc619a43ab92f88cdb367c6d48d970c3e4c3413786f51b360a7c6ca95b7250a1f4c431866d245f47046d3466d88de1d6433650c99b2a56dca9c50bd803e020261ec01f1e91020e08090bd010242f418d81c90202019c137829b1b2a36a40cf8c3d01ca368404184dd1b4a106620c95ce810749940418da4a17b0c6c0e48067003201340278d951b3e42f4137829d1b3636a461e8da107e210646d294db1b561bd4ae550bd9b520c6c00e8267009e367c0268d95187a56dc14694611b42116455a4c3d80ce04040e4819f0636039426c8da509ce36ac37984df1b4642f4388907f1b3e13048f5846b187942f603381010392067c18d80e509ce13641f1829d260e1c2ca9f5091a17a055a824d19d1b4540a62398f4b889a0fdc6cf4ce789ce0404033809724b60c646ce80e520ba0c1c0db81c51b1e364467387af10221fb47d78dc11b2a08440428d9b04f20f6412e83b9076e186c3b383950dda0b0437882cb0659339e93a85471e96312e00f93f4950f067c310861f1b4242446d549efa192363a492c27901ee369405d825904121e846ca44fd872e061a24ecdab0dee133c07b861b05ee038c2a384fd1b1e01840e187bf1b2e0c546cc9215108e1b0433a8da30aa212723dfc1c300c21efc4108fe71fda003c12f47bf8012002c95644fd888e42ba24ec447055a15ec6d585470c36023c17b80cf0abe16d42d28d8f1b2201840df87bf1b36127498194651b4a19cc37b80f7245d127630d85a51b221efc6cd8da7011e0bdc685849d09fa24946d247bf85ee0c3c6cb820d13dd13f60df80610dee03dc3df84fd0b0e39824f7c25f0f5a49d23dfc6f7205115ee6d580e3019e133c26a8da51b4215446d3857b294a16d428a457b8aa245d42da85c92102312c35e89ef18de339c2bd8cc682df363c061861b0a8e08346d3816f1b3a0c446cd831f1b561d4c2b18da90f7e3fc423d8d0e82df0bdc06781c304be1f3c7ad816f12c33d24687478b8c36369c17b804f00b6343c6ca91e301e211dcab087891f7a1e2c6cc83151b2e09d4aa1478b9b2a186c15695dd1b2e0c3c1318d9b05da0b341438a868cd714546d24303811e18c46d080651b52039c06880cd019e03241818d0f020a04049718da51b26366c26686f905f20b341448fe1065e1fbc41e8fcd12b6369a181c20b044618c46d08da90c36039c068803d08ce0a3c03c912d0f121e2c3c88da30faa0c0c3e387ed1b360be416691cd045a0cbc33995b70df20fe46d284ad09350c0e0858da5060613342678da10c6236aa181c1071b26042c6d280e701a2033401e861b011e342c3358da108c24124ae985470f1e1f0c4b080c106060c146ce8dab0c5218bc9ac8d8f02ce1ddc84685d307ae17540f4535982ba047c9ac496180be225c4b0884a8cd7041c6c9810b1b4a034401e808f0c6236ac6d4830508f2225cae98d8f0abe186c11187890f223ef443095dd1b2e18c46d58da9051e11e4379866b218656daaeec20b060209d412c50318206343c0838d930216369407380cf2bba365c81895df04d940c607381031a1e041c6c995dd1b2e033c8188da12bc209b2818c1071b26040c68781670376023c02f810b1b4a039c06880cd08c2447cab085470f121e4c3c6884b107a47541828d9d1b5642d43bb86f12062174aaf0c03301a21132aefcd0b099613346d18da11a8e54eaaeec1bb0602406279ac1671e6941ce17c82cd01f241cc80555d7903a3c8478a8da10c3610fca86c4671b5150b634485a6a37701b48dd53bfa032365a8ddd385074613940eb91d901ce0c5c030809109961e9441891bb1b4e42ac2a88d9f23d6112c1f98485006619cc16451bb81ce01842658091018e1f0c0b585d903d20f5c8dd531f8a8e402498f861f1b514c7e184825ca5ff003c12c4dbf84de04148198dbe906b20e441a87ab28594b8e033810301c94a1e23084651b4a17746d35211872a06640cb51d5811e0c0c410503d85f60c046cd903d1b31471e26e87770bba174a812d02523a9470683f8d9f0bbe47046d08101238e36940448fef04de365420c8da8a38f542c7a193cb25f147068df855120973e1c2ce4fcd836e06ec0dc8d8f1b2215548e0496183722582544c6211b5125866c791c31b21208e01e912c8fff145c8e346039b3236546cd82ed059a180a28bc0d10a2d180e1448a888a2f00cc6858d47089510e6107829b04cd0e4e14286031b2e05c421c839305ee02ec06080c505f2055c6cc8f5b042e1e3caa98d0f2422369422e843f0c3609b221cc06b1046209c7ad879324ea25840aa81571b22364c00180b90386025403a8d9d1a1e0c6c080904b217e36a49328da48727180c6cb81710726343c07784652aa6))))) (q (q (q (ReplayFast.packedGroup 6 0x1f1a07ac2191b4a03c40bd8d97036e03dc0e381c91a1e363c9ad8d9c81e303c407a905e84ab186c12a89251a1d2a1e10882db058524961168da101c2033461e844c84ab186c1168da102f6365c0db80e104aa11348ce83f71b46367c048803f04fe1e7a12ac17b1b2e0c1c12a87c79b3a480c90d892484b709fc3bd422d8cd608646d284cd02f6365c03181b70396364c07a81d703a236746c891d7060e02344108fc71fda059c687817b1b2e03347f780891b2a09bc98e421982f6365c6d48281045a08646cd8da913de343c0bd8d97019a02146ca82090f8e096a116c9ef1a1e020c6c987cf1eb608b46c78169150d1f1e61e8ce6845b05ec6cb81d31b3a0c1c0e68d9113de343c10c8d9b010a365410487cf101e1f2c3e38da90106364c0db80cd01be415c7a483db0f9a56dc00e8037076e3664ab3822c99cf186c3108f371b4108660bd89ef1a1e339c10c83210545339e0668fee843308644f7cda902f6365c141910d01da364c0e381c50392363c6c88d9d1fe227bc80687af1eb600147d7878f19ce186cab4522f8e0e145290dcfb500f9480e0e481d31b26059c6c7510d82f6365c141910ca38b0874164510d82f6365c0db81d503ae072c6c7910d1b3947061648395030d44369968d9282f705ec8868d930106071c7dd8d0ea21b05ec0b4866aa19303840668514a18303cc077905f9b26020c687417b82f61e9c543c1d7150e367282dc6f10a292a1e0ea81d11b1e475c889466b83aa363a0bdc17b036e1e243de87e5150e343c041829d1b26366c1ef80f303d2175482d817b1b520a746cd80831b2619ac441904783ae3672335c0e1019a1bc437c866a93bb0bfc4ee4a879b5205ec82d90471b360a646ca803d19ce4c2c03d8d9308ce071c6d08d8f0c622a1c6d5504782f6038406f80ef224e558caa98d9f08f6119c6ca8da71b421b9c31890c31b5615645438d8e99cf01d403d80f108e6119c6d28d9f1e7a36824f7c1c7038a363c7df8d90924b07240e981cf1b2624946c7485d88a2368210cd05f1a1d05ee0ea905f1b1e343c7f8821910ba05ea4c4c1691b25086606f82651b2607246ce81c51b22416c10c82171312366242ecd0f20b603b40b389ef1b56411c1078d95007a01d43c487a719ce06dc0e7885d23ae054a4f7cd0f02ce03b40db8dfd13de0004001803d1f8e365417f8fa11b3527be0b3905b01da06dc4f780750012486a4f7cff100be416c0db80ed20423e9c6c8830b039e36720bdcd0f02f627bc6d450bd81c203349808080a0b709bc82d826f20bf0334044505d8526366a82dcd0f01be0994107828aa08f037c1338da929e6368406690471a1e119c4c549ef83aa075c0e58d8f13de364a823cda901024a0402694612b6e264a4c4c3ad131105ee6d391e302f6071c6c94ff182f2364c0e38fbb82da363a6fec4d509a63684ac38da2950f075c1378d9d061637f4041829d1b2636a46cd816907ba1bd407983310fd21eac7df8a869c971e243d391129bfb343c0b68ce70396364a673c9ef1b5124967e48d9081f3343c14a8d9d07ba0bf407689251b2a00f407c82cb059a366410b8f211e2a0b0c6d0861b0d1244b46d149ef9a1e03b44f78a8783a236424f7cd0f124a365401e828f2041277637a8330924b07646ce8fa11b360f941ee89b2911b430c6cf481380da067c07291d905ee0c6c1888d991b2e366c047820d150e0964077928b0fa63fc440984792182369433a923f1b45218e0408d0e90bb085c6cc820f1b2a00ac012885d060642fa42ec2171b32083c6ca8547006600ac012885d1b4215246d384e9217e1ddc0eb9031111e471c086485d89ce114a405c3051b560be46cd830320611fee0cf87fb1b3202ec17b810b206a21dc26e84d71b4236ac6d1861d1016343caa08fa104de208c6ca480b853a55023fdc2f9060a366c6d5810b09ba40d23fcc103053a0c3c13380811b5201340279461009e0134adb8d951b1e020c6c9829d02d20a344c9428b851636523ebc4cd007a11e4ae98793107a03c42748dab0de6411a243cda307ea121a3e0c6f31b51175e18e84e70dd110666cf83f12b950ee614e83939cfe366a196c0650106364c0dd8169099a03d41968d9707b60ee420c87ab0f820e4a20cc0831b2606ec03281510012475c063809503a20bf41858d9b1b56040c82d43b98106364c07a816903761f0c1c9c5d703d10cb61048273060e095c3e78fed1eb620840048150810704046d480f701063684196930d0536365420c8da520fe367cadb84590726369c94985e30a2218645c9439381ee4c3414d8d95010636841968da9083236940cf810100ce27bc2a483931b360c3c894408381060cb61378da902020a34129d0331b29020e07b808320be366a041c1011b52067c07b8253077236ac0418d9d0dea139498683d901ee0a6c6ca80831b3a0bf40e3810100ce543c6cc8dfd059a082c6c8832d0fae0ac21dcc31d2b2d094e07b80831b3a36a40cf81011b1e072c8e084e51b4e40d46cd83b907b2094a1dcc0f700ce04040e58da9033e039418e8dab206a366c17b91c11b4e020c6ce87fb0fd21fe43d3880b0396070c1ec8171077247140ab87671b4a151c2f085d28cd342f479b425382e23eea07bd22f04a636a40cf806701ee36943348d99063244a2334cd971b5219a46d0862101ee369483f8d9f08de) (ReplayFast.packedGroup 6 0x1dfa182c029004602fc07281b91b26478490286c4860700bc68582f7066e0c146d5826d0606363c08f812113dd0c0e01482f7004602fc18183051b5600bc19b826d0db603946d486c70db209941a78da10182043c2d087b11a1e05b40a9c0bf02a6151c2a485d31b4e177c2ee810d0696256a3d8c083053a04146c98d9b1b4a05a437c845f13c119fe05f815102b2151c2a485d31b4e177c4c445a180520bdc01180bf06060c146d5802f066e09b436d80e51b520994137861b069e368406280bb0062006c3d88f5b104e1e3c3fd845f013e001c1fa83f100f2368c6cf8d0f0cfe16842d2916f085a544496b47fb9b4a478408581051b26366c687816708ce558a182c34f066e02ec17b802f0d5a0bfc6cd83051b461a2e6d0826d04ca3e8430d826f045a365468788231b510c1617f8d9b060a36641858d9d0d5a0d3c6d08303066e0bdc014802f017e09b41328fa104de08b46ca8d0f1b5255fc34587fb07a64004a568da506961f5c879434f866e10c46d5830b069e3672218c02f23b90d3e01482f7004602fc1a78da309be039419b802f060a0bfc6cc8d9b04ca0d041a5883505810d3e2418303066e0bdc018801b004600a401780bf1a1609b413291dd0bee4494319826f1b56459c34a869b0d3a36a418582ff058236746cd94251b7a21dc7d0829d0e6236946ca8d0f1e3211e401e896d0862367a181c337060636ac1828d9905fe366c7b982df1ef90c0e274833705ee008c014802f017e039467382c91b320be46cd834f060657621a7c6e9069e099a673c02905ee008c19b8031003600bc68594250a562c3613689ef8c52531219bc2f7004600a401780bf1b2e0c2418382fb060236ac6ce8d9b1b3227bc0728b0d05860cdc8e94b0d9b2e0c046cc83071b3a2c341d183091b56307e295942c961b365c17d8d9b017e00a417b89ef060e367401180e5060236640178f75068a0f2a4f7cd9713630c244b3c4e91b5524961848dab017e137481e47c78cea36620f4c4cf09aa134c6d28da11b46026443b4011863a00f413780f1017e36a40cf8479124a01e481a87890f1e041c1a5881d0f4e1f0c6c9817903d2363c4ad80110f8e40c478a8d9883d3364c0bc80f1017e342c8468d9d037a0f6c7db81e91b4e17542aa85d30ee20c74878802f023e0484946826c92b702fc8898d9d079620d663d918125422d7a3e0c1c30f1a018407891d51b32025c3c4881d029602fc00480110006212c18382fd1b2e366c3e08d0f0f8e4874560826f1b2a36a44929035106a041c6c9492589ce1f5c6d048358f1e1f0c0e1816707b6403c3fcc5ad03d11f1e30d863110e236823e0c2170ff119ae0e1806101e200040038003007a05446ca87b10f562b04413861b10e236843188dab0c07133c185882089ff09eca81446389ce02fc18995a725c50ace0788d971b42082494187d3107a020c6c987c112b509de1898ff484ab1f4c7de88270f12027c003807a845b0a7431c41eb9b521f5c6ca41d5860a0aca0e6c4db020a07346d385dd0a2a055c6d080831b26019c05f8da9033e03940ea8dab0c3a07ac6cd903521ae0cf419d8d970c723674140896683d736a40ea84db020a07346d385dd0a2a542c35083210e19075603384db020a02fc0cf80e5039a369c2ee85150106364c7e681571b420c7418c86d51b2e36642e9817b0c422a042a385552012363a0e6c10509b6055c6d080831b26019c05f8da9033e118c07281cd1b3603cc0ea95bd063a0c646ce8d971b3206f41ee817b0c422a043e78fed0f861fa40f495450baa416a0eacd9b1b5204146d08dab0dea075479c90331b2a0a2420c41d59b5236846d5861d1b36019c08280bf033e03940ea950f0536098c6cc82ed1b2a0b3458641d58f420a8a0e6c06709b6041405f8da9033e03946d080831b2640d486b83131b2e36740f5863902f62adc19c83db183d055e6d4815707fe0fdc6cf81cd1b4a13044d8846b13a907360ab81051879055e27280831b26019c05f93df0896151c2a8855f1b4e363c0ab8d970c6236ac6d4819f043207346d281052a4a07520e6c4cf0399086605f82f705fe08620eacda9033e019c05f81051e7240cca87903528c256dc30141cd8376018407885d90de611d441a84fe82af36a40e681571b4a13940418d93017e067c0bd81d505ee0bec10cd2e31b3507569ef861b09ca112c2a3855f1b1e06ec0db8d9d01e24b9c7308d99237636420e6c0831b261394225855f1b1e06ec2a393df0c3603146d4817b212106de804956882f709dc13e8d95010a366a0abc0831b261394225855f1b1e06ec2a393df0c36019c05f810502f636ac6d4819f01ca055c18c87af1b323ebc694417b8106364c6c781bb1b7e4c7a05fc9ef1a1e02fc10c8da5019a3d240278d9f08d636a207ac4791b5102fe10c8da5017e132c6d1822d1b4203d407bd5871b4d03d610c8da503ae36740ea8d8f0396364c0e891d701e217640b583db208502fe82382191b4a03c412a80f51a1e19ac0bd8d970432369407880bf036e0c1c1168da10f7e227c2a3826f217902fe10c8da501e208b46d0817b1b2e0384048808d017e368c6c883ff039a073c6c78d9d0f7e151c22540f581ea364c10c8da501e203dc0468001001236440e681cf1b1e36740b3926f222503de10c8da501e209540bd8d97036e36a41419039060e)) (q (ReplayFast.packedGroup 6 0x31e07980770306070418e88230c36363c0df808d1b420184181810f004600a405f87a30f4a212c0638811104e1e247ad84e901ca1fec22f809f07ea368c1d687670cfd0eb689783bb1b320e5434492f2838352b470c86350e56049a0b5c4d91b49055637886f7216a36aa08fc03f12da4e1203bc4e5003601dc6d28df30062112c2a8811f1b364304018844b01e6369c8f181551eb61e3c6d4847b2ac5047e03b8da5006211342258023005202fc0e0810b10ee09dc81d857a80ef00c4226861b089603cc6c7830301e215446d3816b1a1e0eb40aa91e308ee366c3d78f5b023e3ebc3c78d9700ee001412f416b8106055c0b58d92875b00c422585511b4e03cc0aa8f5b23c611dc3c78323a182558c6d4411f817e0704187811e856309ec27f800504ad05560798d8f021e151c2a891e302a9096e14190bb113d07060798d8f021e00c40e0830f06220c346cb8d9d1b32112c22685470c3649ac3d68d28838303cc6c78303021e008c01480bf01ca21dc97180e7020e36946878d9302ce06ec0a88fc71eb600043c780f500ed047e0f484311b5504763dd88110fb21edc7f6820d0562095c191908481e703cc08f8dab0626366c18e8d9704f20c646cc903f01e6047c6d5811d1b220c7c6ce83191b320e5c0e0810f024304843e5411f81e6047c6cd830d061e36646cb825b0f960eb430d8d28875b096c3e580f3023e366c1878d97061a36641d680a11b410eb607980e320dd096e08e8d9101e6047c6cd83111b3a0c346cc83970382043c090c7b5030d047e090811f005e342c12d8d97075a3684345830504d11a2e1d68da104b6365c07980e30062098c22643ad821e04746c880f304b6365c18d8d9d062a36641cb81c12182023418183ad1a1e017c26a868a875b04746c880f304b6365c18d8d9d062a36641cb811f075a033c00d90e91b3a020c6c983dd21820c848e78d9505360f94554425b81e6033c00d825b0eff09bc13d88628ee31e846d244fd807e3d2a12dc03104b6133c26a8da509fa368212dd0c10382096c6ce81c1023a364404680f301c600c48578da10c464c3a12dd0c11eba36a20e0c0f301c6033c08e8d9102420c0c01180290172030c0dc81c11b26367485f808324120c6c6d58d0f1b36365c13d825b1b424cfcae1845b250e36946cf9303095a169a12dc0bf102636a2079c03104b603cc8578da089fb157c79940f38ee236ac3bf8029004602fc12d80e501ce13f46ce80f31b2e04746c883030c4613544ad8d9303721faa4b0c81b030d256e073808323c21ee6ae8933f1a1d1dc605f84fd1b3a0474090811f1a161ee44ad87710d0e1cc23b8c0bf023a047c27e8d9d12b6307c3b8495b8f72096c27e8d9d0242047c0188d0b27c21bac30d86271b42256c6d192bf0ec9256e3bf8029004602fc12d80e501ce13f46ce80f31b2e04746c8830309a21fac0dc8d9301064784ae8877b1a1d1fae6fb95368f7313f43bb8d9c8eff00a412d80f31b2e1dce3748da88ee31dcc988425b81e6365c2d0825b0d0b13946d0425b89b636940798d97066e096c6cc8967041a006c94186230fa6209c34283f509c2368a2d0d5c51b3609fc6f28d0e84b713240798d97023a364418185a10372364c27484e509b6020c6d58da11b4a343c31195d104b5168626480f31b2e018c08e8d91011a0c0c06387a30f72211c2748dab0b42137c26b8da11b4a1dc433991191b511dc6087802f23811a16068887112c1168608e8d91011a0c0c26480f31b2e018c2748dab10423f6c068801b1b46139426d8da11b4a188c815896089fb1a143dc877f023a36441d78121023e00bc27e85a11b3113f60e0810f09f91ba605f827d0506366c9718d0e8b4350b42d046858efe208c08e8d91038203cc6cb8063011a048408f83031a16031c34284cd099636846d1855f0c4e54ea342c031023e04843bf811d1b220704046830301e6365c0318823018e00a401180bf099203943f587cf075e00bc6858da523c241440828d931b36343c1ee827b06621bc44ad8da109a2368c342861b1502366434485a08d0b1ba437686850ee21cc24adcd0b0c4e43d2411c023005202fc07380f101ca13746d2477f804600a405f877f045b039c078822d01c91dfe6d5811d1b2207040798d9700c60234181877f10461e8c4108faf1fb6256c2a3855f1b42188c220801304bd256e0798d9700c604746c8808d0606070441187a31f5e00c42278da10c464c3c6e095c504fe36546cd8835810a343a411c11f023a13542698da11b463d9ca9d477f817e1dfc3a981608eff36ac08e8d9103820ebc0798d9700c60234090811f0606043c0178d0b0e6217dc2d08d99072e1dfc345c68b018d1dfe08f811d0062133c26a8da51b423d9c799468b8f72061a2d0c3a705910d3e26a826f0772343c230877f0c3a36a2079c121023e00bc685826d01e63684182c62b0c661cc2079cd0b0242047c017826d13de36ac132811d1b220c0c21a830501e6343c19b84e109b6368c6d2868b0d890cde078822d89b63692079cdab09aa019421a826f011a020c1168d931b3636a40dc83df01e61e8c3f689dc860b342c090811f005e09b44f78dab04ca008c01480bf01ca0c1468783b9020a3692182c029004602fc07280e71a16048408f802f04da27bc6d584d504ca09bc30d811d1b22023418183052a1a) (q (ReplayFast.packedGroup 6 0x3eca043c1251b56048c6cb8023005209bc0438d9301064054687827b1b35021e03080c7002601dc6d080f31b1e006c88f8086824b018406380130022364403b8da101e6363c00d8023024a366c8318da502b209bc0c28d93223e4184687418582b209bc0308023002236440928d9b20c6369400980f31b1e048c6cb80c7060601dc6d086230f7e36740148083240a0f8c08395d11a1e1384a46835b241e09d46d186f1104a365442382db0f8e1b020acc061004600446c881251b36418c6d280771b42048c6cb8623018e004c0798d8f060602840dd8d9301061ee2092c0771b42048c6cb862300c2031c00980f31b1e0c0c01180292b8a02840dd8d93010644a468795c31b49018600980111b2203cc6c78303021e16946d1809100c204946d5831f1b3a070c7f3412580c200446c885a51b46004c0918d9700ee36840798d8f0606188c3df881f1b3a19d418b8d9880c3004c0798d8f021e02e48608d9b06260c340ac8dab1b321ea441781248027048c6cb80771b42004c86080c71b360c4c1868dab1b32188c69492d30249004e03b8da101e6363c2a48da70a8e048c6cb80111b220c0c0118029002606ec0e18d931b3a020c13b8d0f1b5601848948da52ba209fc99f40618bbe033c071888f07860634100401380ee36840918d97030a004c6d5811d09d22a2418181231b2e00a43b9889e802706140918d970022364403b8da101e6363c03083030046188c1168821113e3f6c7f695c504be366c009820920c6027c6ca8da508c220d20c2c0111b2206140c38d9b019e048c6cb80f31b1e0184181801b10423fb40e08dab063236643bf903e838301dc6d083030c46571412e41878246365c03b8da101e6363c030830306260c346d58d990c46023c1288d28824703cc6c780610606048c18a831b061e0c746cc8d9d1b3636ac04781c321821e944188124810f021c68741258022364403b8da10b4a22046d14123802236440928123005e342c1cb81c1030e031c03b8da101e6363c01783931a1e447c2308d9303d6186c21f88270f26099403b8da108c203cc6c7826f069f05b403e41eb8726343c03b8da1004600a4017826704de1b1456081eb240907060c380c70022364403b8da101e6363c181802f0382053c1d68dab0726343c2d28da301221e0c1a7861b04cd0eb60088d91024a048c0178d0b161907060c380111b220494091802f1a1607046878393072f2c346d5439380ee368401783b904c9070603b8da101e6363c2a48da7030e031c0088d91060600bc11681c10376070c6c98d9d072603440c6906c8727151c03b8da101e6363c2a48da704ee36ac0118029240a0e4a13bc4e90eee223a116c011030a36420e0c0610f4a1e6c413800704da186c4384187818e00446c880771b4203cc6c780610606008c01480bf1b4a44a426d8d9301ca06ec2d28da30122212c3c487fb1b5106160489384823b00446c8802f011e02446cc811d1b4504860b48fca823b1a240ca82c8814344dca9a8440802306146ce8029030e008c090801101e6060ca5680771b4202842688da311de18ea050c0a11b5606146ce8777030e366c08e80bf218203cc6c781bf011a0184181810f0f3a1ed44b04185830e06146cd4187814236ac0088d9701e6363c0df8303005202fc1898823030e4b8c80c8d0e830f02844b341219b3604740088d9700ee36840798d8f004600a405f81851b3a061c26484cd293e048407241879b3606146ce90c1014236ac0798d8f037e023403b8da10606043c0118029017e3f9c2a385491b4e42fc85a927b238e1a5c3894185823a43040508dab0022365c0798d8f037e023403b8da100c20c0c01781870f3a0eb40c2882f1b320e5416486730d12121a0c3c0771b4203cc6c78023005202fc26484cd01ca36940828121a3c2343c4398d92823b02846d580111b2e03cc6c781bf0606043c18f83191b3a36641cb811d030d02860508d9b21820702050c22d00ee36840088d9701e6363c0df810f061a0c446cc8d9d072e0484050422d818e070603b8da109aa03cc6c781bf0606023403087a5104e1e8c7d780111b2e188c0878fc7113e097cae280130412366c04f8d9500e620d2063c023005202fc1164011805e004406390c11b36054e187826c818f00440638153062a0c6c1878d991b3a0eb46cd41538022562a063c0771b4200bc26a8dab063a09b2008c02f018e0c6c0088264824f14ac0934011830603cc03b81c1002236940c180c706360eec0798d8f037e01dc6d0810f004600a405f84dd29b636a40728d930ff604143c48d0f0f4e059c3bb8152802309bc0088d9b0306031c18d83bb01e6363c0df808d00ee36840308303099a0d3c3d18dab0fda36a437c833107ae4232008c183018e0c6c1dd80f31b1e06fc04680771b420c0c01782771b4a401c7d0834f053a36546d580111a1d09de0c1807701e6008c01480bf021609dc0e043bb80ee03cc41181c0818f031c6d4418580ee36840798d8f011a06fc08783031fce15246d380610f4620443ce87b522460edc0c28d9307ae066483543ad80ee36840798d8f011a06fc08783031fce15246d380610f4620443ce87b521ba0e5c842819922460f5c8358d92818f36740c180771b4203cc6c78023005202fc0e0831d018e132426680e51b4a478408581051b26366c687816701f1) (ReplayFast.packedGroup 6 0x9f410680bb0c3609647f687e90fce094a05dc0831b26018c6d5831f1b3a0c646cc84631b3636a418e8d9704fa02e405d8da50df219b444140639b52018c30e8da10c3e365c30d80b902ae033c28b826682af36a405c80630c3618746d0861f02ae365a0bdc2cd065d055e04091c9129502ee082866880c702ec6d28da900c6368405c80f19e72367c22c80b91e7204146d490331b2a56dc1468ab528c22ada05dc0631b4236a442f8d9b02061bcc05c808512563654146841880c713946d4806320ba018c6d4819f017e040c81a817b1b2d018e6d4819f017e018c6cb80bb1b36040c81a40bb8172018c6cb87ff0106364c05d8d9d037a0f740ab8da5099e03c20abc0b914e903c66d486f506421ab405c8da50e2224144818fa8817702e4ab240639b52067c10c80831b2602fc03180c3037a06e46ce8d911b7a476a031cda9033e086405d8d9b21821bd411680631b52067c03380110fd21f947f6913504b24a146d182071b2a0ffc0268034817736a40cf821900ce02fc081903b25c636641888d9d15021f2c4178103017203c40ab880d0175055e54087cb1fae08340418d9307660ad435e92e703c2055a078c0b90f9a02ee6c885a51b46134cae48886817309bc0e68d9b053e365414e8d97017e36a40cf806702fa03c46d280611b56187c94287cf101e02e405d81030106364c00881eb20764b8c6cc83111b3a0f6c3e683b71b220e540da819683d70cdc0bec1cd1b360a746cb8da9033e02fc0be92e3136236a40cf80bf039a366c0be92e312ce36a40cf80bf039a366c0be92e309920a746cb8063053e365413780831b26187c9428fed03d6208426d8fcd09ca36941598da683d736a46cb861f0d5a024449f8da309be18e20bec1cd1b360a746cb826f1b52020c6c982f706260c441868dab1b3a366430f81bd25ce133c6fe817d1b4907360f58da5020a3fbc6d482551b561bd40cf806703d6369408280bf04a2136407282f721820c8413780831b26365412e8d972a1e0c6c13183e51b320bb41ef81cd011e0b347f1890d1fc21aec584425d9b521bd417b90c10106364c30f820904b23d8c7f682cd0fd2366444183171b3909566d4819f00ce07ac6d28105017e094426c80e506420c7412a82a284a307ac6d28105218209bc6d4819f0106364c03380bf1b42094412e8dab09ba039418e8319063e365c6cc8d9d011e08341ee81bd251613446d185a50f9a364212ecda103d636941378da90dea095482b841884ab07ac3b84251820a36a40cf8067017e188430e8d971b560c747fa41eb8106364c07c8d8f02d2055c6d081eb1b2e020c6c980f91b1e05a41ef829b1b2a36a40cf806708be217c1968dab1b3a42fc3d8915f139907ae6d4826f002202fc0f58d8f02b208048838da0845b43040418e1c84030bec266845f0c42575441c8fdb1fda43120f5c1eb012202347f48da283d7020c6c981bb05f6018c6d486f9218209bc0b483df02ae0cc46d087990fc907360418d931f9a05f60e6817d1b4d070600880bf02b905660418d93002217640ac41b79b4239fc4b3412389ca048cad38184824746fc6d3847709ca017c6858d9b0246114c2af8d471b1e478c191878d04da03c418d8315063a36746cc8dab0386023c3014123a37e369c23b80f100660fbc1fb83ff1b3e368c265812304de48746208d991b561bdc41b412387ee367c01f83ff1b4646fc6d3847709ca03c403c896d0dee36ac18e8122830b02fc0c29034830f0a5c6d44185958236540088f151b3240c48788d8e82b3404c6d3415589d609ec17d90c10c3644848808da28297367c01f847704f605544b69048824b363c0e187d082471e4c41e87891032132c79d8d9f23d600fc4b683f3209e12143788feb1b55048679e8d9e823b17c430b410f9b3248346c840f9802202fc0ad40ed9f56343a05ec19f2182366c0788da5017e01bc06388771b42119c05e80bb1f76414403582971b2e188412a825c818f343c0768d932182366c0788da5017a039c00880bf01c60c4c187830d1b56365c6cc861f05062a043e98827018e36842338077241e09541fa83f10a8e368c6cf815d095a478c2f18510818f343c06380f3802202fc88340c79b1e43046cd830f1b2e0a0c1898dab0c3e0c346cc8a811f7a1e243e78f5b062236740788da5017205b40db91130a8e000c03d84732626367a043c3d913b901de23391ca805302fc035950f1b321e443f68789105a017c0cf80e5206a0c7418d8d9b1b56367486082950dea134c89a89dd076a2482009cd0f017a030c06280292b4e02fc009806186264142014c06b277d004e6c98d0f1b3601846cb80291a1e004c0b380f91b5100a66c98d0f00c2365c26480bf0026342c3bb80770ba600a42d28da309a236843188d4704d900a605f87770026475c6c8881b005101de6c98d0f02ce052c05f85dd227e369c85a86310c5e3684aab854925662762030c0bd0186031480c40298eee030c26485d30a8e1df443a4013863a21cc6cb401180ee36840088d91002613449c24013802236440798d8f0606043c0118029017e004c03081251b56047427480e5010e36948f09063020a364c6cd8d0f02ce36e2043c061024a36ac08e80c7002603cc6c78303021e021c6c981bb0241021e03b8da10246365cae88029004604946d590151b36021c0418d0f1512)))) (q (q (ReplayFast.packedGroup 6 0x1de02680291b2e0bec860800d1a1e09ec07c8077024a36740038da100da133c2658dab1b46026485f4087817e001c6d0806d00f236ac2698da31f9e132402680291b2e0bec860800d1a1e09ec07c8077024a36748ec857b1ea501e602680291b2e0bec860800d1a1e09ec07c8077024a36740038da100da56ea03bcdfd1b5603e46c780c3000e368402690c1001a42ac2a88d9f00ee369400990a1240101de0068d0f0186001c6d0804d0052365c265846d1b460554a9d4007802202fc03b80c3000d01de0148d9715120034687804d04f60bec860809f1b51001e03c90cf00f201a403b84d1000e368a03bc04d0052365c17d800d1a1e09ec8608a890141001e03b8da509b6003468780bf1f9e001c22d928721321442003c04d0052365c17d800d1a1e09ec860933f1b5636a418c86211b322a043e98fbd104e1e2421d800709fd01e602680291b2e00340764077809a00a46cb82fb001a343c13d90c108c21334544877a8053013403b831d1b56021c6d280291cfe3682014c077063a36ac02680871b4a1bdc18d8d9d062a366417b90c1064200346878da90e220a5423c8abb00f2098c6ca919d005101e6047805f007a0a1c166820b00f21e243c887d50fda473480580bb06560ec4359884a810f01dc18a8d99063a36ac02690c1001a343c6d482950dea021c6ca8fe3017619cc33a87e91b461e34a0391271b3d021e0268077063a36ac6d486f5001a343c14a831b1b3a0c546cc806b0022083c01480872a2a367c23980c7157652948ce8ab70c3a3682043c00d1a1e0a5418d8d9d063a36ac8608263233a368404384670fda39f2063c00d1a1e4304a038d9f224e1e443f695cc8053083c026800d1a1e0a5403b83151b320c746d582f701c6035403580111b4619d401491271b3e016c01a83f707fa368434a84670c3a2ae41318c648107020ca52940680ef01ac026800d1a1e02fc0638da51f9e368c0798da1052201da079c0c71b4a01ac05f84d92b4e039203bc00d1a1e54340638da500d636a41fa804d2182003468780bf033e039426e8dab0c3a1bd473e80770fda218441389dd0cde1e4c93b40c780d602fc6d4819f01ca36a4342804d10be259a05dc2f902f501366cd804d1b5102e67918512810712b4289406588c2574a031cf351b25018603680e5005a1132026c00d1a1e02fc0cf80630c3601340328d9700d606145608d950106368430e8dab00c202ea041c00d1a1e048c0b5406580c6067c05f861f0c4236ac6d08313211d018e031806d001a343c6d084671259018e0068d0f052e018c6d5819f001a343c05f80b900ca365c31c8309010640ec0728d99018e0c445408d9d1f7a1e240ac807d01e6363c8f181c31bfa096a0acc00d1a1e11cc23d80f19b3e02f68558da680cb067c0068d0f002202fc81a84e51b423e846ca806501e102e60cf800d1a1e02fc05c8d97030a0c3c5608d95017a03c46d088770246369205ec00d1a1e02fcac680bc81e30034687803d225a368c26b80bb8fae369205cc0631b56067c0068d0f017e0c24041903b01ca36640638a811f7a1e2405c8da109aa027a05cc00d1a1e40a40068d0f09fa01e2041c309001a343c26480830d0a027e233877a810700346878011017e01960ad80bc80c7067c0be404d801a343c141828f1b2e2b046ca400d801a01340e68d9a809b02ec30d804d1b4202e46d4806301e23692031c00d00c636ac6d4819f00ce02fc37c81b7063a3d32006cda90206366c14980bb00c636ac0f08d970c5e18a46d481031b3604146d2804d1b42117c266861b017e342c0068d8f02b2575441c8fdb087e151c9ac400d817607846cb81051b4a040c6cd80e70c3601346d080b91b52020c6c9800d05f23952006c1bb08be133403281eb103a212c006809e83d71be480e41e1809a36846d481051b4a117c26681031b36039c06880cf0176186c0cf80831b261ba417d81eb040102ee0268da11b52067c0418d930176365c31081e1019e03440738103020a1ba46cd8da504020bec266845f03d70564967953683c336a405d80631b56067c03380bf03c206dc7a78d9a836f365c02680631b5636a40cf8067017e07ac07284dd036e36920f5cda904fa01346d0862100c636ac0418d9306320c7c6cc8d9d15023d8444141e1809a36846d480bb1b2e18840318dab0172067c0418d9300ce02fc0e68d9b0df209f46d284dd01ca0c7c6ce83dd07ca2aaa0e6c0631b5636a40cf806702fb02fc7a740bb80c636ac05c952a809b018c6d580b9017601340be8d970a2e31020becda900c636ac2318d9b017604146d286f9039a365414480831b2605f441d87ed1106367402680cf2182139c05f8d0b05f609c4198832f1b320f5c1658f7b18f60f2c228844d073e4e1a0e6c04d1b52018c6d584631b3602ec0828da50df2033c21c8d9705f609f40be883b0fda08b20bec04d1b52018c6d584631b3602ec0828da50df24304273817d0899055e2af8d8e809b36a40318dab08c6366c05d81051b4a1be4860819f00ce004430d86311b2e0bec13e81570fd21fbc7f6883d04b2081c1048d95009a00d40bec3f707fe367c6d1846b09f5055e0318dab08c6366c6d486311b2e09f417d80bb020a369437c822c8177018c6d584631b36139c05c8da9033e020c6c98067017e039417b831d06320c7c6cb8d991b3a) (ReplayFast.packedGroup 6 0x3d6c43a401381f2363c0068d0f02ce018c6cd8001001e368400380e700be365410791dd1b5236ac6fe80131b4e1fa423d905280bf03e46c7800d1a1e059c0318d9b000e039c06780bf2aa61e243c887d50fda01946cc87e700be3672032c7910fda1e2441680631b3600040078da1000e039c78a8f210c3636ac6d486f513ba0cbc44183d70596367463d8f730ece19cc35f400580c6366c000800d1a1e001471040638002030c07c8d8f000e039c0068d0f02163694014d3bf001e36840068d0f099e36ac31881228027001c07384cf13ba4784709400f81f2363c003800d099a13546d291e10013004c6d54005841e001c067800d1a1e09bc1338005001e366a002c007019e02fc08581e91b4a36ac26686311b41000600480011b2e0014005c26f001a343c7d1828a800b03e46c7800d1a1e05b407c8d8f0052021c00391e1005201943c9883d001200046cb80050016366c073800d1a1e36a437c8479208a575202fc20b20e500a600480011b2e00140058d9b000e039c0068d0f00be3e9c01b803f007a01e46cf40059a16023c0468d991b22085c1d191b922724bca000c5a10002365410490f9000236540068d0f007a168407c8d8f000e039c0b680748003003468780f91b1e05b400480f91b1e001c073800d1a1e00a41eb80010f121e3c03187c31b2606ec3fc8d4a8003168400380e7001a343c03a806500020012031cfbd0f4e03e46c78007001a343c00881f321fe3efc08740298052366c2d0800901f2363c003800d1a1e018c00281bb1b26478403287891f7a01c46d095c3211a36aa038c00701f2363c0dd8d9323c206fc6c885a101a2032c064800d1a1e004468585a300e201dc6cf811f0df236a203bc05b07ee00d41038f5504b2157430d909e80e3001c07c8d8f0376364c8f0800d1a1e11b423b80f080cb001c07c8d8f0376364c8f080e7001a343ca77807d1b3e574423b80bd1b4100160148d9b0b4203e46c7800701ce03440068d0f00be212c4108fa725861e247f680050a8e01f412c84370c362172031c08f011a571a014c0f91b1e001c073800d1a1e041c6c981bb2031002e07c8d8f000e041c6c981bb0216369407380d1001a343c02f884b1f4e1e24001803f00fa3f2c6cf84610a8e430c6d0400981f2363c00380e7001a343c6ce81c30016366c0838d9302ce00246cb863d050636a2004c0f91b1e003468780070016366c0838d9302ce36740738fa11b2a00f4014889700ea00247254029801a343c7d0828a80170034687800b001f0a1c13d80631b2a083c6cb400b800e039c0068d0f00be03e46c78d9d038600a44108fed0f56212c3de878901a201346cf80771b2e18f444f82b104ae002c30d8071001e01949358da10a8e427a03bc0f91b1e36740e1800d1a1e017c00380e70052212c3c4804d1b3e01dc01b803d00f336541078007019e032c064800d1a1e0044136861b006a3a041fb8da31b4222646d4407781f2363c6ce81c3001a343c02f800701ce00a47ea404d801a343c01f804c8053367407c8d8f000e032c0068d0f0022023c0488001001236646d180291b2a0844a8a8d9f00c601343c487a702da444a031c007019e0034687826f04f609946cb404d800e039c0068d0f002202fc041807523c2018a014cd9d001a343c07c8d8f02da0034687800901f2363c0e1800701ce05447da9552801703e46c781c3000e039c0068d0f00be004405f8da523c2042c6c98d9b1f920f748918d912422352a003c0071b4213940038da1001a343c0148d97001601dc6c781c31b3a02fc03691d91b3201343c48fbd21fd01de03b81c0809b01dc03c8da5000e36840068d0f009a00a46cb827b0106223203bc0791b4a001c6d0806d001a343c02680291b2e09ec86080bf00ee36748ec8d99013e186c5408fbd0f1202842ac8da702fe4292050c00d1a1e01340148d9704f601e46d280bf000e368403680771b3a47646cc809f0c362a047de87890106367c0058d8f037e364404a855b0aa203943c5816e813f01dc6ce80791b4a001c6d0800d1a1e01340148d970aa2369c79d814a80ef002c0038da10386055a005c0791b4a01dc02680291b2e0bec0068d0f04f6430404f8d9f007e11b4041879f0f12002c7de8256813f001c6d083f7013e366404b80791b4a001c6d0806d009a02fc050844d23b203942258d9d06321272050c0070d09027e03c8da500ee001c6d0804d0052365c17d800d1a1e09ec860805f017e023c10692e7242a208430d87d9108e1e340418d9f07ee467487a844d1b4636ac07186750dee3ea415a86c307ae0ecc84e8d9c810700fc23695d280f301dc0038da100da01340148d9705f60034687827b2182017c05f84d900f236a40cf80e506323664047808310424b9c3c6861b224e0482041c079000e368403684d9017e36a40cf80e5063e020a03cc0791b51021e0dd8d9280f301e46d180911b56001c6d084d900ee01340148d9705f60034687827b218202fc30f8813113e020e6ce84d9017e070c0de8d8f1b2642e42af8f450bc236c42e94079800e36848ce861b0052001c6d0804d00f2367403b8d9705f643047a985470f7e055a03cc0071b421364036800d1a1e01340148d9704f602fc8ec8d99233a186c0418a811b3e3ef401f878909fe11c407b4077800e368403b8da500f2021c6d584d32091)) (q (ReplayFast.packedGroup 6 0x397a27eca3f0b6216a452044fb8a0e1c4a26fcd5317c5135639487230e5e4712269d4471655134639687290e5e08749798dff0c6d133e39e8bcc89971984415432b82120caa1d6d07707590bf632082fc8993253c8c444ad88be23ca24ec7371171121e247954a890b1a7c8be44658d2e1b2a0c5c60103150dae300836a87bf0f7c6d841bf8e3e06fa180c10b0601043e3a9810e88c718c42eb400982160022229c7772abd0a7614e953e88831a84ab7443f8bee3a4221dc3472a5d10e63a9952283571a5ca8340b1835602c2218c69921d9106634b956c87eb146cabb43f38d4650a21f8c52329810fbe34b934a87c30c247ec42dd86c60b721efc8e328dd0f7600d908a87b72cfc3b643d99ffe43621e5c65b27050eee1fb84010a850ee602b8f90876f05040a2805923310ed600f803102b603347a440f181e227c4232845d08ae35d2078c0f1076a11c42348d7a876b3b9c23b8d7081e303c477441bf8e4a1cb40df4249849236c21d8c51d285d0eb679180a8872f0d2c8fc43939e86136c06685d281e7072c079434f8bde4a5c31a831d06590cde2c9853e8663179c302432fa35a4592196c4e90dd5053e3548f98829b1aa48514015829e053400a432b89ba003a078c0f11ded0c8e353833f27210c561588f1507490c3e2149595085d0c36303923305a10c2e5998b8507022fca183c3071a021ae468243078d621adc67f43039a0634243578d068603137491742ff89264c64295814300b2014492942fd8bd24d8ca8d92ec85f31a4c34683190dd90bde2ba88a284af14ec12b42e180b256d216cc563022a3342168c36106e10ad60c793e285670a84158c31b04d90a560e783d285272d5c1ba428f8b261d82146c3c104b9047634c811c830b08a442787f127e2181a0bdc17b03090a2e1c7865d137d0a2663c8c470822320213ec87f0edd09ee60385a9181909de66585a919d509d60c783d484e71ddc27490b5233e4f82138c7050ec9099e28e84932632150a032c5f100ea1a9408e92530422014c170806484bf174436a425d87d20f9c80a877884b701b49ba42599aea128c6b94219927238d2104c20904322b1212bc05926f210ba12ac9b507122dd2129d1050895094600e802f0285092618d90de845b033c9da41e78376079a10cc7170412103c55a4217827204cc98a420d80b2432a104d3230e2d081e3589436840306c402881ae83d70abca1f41e9823621520f0c575086e4eec7cb41cd8cf237bc1cc41c38d463e620e0c349048a02ea07dcdc3094a39b2058c0fb00a202c20dfd105089d06f639c93390e6106de5b38b7a830f1a5c34e835882f70a0448c4005800a4cac0bd865b0c9e33c20bdd32b02f633e20c2c91904fe09cc6a7417d8d364b220bdc60126561eca0bbc0870cb64f720b7c03305820b1c18c930882d71a8c6da4159805e006c126415785b2181a0aac3490c290546364877882970cec36b41258d462952091c6cd21a1048630a872d06f1047e2118542821f17e4493410d871a26f207fc6a905e903e619383e1102a1bf207bc031003e0502006c00d1ba6371c1668dce81eb03d46f581751a6d03d60b2816d1a4d03ce7af85d281e327c42368d7c81db1a8c3548512818f1a5c8b395550d1903160858f42818734e469640c18a3a1cf48c585430aca102cad740bf86ce04cc8c240bd8d5e192c37d40bb8d4e185a051c7290e4e04f42a183790143102ca6c409f855e3aca048c59d0a7d023e53b8b2a811b0cfc1f640878cb61832041c69d05761a4a03ed253083601e601a85ff057e01d203bc13f27a2460a03ac49321dd01c6121813f06f1019605780cf01fe3dbc161406394d616c4657405f8d361aa4054404d8d524aa2014c6af0bda19c2009c6a704764b5a008cded02e205fc0bb400f863e481a006c00d1d4a0b44744400d85a60b3c741400b839e52f2004c3130e0e0d62003c6a9098d00168fa91f7264231ca001c69b224900060058d9701f2363c0068d0f000a364c0b38001000e039c00880091b360be417e80031b3236746d08da9042e119cab1800f0f12421c6c840098016365c00080f91b1e001c0048d9910165762004c0131b3a002c6cb800901f2363c0068d0f000a364c0b3800701ce004410b800f1b22408401b803d1b2a0a6416d82488027001c0858da50016365c00480f91b1e003468780051b26059c00080c50182039c185866b1b5601d43c487c12599003e90680a32371002e002800100220c1c1808d9d1b32002c6c881b52419002e07c8d8f0002001c06589251b4a00240068d0f000a364c0b380e71f7e3d6c3c780f500f9002600681871a1d00160008007020e366c17d82fd1b2e36740058001000e041c6cd82fd1b3a0be46cc82ff1b560bec6cb80c5001a343c0018da1000a1e24aeb85472bb609dc6d34005800e47840068d0f020e366c0018da108c203e46c780e7069d000e00082f91b320bfc6d582fb1e42365a000c0f91b1e001c073800d1a1e00040618005000600a48f0400580c6366c0068d0f04f600146cb4003800200340318007021a00246d18d93001e368407c8d8f1a1e004c6cb80030f121e9c7de8f53233a151c30d92ff10e9002607c8d8f001a134c00440039b26004c6cb80f91b1e0034687816700c6001c0868d9b0002003c6d080e700ea01340018d9f1e7a4c4c30d85472522) (q (ReplayFast.packedGroup 6 0x19c01180172a02051c1be8415118210343a592990f7a13b427b8011253e383a27bc0150e66178c3f287d889db00543a5806d255e233c94f88d70c96384220ac01506a6005c85181f71f8a477c95291b4881b1d7400a437d802e008c0a385472a020d4c45d8953255e08960fb880a83474aac00a41818aca036206ec5ed133d03663b08014819734ec0bc8e22802b0d4c00a80cb01b21cdc06e81f70eca53f409e941d0d760dea06ec8b50fde03741a987cb069a18f406c8945002a01a4033892d070e244c95b813d01e903663f783530f960d3406e806d00d2019c06c863d0b3e06040088d810eca4b7c078892c830303642cf89450b061fbc06e83530f960d3431e806d00ce22ec46380f11a1a1f9206cc8b5002a0d4c0fb87ef0f960d340118017255e36040a3876525be1eac06e80cb125a24c406c84130a264a7449d40d98f5601b40338e1f0f8211542368d42802b22d43e58353002a1fbc1a680dd00d2019c01180170302050c06c80c30b1a18f43f4892c81b30054011801729fa1f2c1a981810286146c3f7834d01b2032c036806900ce07f4826858d0b7e43ec394875322d64b141e78375000a10f44ac822312be258c923895c8303032c0348067002241b49574015802a01a400b80230282060495780670022032c8364181928a0054a7d88b0802b25143f787cb06a600541bd806b00da0ddc998822322f20d343d888b5128624ec49e8f270ff501760b681691a9100564a2801511561fb402e87ef06a61f2c1a688d7064216b449b85b3117e1fe446984170b72237202ec7ef06a61f2c1a688d700d6019c32a82a7047e232a00ac9450f42008c00b81430f960d4c06587ef067e02bc1a6832111ce24d44a18579002a01a4033818102f2068a00ad16b126a15e43f783530f960d344a1833f121222a43d0832100ba24b4330936f1116224442787850e021bf427884f709da24bc3fc929d12820df449d87eb0d6a103420a822500290606094892d26de203444987870301203603680690cc24dbc44887850e0213ac23087c10a7638f23e5c7cb11f51ffe12286a7269d1ec611f8353069a20343ff87b1101b190c32a896e901716c447547ff86a60d3411f896a8ff7539c49a47f98d3645aa3f8c3d507c91ed646587b5119d1fbe3e5944911f51f06036806900ce4bd47bc87c11c751fb63f6858b0aea23123f6c8bb0af225523f5c92d0f4224ec0bb8f830822250434d892e8f231e441bb47e9916a4adc70f47e783fa0fb23f2d2df0ec91f66036806725763834704845b1a4d1ede3db83788f8704f43db915681b704f43c89156804b0d4c06d80cb002e00943e1916a8faf46c41f447c387da0b9c3e183568fa700f4aac47d18d4245aa3e7c74527f51f2e4a2838f11691f1e0a183788f8745dc12640279f0e549c013893c8f8311b469a47bfa2be0d4a3ded50906a51eee09e85428ed71ae43b547b98d5e51b23dbc72f0a851ed67ef88dc8f6704f42a247b18c9225a207fc0ad01fd1ebe2ef92a286a724a41a98945071a22d23d6c5190e8e17a42098fb0804f10dc496893b00da01a40338027002e10bc49884131ae205b4719437d927649744a0435392521eb4035806712761ebc47d837d02f633b4489824506a51ebea93950512251eb6496875d0e961d3449e806d00d2019c3228935086e38fc6bf816d1169068e0d18d108f5701a403387a996a634cc3d3c1691a811e96351916a87571abc37d42bf8e5e14ac15f83aa8f470f04a15828c8f431d0449a479f855218ec1a680048c8f1e7c3238cf30cbe31a2323c6530c8e318a3cfcabd15ba191456f44ad895a361ca7f8ef88f3b0c0c772479b9d1a09fc6af479985ce3e623cac31f07cd1e4e39687290e5e18eca458e188f231cbc29f478d8d1a1a4c18c955a8f170c5c26a4789824a03aa256d02d095a35fa3c1c0d101651be67728ed90cea3aaa12fc25f18aa445a379c6f30df23b023bfd2f305dd1df662f8cf726f634123bdc10107d914be3f182d481d703ac297932718c2199c56d40eb8ef631cc0758ae28ef74c94993865915791dce04e80008ee31a9496b476f88b223923b6c08523f60fb238bcef31dfa1154782429b85363fda1e8c0d312e20f4207dc0fb1ce5133e3a084ce8e0f1cc4295c52b0a5200d2382ca17144a0e2c51c4219927208646d784a91c811ba63588ee28c4739ec73886231cb11b662f886d78ac60be2041c08309c6454236ac5ab0b6628ba365cf1505411b162ce8a7a8d87177428746c182da059469046bf9bce05d469846bd846e0dea35dd02303691ace6718ce48a93152452d85ad19151a2e04b933c8743073c1d088f88d130f041d246859dea3abc33a8eec8d0716cc2d78a488cff000470182cf1c0919c68c083cc8cdf4e542d893c08cdb17f424c86948cd71cac34185a68cd33c1c37a8eba8c7b042c28a43078a8e3c4c62c857313c50c0e18383028c5f0f9ca6b83ec8c53141c38984c301fa180a310c72f0a3e1484a4e91568c3b3c4c4ff8c510b0e334a30bc7290e5a18da301c4c3260a12fa2ffc6450bd21e522ecc4930005175e433959e8b431b64892457ba7be4b522b1c6dd2249157e9de8a1c8a2f288c28b8a248abb03a4913455b8ab62884096812b16a9156e4fc8985026226ba2a4c5ab0b6629e228bc3b3147513fe27f8e5b0dea39da27fc6f90de6) (ReplayFast.packedGroup 6 0x12dc2d341b9808600f419b87af01ce1cdc3a4853b0eca07cc7e18f45123a130427088828087039c3d787370eca010c0dc81b480870cdc021803c81cf00f47a387af066e00f407381bb244204ec09a87490e6e1d9429b821b03620fa41e185a50eee173426386ab2ab60bae127869484371ebc07381bb02760cdc39b94330ec906ee01e8f47066e07dc287803d0e921ebc3af80e7268e3f4c05881f30a762474460888309c22e2c00bc21902da005c68b849f09523452073c03d066e1ebc28e80e682cf0e0c59140e78e6e1d942a18043036a0154a194043a82207cc3a485cd110500f63d7851d066e06ec01e877507d100f62e487af0e6e0cdc01e82eb027604f4791909b02ce06ec91081350b721d940cc859d030250bc20d84b3006a086c10e85cd08960fa441e877701ce010c43a9370808700147818e9f1e16378474580431d6506ee2e481ba83cb56e441e41bb8f5e1cdc19b803d05d644442dc8765285e12cc2d341678f5e0cdc01e82eb0b721cdc3b28f2301263e9405284bd1ff20db4393872b0a3614dc0c0825d066e0f5c0cc9529107a1ddc2728635000a39e47798d8b1c8a059c0dd803f03c90db639b8765097a02947918fa50352024ca1787510ba2173c408883d0ef20c4c1f542eb8e6e1d9447281f7298606e60d784bd0b46150a01ec5c90f5e14742dc87af066e0bac47281810b3a04ec09e850f07ae50bc853881b108a54b41b6874f000a3c147228f031d161f4c0cc81a901623fe472b8e791b1606e40b3803d03c90bae2dc850f066e1ebc39b876507ae0664473813b117e1c9c3a8874f2a5a16740c0942f000a3c1472290a710363c0c17587d39bc2128c5c542eb81623fe41758e791b161f4c74548bf8b921ebc28e88bf0b7216741b648eb9b1605b472248e78f5e16e4472c8bb2315238e45d952091bb088c006437d8b860df246bca7b2451234e20d8034919f122431e4337866e2dd2465d15b22de124c34d818d049e1e32460c9db0b56275219bc33708472c8c1bf89b486db1cdc29f853d02760db4216433791821ebc39b813d0eca0cdc65385a308462e44463c5ab17150cde09e8593066e036c2a2851f00b610b425e85a30365231627584c28d6b124c35a48c1967222fe3d7813d0b720ddc397853f117717242ce48b9854e434c151404f854e0a8c02790d2916b470ca0c48b180b6443a455d453283122a609e9404914741fcad0489f839e50d2211c13d0a86184ca5a842310560dda44cc131275d225e1288378911b19743218ab684bf173c12f48878782560ca0f891f069607f2341c7510f450f1e2e283c6857f1a0c61a4015802a0afa345c0150d15220e00a94d28e0f0054383452b802a14aa3d1c0150f450ee600a83b88c4300543104881802a526a195c01506550cbe00a832e84bb005412e428d802a0a3243fc0152749055600a8154838300540e041e9802a07a243ac015262921ce00a93ce842f005410b41bd802a06f2438c0151f01048e00a812284bf005412f4863802a3f3a430c0152049217e00a9514801f0054007485d802a308a1a4c0150691215600a8c2e90970054ac44847802a55aa41fc01529d520f600a8c5490770054a6d4839802a4d4a41bc01520cd0fc600a83f0906b00547404831802a3a8a417c01526a112ee00a84ba905b005462d43c7802a0f1a415c0152671209e00a92b4857b005415e4825802a2cea411c0152751208600a949c903f005467a481d802a458a40dc0152701206600a903a902b00549024813802a44ca0fac01503e9204600a9130901f0054894480d802a42fa405c01521ad1fee00a8f7e8feb00547a847ef802a3cba3f6c0151e61039600a80e4806b005401a47eb802a3c623f4c0151e351f9635183de8fb34b848cf836a826304c409689a68d9302ac179425998e630fc12c86c918b11f2e791907703151f062d885af148d1efe39c919e8f7b16c451347b584520c323d8c531030914be2978c208f5f16e43d047ab87d60c849b347a1971a16a45c847878b5e2e2a38ecc430b5e30e2364c4f31ddd1aee59e838713ad054635081510ec9119659181ab870e26d20a8c0151c921b24350871d0e3e248c0a881ab08ca1c3c0eb8317204d1ad634d85a089db13b46dd46818fea21aca1b46798bd6391a317c6a9015a0bca30ec78529f21bf2297c38d13c113de5cc8655173513b62978856898f005412e83c529a653ac8fc4415846e0cfc1bd82ab1fa60fb2206cb5118350df600a94d3069618ba1b4c6810ec901e620d842300f10d4e39b919e80cb1084032407d802a01f42119252860f548409e87ae84b331241b48c6280f30054216916f032a01e2127c01520f1089600a8b4c83470054117949d0bfa1c1a0c0c3070c39051e38c867881b31a94263406d883614f2035c211049d01a600a81392681019e9b78661107d009e5ba8b9b071a26d2012cadd070e2a4200bc2591a25005600a80172736005c0358067054e4a6200bc017126a00542c892aa804719049234017802e005406c85932555005e1118353002a008c00b80690346009c45d806d07d24abc1d7814325423e1c012896312ba506ca93895f1fbe2562036c953044a0d4a013c40d002a01a411183530046005c39487250e921d2c1bb8143214607dc8b292df004a1efc1d7947d1286009c3da40698a8e060400a806d00d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf523b8c23f0ee128860a280008f0f28843ac85ef147e1cd43c38a418c1e1d923c3d40b0f0d28fe3f2866114471d6439a85af20fa2eaa510c75925ae1a943c387590fca198496b86a513e616bc5a549f3870e27124d7c5b10b5e296a4d6c0e328a1157e2af8a24931f1c2c98986388753037c1df83a8925716c49d641918a5606442d347e5a2ee1d663ac803d1312263c3ac803d0e9e067c1ef86cf1b621f94350891f063624ac4d68249078e02a432d8a569257067c1ef86a1007a196c333892a935b067c1a68711101e457a3acc7570eb20ab44c4c65b13591d663ac8989135e25044d38b7f0702277459649af931227cc4d793e693e725044c4c989136227cc14593b722be0d340e489d907aa0b7447949f390d2262632d875701460dac4c4865b0fa20afa3f2c19f0fc9263e2e4898e93e33fe415549e18eae250415649dd8e7208dca6a8d5909a20dd24d7c7570cb60ab4051894129aa231a4d3caa10cce2e4a4c7c98f0516269c4d7819f0f7926be4d789b1276e457c1a681c913b70f544ecc0cf04c62a124d8cb7f071a26fa4d7c757014626b63308bde934f1d5c0cf865b0f7a028a4cfccb70b52335a4c7c8691313196c23249818b1615fc4f9428b85162a6432d8aa092df03441ac496d86260aa24b5c41d2815046608c814292d3029c2614967907e31124b1c05300ae06d24a2c9630cce25124b1cb4f15192586210940a92b7256c324943092ab08fc4aa495f86b2531a4aec0d1015d256e5ae864f1689256619f8fc48483315c2d48c4684630904118803490170fa440585e492ab067c30a812112a717cc2fa8918929f03341ab494b9316005c556493d869a54c49db893d232525163278a92928726040ed81df140525068aa819f024b53dc092832b269115ee28187128a1717cc2bd45038a16140c07248418b5e2962305c8410c1524fe019801f0499244e18e8a84911b244c66a465189c224ea1e5c3cb111a0f2c3288ab4927b0cac1f6493b8a3a4c6249cc7eb0e6124de0669488804b1d5c49b838f004a264a49bd591135924d639b851d0e611d8e38889ef0ec61c4a498c72b0bf2246429f492f8aea162c4c7492d8d4218a248cc13f123124ae56285af159924a635093a6924f04dc43a4925aaea14fa491c71120ae0a92490d07122bd247e31b86390bf242da296c65b0a59246609b8034831b166c1974127831a049a489c5a91965231e5ba838b15310ab646382ac91df4d94a5747bda3020d8c1ba822f047a535439c81e90f7a21cc10b85f7026e23ca473c5b712111ef60f48c24855b0ab4232452f865e45942b283af11390ab65cc88cb1eb2088c5c9852f0e7a1ef45cb85eb1b764fec42683af10ca452c15695728f7b239c51387f90f79239e4658027230204f45c6868311ce16a45c8873920ee23ba486c52510e524264b8836306ea3da40c98839120b07e4481c34b07d923ee4448f1d1116219c103947f234523ce1b18375047a3da48c087c1822e050a15fc7c1057d23be0fb8fc50696063c92a48e791961194a6a868291cb30ec2d98a4e91af188429f48cb81462e6a460c8c114a11e861a6917b0e221a8480d46c792fa16c44eb44f78d8e45ea051c4f70146289c3d085b327b62e2a3dec5b317151e862d88b8c89f71a8427d479f8b1a43ea35dc5070bc913de05180270d761cdc8cf8b97007a176427b8b93173a1cf447484650d0604f4a0e915f276e0dec1bb889f081607cc1ea8fef047a1ca439695af0636096c3cf46bb807a009c3d085d99f8a45942c4c1d7236113de5c883378b1226d2051cb9b08ca028c5b0803d172613dc4da85d9066e16242da8b908bb32e645ce8a2724ae222c2d9916b10ce2e2c354869b15de2e5c206c2af040d028e2068b930c2604f439b803d173a13dc2ec9257004e222c42780a30f7a0ebc35d9165172216ac28e80c11716232c5cb46bb881a04f435d47bd913a2e722ecc13d0bb226d235dc6bd0d0517662b29175066d10365cd840d0d761ef420686bb172614bc01e8b9909ee17642b5857d0b6a2e3a2ecc5af0b522e442ec83af22ca221a2ecd34d26d63e7435685d88a5f00f45ce440d97361034280c7bd17191036463840d11ae009a206c03d081a2e645ce8b8d0e7216bc2d48b91171607dc2809077172d103601e88870a5e2e749a68f9d26d61ab42ec85af081917665cb8b950bb22e2a30ec6b10c39235e2b2857d065f07dc916832e918f13dc5c948c18b62312245fc6db0dba0392443cb7527262e7210ec21d058d220621189cc9037108c5ba481186a23e2a3e9c5b3187d1ebe9ed821a807b00f42dc87af17224f6c46347b780b61faa3bcc59d231519463288c5c866f2e6c2bc8b8e807b00f419b477786960ce4072477583562e6a19bc5b9066d0df63a7837c8d0726d41c78a988ba316e444345a3909a2194a1b44c78a3621ca259c537026e21d4398436d8b5a276a19bca270b5a2e4210dc21b0b6616b461b421b949616ac52341bd8a861edc290851f048608cc01a41bb868203920dcc72f0e5a52d408f81bc81cf05b40b28d2a8087034407081fa807b0cdc01e87af0086507c39b81f7075a235a021c337007a0f04a158881007a0cdca0f8337007a07dc341859c807b00f47a3803d066e1ebc0738593008614ec0dc81bb0362169426080c507d906ee3d780430a6e06a407387370eca) (ReplayFast.packedGroup 6 0x12ce2da87530eae12cc2cf8a1b168a4e345714b45943612cc588c7570b3e1d4c61a4127a84e1ce439885f9042e0de445581271041286e49584b3896624c64b887bc896701dc3a984b30c262c342fc84470b8e50ea46bcc9716222d140bb87151c8e4fca259c91d0ea612cc396836506ce23e461b848f0c9112ce3a9837509661274117893089fb249409b82d910ea096c49a428d86c612742fc85fb16a10436a138b0c80ef172403b874f271a1d5c1be859d22d61aac086828d0b9a0e5c441428d851a00f424385cd1106112c1a583ed02120404078842f047a3742086c92717d601b408f40778b92235c2dc80a900ee1d04623940c80ef0a2c78980a9007a1d6c448878500ee13f408685ad0b5213d478b8a1a80ef1d5c2ce836312e21ce428e80772316466409b881e988f16b45164c458e5e52d408f4c438c262c3420d941c91af17242dc88d6988312f40da4bb38aea162c4dd48d7807a1d5c2ce88d7200a0a2c61c8bb30b523d925d9d40d2af22eca61ccbb50b522f3a46bcc390c2604f446b4c398e72247428e918b233256044928137103e0fe44154c37923220841bd420d86c61ce4865820d047a460a61ad42715c72c34018844715c530be2238acc984b28642d68af69847047c3244c21890e047e1b28919023e20aa60fcbd30b5a28d260dc5850b1626f2229ceb321263a7a12ec74f04ba114c31a4a83999216c45414c0f8d6221ec45093550df9303657985b114312ff637d8f010cea3ac2493c74f17d61ce41ba83770e6208f44934beb8e5e14845c7c51f044912ce39c837506ee08f42594b6d871a25e42d689bc96d71d04a10838d137508ee11d86f3867e0aaa334c6f30cd12d9e0fb8c4f298509863c983768443098411042ef8d520bba56dcacd06ea0ddc11e8ada96c308d444b4663827a1f0c2a182470cc52a8e7e2833f14cb1aac8b5435d92c60b96172835c935f2a8c1c789c49187057ca9685210a7d0bbe39c8237067e5354a7284d105dd0ae6415822484430ae4110484194ca230c4204787935e1e1a53ccba50b6628c2534ca7914d216b46564a798b5216c453c4b5d89ba1baa5abc72f0e5249e430b477f83261cbc6e641938326169a152c77f05492d565b68bea8f271c8c3c945cf9a3e0aa212fc5cf04bd2a4ea0f9583039640da531c3e707d207b43fd425f84be03340f98822928b2a4c531473f8e7e25125a9c72b28820d22139c2730e21298e9d18a6294cb230c5324b51923246025a7cb8107022cba5a6cf5f27c12c661a682ab05521b9c18d83e68f8f00cc018801f049a1f1a0a4c14906ed2c4658885ab16312d1660785ab17f92d065d785af177d2cee1c68b790b5e2dda59cd46b19622e8a586cab7047a08bc5364b0984c24a22571c52519a12b7e566837902722b6e0f482d8959b1cbc1b38cd0956f0dd41bd813910552ace06780cd01a207cc1ea887094db20ac0348376947f0e045bd46498c9216b451f4a5f956629b42d78a5e956716c42d98c84955729841c68aa9937216c44bc4a61944a16c45bc492b925629845d94a938b624e82548c38d144929ae93189b6852b0d8c7ac8a6b052a3da2535c3631eb2451c1d24a2f86ea0ddc0ac8d62912f0d9444b49e1a8ce1fa249ec3bf2295192651485ab145d14b69cf8b9f0b6628aa232c2af16d50a2e14584650c92119414586610c9e2f9a232c4650a5a48e449e86828a5b24f4145852c92b7356411b83432a2d24f62328a6b127925163a08bc4927b193c32d828b17b514b65c9864317291196232828b0a5a25144ad8b430c862d043ab819f127a2ce2324cb950c922e62296c1ab08cb193c1458b2f0c9e0a2c1c389c085171194145852d0eae009cabd89e08f5f1d3c2e1873108961e4a331c2350fd50a2e331852d0eae0a2c15687af08c926b609e94a701b614fc29087ee8f5f2554341428b8cc60a2c9368427033e517c23282350d3e184452c428b8a5a1d64296875701461ebc232828b12130d8c1a6915f276e24244ec81f1104a1b4438844658a5a11923d7c52d0eae028c05487af0cc5246e48d8b84858b09841108f2b135a0b12544cbab134f16cc51b47e58bde2582333c58b0b0a2812296c52d0cc21f943318667134e2a8c4aac19f12aa45e44f9c3cf13bb107c1b28918934f1984296894193e62cca3f2c9890a5b1f9429680132af6250448844c78e6e131a296c7e50a5a27744d3452d928214b253bd2fd23ce35c42358d7a928325043f24a759ffe2a5a535c69f22d5296e0e885d294b320ac52ac91906ed1f968bb87e4949f2a2c1c3898691f3146c2d389350b9623e251fc5b31745288e5d785b314751f963f2865b1361212e51885ad179d1f9642587e528360a2a3f2c84b0cc61f943ab80a911c6269c1a6915f276e07b44ed49a78cb6269a425c7e5033e212c145834d22be07c40fc89d901ca1b4428287109097198c0cf828b069a457c9db81c91ebe1e8400789d910961b3c08083d505520d8c28e87628fcb196c43446638cc62e3433187e50cc22eea3c3cc810b6629a2331ca3f0cc61d663ab80268cc728fc3c387591446198c52a8a4f047e2acc11f8757033e20bc8b2832f1f4610e42cd4a4f94aa28fc3ac875725ae1a94527945694ab28fc51186630f0e1d6452a823f1531295651f875925ae1a9415f4a238fca288a527c32f149716d42cd4a47a99a)) (q (ReplayFast.packedGroup 6 0x1f143ea8fbd03aa2a0478584631d3d0b163ab84fc854b10e4223810f04c623ba124c077082a01dc39c8f2304910a763518343054a3fe417a424980ee08dc14e87c300261d5c05194e50e5e14f42b282490b1a192214ec077046e004c853829d1ab20d0c97994bf12450a7603b8013214e56cc1628757014608dc92887390d7a53940278c370a761ca439684d107ee0d3ca1d8e19053a137421e42c580ee004c3ab80a3046e1ce414582c5059a1af4a72813f0e5e134445c834f06820a7429e83f50a1e16742a884ac87eb16fc2e18513095a112c01685c520690f7e3a7852e859b01dc009874f0eae028c39c82cd09a2004c3a782cd214e56cc162823724a21af40278c370a760fdc70c86e3069e0d0414e851308790d3e11b89f123190b3639c807129290b1635188f107bd0976371888280ef01dc11f8f5904ba01dc11f945f0bde51f41629179079e4e34a8e805904b60d3a162c25d00ee08fc96b86a528be17bca3e951d06f6016402782c504c6537c1fb936d299e257a162c077047e17bca3e9251083e109c162802b07e90b1641582c50069097603b823f28be17bca3e82cd22f20f3c9c6805904b60972166c74f00ee08fc96b86a528be17bca3e873905161d5c1e78f5906f60d941b384d100b20fd40a194df005a0fdc9b686ad0a420f6c2cd8eb31d162dac48d80270eb6019c448878516761bf416689a08a432b7c27ec5bf0b3d0fd6928841f084e247401a42dd8e5e148428f882106f1049e31094b5161901de03b8127271a0d348af93b703920a341e3836305ba23cc28e8909020307f408081090ec60aa21e3d3b7069a276a146c6cf0786203c388418d976a16bc5d24127824e01dc0c68971078e199a0c6c28d00ee049c14583f5031a13f44948b3f0d5a3c7c14584cf167e1d6c445886717c62dcc5f8922b160513f61e684cf05161d5c2cd83db014610a43ad8ef31dc2222c26f884f09fa16662098b9e87eb16fc1fa89291bf213ec36885c110fd0fd63ab80a3051610a41fa8b410e7a26c492b888b109e13f45cf9579175113f614585af082249745dc43f5879a26042bf858b120e27942088eca851b01dc0938757051a25c41b187d107ea13f4a1c8249004d13f62b295210eb2162c2ba897f0b66279a1fac7390a3648c41fa813710e50a3609380770e720a2c3ab85b5031a133c0518bb30eb6222c4278803051a04f4454854308164334a398183136256bc3028bf116de2e0c38c8b06851b0a2c0c684cf17661d6c445886704921a8449486290d5a120c78f8be30cee2fc2124ca79051a16cc1248b76851b28b451a8a29082256c2124c5b3071a26da093c28d024e02a45554127851a01dc145875712562c442b38599024e133c1e6875b1dc2222c48384df109e13f43de80a2824f1b3c3a782490c2e18dc39581268f7b497c80244fd871a2de2146c077051a02a427e4667852a0cec4ec44fda7b61922146c28d00ee0a2c3ab818d079a3c4c04881ff0a3a16747708e790a7e241c0b4952d1c890a3603b8667051a13f2333c0c901a6080c47644fd851617243ab80a309fa146c333813d0a86102c8a2810d06ee088ca5a810f06be51cc35681831e3e235a333c51b0ea62db451e8487184624d42a4c5fb14a913f628d87530aca23248ba84fd0a7906363a786cf0492247a050c0a1283901de03b87570a92199c48d8bbb0b5216c45ea818d146d199e2a480770fba1d5c44a938d0f7a199c5dd85b1146e45947e285c12361199e9c6875314d22c3401984470b3e2b6a2a4c0770eae22549c68667102e46047ac813d026e2084473854908360ec240bc895271a2fac03b8817026e04f45448487023e089240bcbeb06ee0dec1b3916b102e2082333c895271a2fac03b87dd17ea1d5c15685b50cce2f542d585ad146e04f4a0e9145161a102c11194b502ee324a44ac07712351f7603b87dd0b7221f65ea85a917751f762dc87dc902f52d435547dd80ee17243ab8091096514be43a893889672f541e8c5ad146d024609e88a901210ca64b88363230204dc263408781aa0f4203bc4b30eae0ab403b8087065214bc43e88e70516133c3ad8895102e222c3ee88d31706270c5ee8afd06d651a40ed8a3491a722443c286b111f62dfca368af890fb239c7ca452f86c625c414587570aca0f6c2ba858b140227ec4fe85eb0d6221f44f38beb06ea0ddc29e8925045e04dc46943298eae0ab4137828b1766286c2cd8a83065214bc61094e086530a2c5d983289507133c7ca832f15062efcad68be294370a2c5d9826f16a22b8c9c68beb0a5e308451a85b31752121c08f8a1b06ed3086a8c934c96a3133c1458bb31f2a4e345f58bf117c656bc7c1840b0822088ca0e8baf18420dd215cc4870d55021e2598757055a01dc789859d057202a447980770eae0ab42598f130b3a0ae4054836312e20a2c267875b1116213c5f5837506ee14f4111822f08162464043841b14ad286e09b822485730a2c267875b1116219c42782b91436401461c8417040e497c7c182cd15e5286e14584cf0eb6222c4278a1b168a497c5df4b45a94633a250dccbb0b52336a15cc26f14362b8c9c68beb0a7a249429f813d026e56041fc82b895c70a2c194c32922b1286e2678be317e20a2cad7840b23310ca692b888b10ce1cf49a686b1082e137c575943706523e0c19382af239d) (q (ReplayFast.packedGroup 6 0x3a5a50dc27f1d41280649c89ff8bc60fb218fc31f148d27f6173916a93f7493c6dd47cf807a2aec55f8ab10f9e2ad2442cc6b110927c66a88d5493cf16241f449e585520ac41f349e186f6012c86a44ad94ee12b24eac16d13623de23d3c7a71ef126c6236845b1c750ace15983e6935b03d44d0c17502da37a24c0c05900b60dea446c64b0cae22324bfcd831abe19d46c6496ba0fe0fb22ebcc73007a318c3558c7709821d1435885d7181d257e90992e492ab266c2bb8ad292a710f427290c2929f1cac39389e09273042c88549338d564fb4260492988c23c22491cfef1e9204fc1bd491f9f4a240c057490f8a7619f620d867c921324242c3856f13fd2426503857719a523ee2878df111e32fac29e853f083604dc112c11f044923be7f98ff706f51bde3528f988cd319a47858ebf0dee3c12476c0e301a23d7c49948d79f42401c1ba927106f51f7639c87dc8727082ca938f59230208f411781370a7630dc85186ab0726123c2608937015d1f764b88363230215243ee48d38e5a10222a4c72d0bf21522464cc13163922c62d8898491532e543208b929133089c276489598020abc589488598ce31d2441c9ff19a60774538487f855e2c52439c4db10711f2635787c8907318f49b483ec906f1304355482f81c63f92102c37506ee015c102482799ca16a4662477d98de34143be86650c96209c57082c519fd209e332895515c1207602c82e10062050a40bcf5f26d120468df8408901f463c29d80708fbb14dc39847d5a31e0914152c2a506f51f169948c708f7b0fb41f491b10622253a09dc4270276461a3dcc90f08422d4a3c5c51d0afe0fe42d341e18e82078224fc49f0952376a3b1caf30b522bda3acc38b153d119623285af0b523222371c1290dc5052688a81488e332b9c2d48ae88dfb16ac5fc46e38816461a2f6c6b11b5907862f681e08d9f0d7c8ca4071a48209140389185294e109c415468787ea1fbc26a467d823e0dda2bfc51d272d07060e0867d0d0e26e42bf89b48d9316cc4bc46878cfa26cc0e085650d921a1c2da8b6c8d9319f491181c08d0f5484652467d8382162c1c68b748ca3107c21386508aeb279c2ba89d48cef25fc2ba897c8ccf31141bb46638c42142a050c0a1228907060e086631ffe26ca331c1c11ffe07041c78a968ca320ac1ba46478bde1272317c4470c53167c6684621a83a184c20f82f28b8b2d841b18f5923024f8c12387c08aa3107c4154135827604d41a4452f9f4655048a54521a58e20d4026450ba28a04f4458941c838307048ac4501944a16cc5bb42ef8b9603920e0c2ef0b6a0702177c2ef16da2df42d68a2485df07042da82ef09423d941c685a9137912865be85a916f10bbe1458ca5008e0bbc20581c1045617244d8944b2b5d119663f85ab19550eae27a83aa860f493425083aa838345641458307194a011c39f875b1122216c3c28501038245dc285855112360e3406e89c083830c1c65280470382256c2328f648a030a2c65280470e7e1d6c44488431122216c445884f038214844ad85011eca497c5e18f9317b5140629785008a431cfc15685212b5a3d922a8cb9515de1ee45cc452f81460dac5c941318262226450f450b97922f143dc8af488cb246c1c694e5137627041af851925b5118e34f8f3e860f50840e0828b0eb6222c4279421051632940238b7916f62e0428c85ed110a0d7c1ba8223047e46ac5bf42ef88c61eea0e0c757004e32940e082ef0e7e0a2c3ad889110b620a44458867109e1cdc3ab8463027a08ac2a1853f0816167429791e50a1649745e185211e1a070c57c93db174a128433e830708c9142e448885b1116213c5ee850b0bfe43345d4452f97b649745f2422b847e08aa0e0c2ef0e7e0a2c3ad889110b61d5c01381c10a5e2e045c18b7b0bda16b40f08b7d0d7216e45c4452f838232941c689bb138627042d980dd136e1f4448d41c1952225e205dd16d121e254c97d4071a4a2070405d872d00e114865ef8bdb17ba03745e1450b97ca2fb42dc8bc70bd231b45f8411f8e5e047a27ec5ef0a150f063508810855b1d5c15640a38eae028a0f2c3c103c90f2e1e5864689a31c8c26844d587ea2072115c22b0c26198a24dc6131359118e309862087eb17cc4b5439f873e1e2a1a7c51f2969078632781e086870c7c343434192e220e203ec91d00f90c26184933e86672d3c5f441c1a482070206ec74701b90bce4178ab685df011c65242cd827a45e4309812728362a8a162c5ef047e51f48bc82a580b2435214ed52d29ba057a105c6bd027e535419f820b25e60d3a115c613104d01de13183330541011e03b82371eb2011a055c6a9046e1af4a7283650492435405582f504560bca124c62f01fe08ae19982c88417539411b82a11ff23d248c680cf09a9068649d86510935011e03b82370e72011c35e8375067e0bbc268918d01620fb2023c24900ee08dc39c80470d52068435e94e509a2082c317801f21a9082e354873909a21b24415404780ee08dc14e80130eae028c12482cb0e720dbc137861b051610a4a72872909a2082c11582c5159a4e2402385bf0af908ae1458077002609243ab80a3046e0a7435e820b29ca0d943968429054a2aac09c8836841710a43ab83db0b363bcc59d818d831a0756209841113c9011e7798e8b1d663c0c023820b0456) (ReplayFast.packedGroup 6 0x1fe42148665013e00fc1a687f90d861d823e3c11d106a41d23b6c429106a43ba385cf8713c90bae28984dd10c6035c17546d38a26553443b84dd0c711a3e90086948bc3143c1809308813f23bc04f42879e1e327c6658c1d19d5027e01f8739233e027c44b85e107b6166c01f932f01d60a1c7ac82a51556232c779898d0826264a2f0c09f27350a4615687d314a1066e2cc8ba4813f00fc04f869922d5027e0cd83db0b3603ac6c58aab013e0a4413f8ebf1f423a7a2c0c319058110ee34786910132093a132c4ad1195066e01f875d0e520ddc02b81430ff23dac521843102b1027e4ba85b1131900fe01f809f033609948af832b9fa60dea132c8ef0337027c01f88b3013e3d6401f9177007e027c44b939b0eda09942c088f707b6166c465870b013e4e6c4658581007e027c44b939b0eda10ec13288e907b6166c15283e70656066a2c0c03f013e225c3b6843b04ca160434f934e84cb401c13482650da629dc2f08710887710ec6ff94f68edb027c7ac803f013e4e6c1ed859b0ed91c2e38986a1085208243c74581813e4e6c01f8351112e0b1c1ed859b1196197c2c0843d0e1610a41fb8b490d424fd44c7470b887a3d4c3c782090d4213043858c4b015d1e3e7798eef08f235da0cdd3ab09b2114430b819a8cbf52ac32f828b182233dc58d8a0b055e01cc6ae476d912e0fcc16385c527360f5c1b7829d02f6030c229828b13351716803956507d5141602c842e874310ec9a4839f06e9027e01f809f12423fda0cdcf3309b2114493687c6813f027c1d085c50ec200fc0cd93b7069a08fc47982a9063614143888c7d087a232a282c1c9021207f428281e507a9066e1d085c50ec200fc0cd876d0d3e28bc1b18365049a232c00f90b708791db60cd809f074217143b083db007e4044389870b228e0f8c8a5876d0f1e10f45cd89b505162aaa3c7d3f524020fdc936476d945e0d9412688cb003e4fd421e419b874217143b083db007e1ce48b5869f0d421c0c3848a2f08520f9c397872906c6561446586170335171601f859b0eba3e1c3948b1927fa28ba1d0c09f024a00fa0cdcdf52755027e2e2803f053a45540b983ed07d246041bb8fdd073e0e84394875d0b360f6c0cd8985130625ec4bb828b013d171601f915f22aa0dcc8bb8a2e824b487c09245818e7243922aec37506ca0aca13cc2791aad0e4602b8f550e620ee42f9824c84f33a542368e98810309fc84983910ffa1e3c2ae8dc908da372a03dc3c310b90106020827904fe3582020cd5705223a3a01fc03f00821604040829d0b8a166c558807b13c117163ae94750e5224147f7837481030104040876d0081032e663840f1939010601f85810082166c4fa40418b8a010420a88f30ec21d747c392a10e520dd411789e50bbe279a02ec05d01950ea61d485b706810a1e6c58e8b29560a1c8038ebe8b8b00fc2c085c50ec227d65588aab130616c44fa4ab185161df2555c29d11d517162cd939b0b36165c555875d25421ca451785c50bbe1ef2555c5970bbe27f41f64997932e005c5634aa39386005c5d44a67a8f210ba18fcfa11f460f9a020ca67007f1ce418f87570516166c1ed803f00820a7403d84a586ea0dec394872d0096046203dc26f07ae0dbc14d822f046e41c473c8e4511e60b1c0b48452808323bc01fc31f0eae0f6c2cd828b07ae0dbc020826f008e0a74475803f13020a9411f8237085210bc4798486807f1d5c1ed859b1b163bcc01f84a521d601ea252cef31b164eac2368df51e09010602084a5054910ae215850f02c70fdc21e404182c6010491b8614894b058c337804182c60914123831f0eae0f6c145859b07ae2a8c95885d5253a02dc6f086831de6362c9d5846d1ea63c147818f3309b2129401885130286042470b8e791a3a0102551c31f02c61d5c1ed828b0b361a0c7798d8b275611b4782850f07ea3cca0b1c31f0eae166c1568163085245ac25c895282c70c7c3ab83db0b360a2c0b182ad1b163bcc9d5846d1e0a3ccc018801f2535058e0b1805b085210bc933947882c70c7c3ab859b05160f6c7798d8b055a4ac49d5846d1c8a3c1479980330062007c0a1824d1c2e499c0b1818c952f00c400f8142951343541bd4a839b163bcc9d5846d1e0a143c2438f3292fb11b47998f0486db0db44be4a77819e037c0fe479b8a1e37c4343466f8c1e45aa332c4ad057d0c7e3cd831f06ea3d641bd872d21aa166c1ed801f00b2012c02886150cdd097639486172662097422286ea863f1e6c39c859b07b60a7453b87ff047e091c2e288ef28ee1994061801111d6050c018811b00c64a747b5831f089e4eac3d7c64d18e50c7e0fc85ef0f5e2a0c1f38fa3105e0c7ca284a83a4320d5c540c0e306265142332c9e31426266c4d189cb0cca027a53bca7714f341c49124a778f3622c414e83db0b36030c0088057028600c421788eb01d608dc4798fa50cdf232c9d58f531e6619ba538c5f90c724d942044a69943e18ea52acd8b0aba3782523c2db28c5289612683570066085406893f728a21d3ca6749f989b218f2337c4c10cdd22c645889f881030dec0258fd32a8e020250fd1051eae094a3cdc76128ea1e6c4f8c5df07d91e6e3b0875d0e520dd4a3a837700ae050c08b92e90bbe51d495083e90b7646c214bc29712fe0a044f84297852e09fc3cd8ea10cea)))) (q (q (ReplayFast.packedGroup 6 0xe4e075916b0d5613041a3cf53095a0ab463785d718a10ae601f80b1282e020409f85e307da0fa4085831106ae08fc117938d14b245ac1d482b88507284c32b8a0a808b1b9425681bf00720a0c77f8ef51bc6363426680450952286c27c428385161eba01ccd891e12377c74e82830516193401c41199fba3fea058c03f01620dd47ac837b06ca23a409f8a5902320fe449d4345802e2a6a08cc0b106ea1cbc01f81190a7906066a281810f4d0466058811884e324cc7fd418182d2040696c8d34816300fc05881810b3a4f6c1a2823f047a08bc8af93b7069a29dc7af81c9203607f40648beb14b209c41fb8711087a00f429f86ef06e604021a2c0b122ee02c401f93db010224fc9a1827183020ec401f418181623e1c58c876101623e1c040803f0e721d7495087290e4a0a7499993cb06ee04fc29d80b7257a1d9449f931b030209c41f683e7169a1c42138cf87089e4f2c1389465063312b415fc2bf052e252a15fcc3b002e277a0c0c70907da3d7c80d40b1807e0604058834500d60c6411f88fb000a46646c582bf16924b7218cc0b1007e0d140c0808107ae0dbc8cc805b16920c6403583cb02b20afc98d90591b163a7c21e827f2192057413043458ec202c6040803f0e721674058823f047a08bc950938d0726296419ac2b90ec90bc61788932861337d42578408848f0ae47cc40b18e7202c452080b1048e08d40c0803f01021674476845110721d7495084ad0e4e1c9439d8309090610249c68a58861306fc5ca8b9d24b22e5a058c03f0b3a020447688390302088c058875d25421ca41bb813f049a00cc227820b895a2e545ce8b9300462e620c0c181007e011c8259081271a23c452e4181807e412c840806b01020c24105805b03020c6611a841f123a29620c0d08107ae0dbc0759059263633b414e826080d701ac0c04309810200fc08485490416016c12e8269846a107c52c425d849a41640198a811449082e01f904b2331042606480d506ad02c602d853b221d020601f83d70e720dbc105808106ea3d641bd83a1053a0d94058826904ba1d94933919b273605ec1e588cb058a042416f82610a7617748df84ac84bb0dd41b2837b027e3d644748a5902320a4c3ff919911962d2420d850f087904669cd859c816300fc040837b06ea0d941d08f590416499c268811907da02c417641198e5a1ca419a8345200e4fdc016825c82130fb41f380b1073e0bb2079c03f01d30dec7ac893a810300fc0e1803f01d20204122822304160f5c39c836f051e0f2c3b2926705c60b9c1f383af1f3e33b408c82c501e6230c13040f399da00fc08480f285e33d4c25642c5925e2552130c8eb08a50426205828f0796159429d918111962a944d7873f26de22440bb882915a22b648f48ac481e70fb401f85df233103a6040823301d20d1c35191552692072453b8f5f03fa204c08482f10e1e420c98b40e98102090c1198245007e082c07480f30ec246641e58b49057e10f428786a904c10afe01e81810dca3c2c0dfc8850f8903ce2ce83ed254203ca074c03f04160914040824304660b9c7ee8ac1037e1d841e5919916920984287843d007a06043728de11b163a7c77e8f0b01d209fc18442618836313452c420d9ebe0fb20dfd0a30b39020601f81c313fa090c1198245007e082c39c808122d61aa41f395b32a9210b43f583f7063e06fc29f83730c72207caaf41bf8a76098208cc7cf1571027e27784f513d502064fe8243046600fc105873907ce0fb40e48081282e04dc1b989f10a7a1c9c50f87e88103090c119873903fa03242a481bd0fd60dcc29e87310e961672035cf13121100fe39c803f094a29e401fc03f0e72467c040809f055600fc04f823f047a08bc11b80f100d61fe415f40f1885210bc1fc869b261200c42fe869306320f8a035c03f013e020408c823d046e01ac10682c501e101ae7a9844f08a248040df803101c61a540a1806b07cd0b1604f822f01021c2c2cd420d813e083401f87f9120a16dc28941198102027c155809f1f0e00fc162823d045e08dc3188119055a2302318c5f7085210bc1fc869b21de00c42b183e38582050c8c0411987c6027c11b822f047a3e1c1ed859b058a00fc2fb8081053a1ce40788f530cca0aa4319863102320042318c0f10c621e3c33489f68ccb17dc34d90ef0982158c160891f23010f8e04f803f058a3e1c1ed859b041a1fe448284290a2613649d58290841b020440b83ec8103027c01f833f0672020444b82a506ea3d641bd811d0e5a526486a801f038a083413682a6841b3e1c2cd83db2756232a0e2cf5327ea1a52040c09f069a09bc1eb836f047e3f74332859b07b602040028aab21d62952040c665013e4e3414c8fdd045e08f411f8339067e0d2c1a6829d007e0f5c10683e3010207c407288bf0c72111485b408187b6166c1b781fd0d863d7c0e2912b119610f4225803107ee050c13c80110101083604f803f0cca166c9c68339067e0d2c1a6829d07ae202c11f859b01861f4c361820c8fa70ab44f1420d8b36030c14c85f707b63f74117823d047e1ce41b7843d1ea6083421482790102460408c81430e4e045c2d340818f1e5264541808108d63612106c5f7047e000c87784c10c5a08348ff46c38a1e432418088630005199604f8f87047a1d743948377028600c4227823f007e) (ReplayFast.packedGroup 6 0x506c7e2916522aa0d4419e829d04d6439440681d71046170c270882f219a0d8c7ac91811ed20e8c0d4831884f31ce48cf803f0b3616748bb82cd0c2604f43e1854303ee530c0de87270e56147c4b193e927b645ac82c80b3236a4fdc13993fe84a70d1c1a2803f0ec250741ed916b0d4203cc39c919f065e02a48bb938d1196094c13c915f069a4edc58c81ed051a276a13cc78f063e24fc104827905020baa129c6a101e6467c05490e509b21c0c12983a90f420fb21a3c03f065e1d84a0e83db22d61a849d59456868b00fc3b0941d07b645ac35080f30e72467c19780a922ee0dd41a2836527560ec43c788b307b608240bd8347200e1c421d8d0e505560ea63508df5215a1c0c0678b56868f3cac4b2865e84a737d426c90ad04a61d3c559434591960dac38e42f18a3e016c9ed842c85d73bcc9d5897d1b150556090813f02a90b16721846d1c7109765508411153502066b384551ad100fe01f8081124623bc1a5877a816339e40b48e4481031ce4040919f0162020401f82c505e20d144c0825d24a20dd47ac837b265e0aac9c6836504b620ac46594990a760ce41a5841b05d610f212ec3450162020411f825d0ff256ca12ec0b1007e0d141178369068e0aa44c082f101021ce45f58a590bfa0fdc4f289d92afe0e4c1b189ef04b90e86475817f02e234ea1c9cfc107cd0da64c0809907f229621a3c0b106960ce414c822f047e0d144c082c5010200fc39c938d14b200c41fb841b068e0da41b185d10eaa21821b4c0b1007e0d149c6822f130229640188beb18510baeaa682ea868f1ce499886390da60ddc45f853b087a232c1b4893c868b02c417882c5010200fc218834506ea3d641bd82ab054e4e343978365119604fc19c834b14b209b41a38f53092e124428984ac868b02c4117834513ca02c41a282a9045e08f404082f1007e27649c68beb14b212641a3c5f70e721024182863318fa0d8caad8694868b02041a2803f016208bc11e8099093229621a2c0b106960ce4117823d05e20b14040803f0e724e345f58a590bfa10241a280d929320d8c2e891a6868b17f4204844501ca14f42dd859c85e308dc37942c58162020401f939b0eba3e1c0e2823d045e1c9c3928f9b14b212648de840884d320d449d425d8d2a0f9c8dc85a6824b05dc44e8a0c813f027c50284f113d103667a9868e8163020439c919f007e03641bd813f06ea0d9439687290e5e0a747ac925101020f5c39c836f27364cbc07588cb016220d429d9161271a1e3412d869b087a0d1c49c817b07ce0b147ba8260816303641ba872f007e14f406c80b1271a3d64040939b265e232c1ba83650e5a1ca4397859d0ff228041a384ad1ea604949008451289a1a52092c43f0c6e1ef40f881f9117d03660408739233e0362079c12522a90366040803f01e6016c058938d04d203620e2c75d0ec21ca429d837681e700fc0408739086203cc8b0938d02b224fc1d887f9282e04fc48c931b049e071412e9199140214dc2568f55007a1d5212ec94f0a7a2804105c4ad073d03ce0408431007e088c147875d1f0e547c950850f0e521c941bb813f14864c6c49f81c5041503663fc94b281634584040c03f010203641ba837b271a0d9409f916b14b202c420d89dd0d5622cc06c8f5906f600fc040938d06ea02c44ee853b0526232c09f836514b20fdc16387290e5e0a741eb836f068e05ec3c982c507960982058c0b101b24e3401f837b027e0dd41b28a5905e2241412e82a1067203cc2dd849501c903ce06c80f285e300fc05880d906ea1cbc29e89f104ba00fc05880d906ea1cbc29e859306f604fc0408f59053a1ce41788393219a45dc05b88cb02f612b47a9834487270e4c2dc80b08727020405880d91eb21ef401f83750e5e177c29e42f1a1ca178c08587bd06ae0f0c1f4425d807e02c406c83750e5e14f42c9916b06f604fc39687291eb2020412e834705560d3430a82f111950d1e39c88d72b0a0f9a12ec03f016203641ba872f0bba14f206cc03f016203649c6825d069a2fac154915f03e20d349db822f0e720ac418d837d078e0d8c41282b113de1c4212ec081271a036401f825d00b609a49ed94b284bb00fc8cc80d90162020401f87390b2609741cf41019ef226c4080425d84ba45dc49f425d84ba42dc2564345868a261a15cc5750b6619da12ed0e513fd036601f80d900b64e341348081271a00fc05880d900b60ae412e88f114c9097602d82b90e720c7ca59910f049a14e410a828f22d63d5425c8953007a0ab43aa8abd04ba33b215cc53b06ee4e34415890f22d6107c35540d9807e466404080b1007e505c08c813f0b260ae406c823f045e0e4c00289e522d60d1c4994393807e036411780b1282e04fc9c68a59047e0ae429b83730102249c1c982a9067229c47a9893322d50e4e14c826307da0f9c0f888e707a9036615c803f0162505c29b85930aca020408c8373063e0e4c11a80d906820e7e3418b9a868346f425640d981020d0401f839301b20a74a0b813f0e7217bc398874f073e0e8431683a926ca0c4c3ca43a98812252c52c810919d90e86a5082be873f1ce404083930bde1cc439d80d9053a12b47a98627073e0a2c3be82971596005c4cd434185860b1c06780df01c60d021cfc39f132e2a94342897f0eb626bc23688910f0a2ff21cfc2971545)) (q (ReplayFast.packedGroup 6 0x1fbc20f8f6d0a9e082a088c3d50072235c287803f01d60444394836306ca0dcc47488cb123205ec17883f7038a0974778411187aa00e409f95a9026e011446b850f007e1ce41ba8111233a07f416d82e7046649fc88283f70886100c3a885570ac23d0417c829d057d07f61e1893f089904461ea807180721ce48718430808b00e446b83d5007e186c022837b06ee0d9c3c9811100e20424229411186ee460428780eb119604444c095b304b504462a08559058a039c04f8e151d3604446c340458072235c01f851b07aa143c39c813f026e0ca4022837323fe131c166864701320324069819f1bf656cc46581fd095a017431388d5052e22ba022c13f2b52235c287803f06ea0d94022843f02f6246421688af11fa02646fd8016808b0dd41b2803f008a111c4748918808b0dd43968137007e1d4c46b851b19a218fc29d880f062604741e185c90dd500e6529803f007201141bd822f041903be07784ac841b0ddc1b3872d0e5246041bd918701df217c47c4045807201141b982aa808b04dc09f938d007e0dd4263803b845e279201cc20d07aa143c01f83d700720dec8c0837706ca112c16582450f12090c02288cb14b210fc9998ced038a3af474d8d871c2a0bec0778fd10075112e1bb836706f64e342258453127e11342184453a94e1fba225c3770f260fcc8c34039808a00e41b9836506c61ca41ea803f123210fc178919d12750bc609b851b19a214ec0aa82f0887f111c3c94039826e04fc1ea850f007e1ce41ba8039048a1e241198045098e24649998ced00d2071402d8f050a7652ec17840458192034c3f3403986ea04dc09f803f0a360f5439c939d271a131c1c893330e4a1d446768039089a153c1fb8f6d127d00e6999850f086218043f78611083e1a642568045157606fc55684f30dca00e2218d4b305e10f561ea92b9007d0f5601f85c707a90fce4c0825a87ab0f5419e938d07e620541f443f387aa0cf41a8938d03ae03921eac03f07ce0fcc1f681c914ee0f521f9c3ed007e0fcc2cf8f5f203629dc39c8a9323023d6402b832903510fce01f83e707da072453b83f307ab17241ea442ba0f653740ad43f387da3d7c80d919307da3d7c80d803f07e624c458c43f39eb20d8c38986a3145e52cc8cc416382c610ba1e4c3c907c7167c14e410b8bca042c87284db0a250f2e3df80a88793146c3dd43c78a7653a21e1c0e301a20d5a1d8c5c10b7a1fea1d4c43d21520a7614e825308f611bc23a8d7487474eac90992ef12bd0d761ae80818102116c2368ece86bb3b1c6b284611d850b161628d3a868f26644cd899d26d626521a2c5f7063d0cae406870e846b08d42f7831e8243143c2148120863f149c48680348633349469342f18a1e12b4175c2ad17350b362fb849c853b094c14e847108d2361a14ecd7908ee3bc212cc1c51b0e3b7475e8e151c86419474d41c5838a13bc27a8ac8838b2b542788ac28353467c978405b80b6266c2c289908243094c12c4069855a2af202dc58b0b0e2b5a023d071065500fe01f804714f20dea01fc047007e04e47e98ff312063d22027cf5907a9011e01f804700b6036c2cb81f71f8a4594027918100d206ba027c03f008e013c02d80db0b2e04841b991651f8a0c44a8f81c503524ba4950828d83ae0f520e2c03f008e013c02d80db0b2e04847e2951f22ca0c441b981f70362073c93392a107920f52090d1651f8a48b40fb8ab71eb20dd4397872d214601a40d884bd096e3e1c40840db8c26243ca0e405b807e016c06d8fc503ee0dec1ae94c281b700fc09c804f00b645947e2831103ee036c17281b1039e4a8413a40dba2ca3f140fb8f59214646d40d88069839e16e48d8405b807e013c023859700ab0714a0e404f808e00fc39c859d03ee48b47e2859b027a50740da89810eca243c8da40478ec2015401f8069008e0cbc027841d2b7e0bca027c29d009e0484008404f80d2036c02d803f008e0a0421783f700aa013c3e9412181b601a401f804705020a7402d842f07f20fec09080c28503184c09e867c81b700fc0238055065e0dec09980db2b7e135206dc069130200fc06d8f59008e10bc46583f7009f10f425c916a808f00fc034826b0cde01a401f826b0936516402a932f065e26042158b9b0d06011c027827982a60aaa135c4292b66429c09e80db0f6e14fa090c1a50b4d01a6135803f0f660f6c02a832f271a0bcc0348031047e1e6c129839e80d3185409085f50be601a212cc2ad04b109ae01f832f04d600fc3d983db0e720eb413c8253119509e602a826b007e1ecc1ed8739075a232c9d5827389b220e2135c03f00aa09ac0fb8f8509b6538c289426b807e1ecc1ed80550a1e094ca2b42598a1e0962129c78f04a611ac2368d8a84a736142398f04837b31cc61f84f318b101560de825300aa4ff40de825300aa07149e5842880ab00fc2cd859d027a530c8bb805504e610b41fb826a84e7184c487426ba2ee506c39c826b25c252ca135d177027a530c02a842d07fa07dca0d90a70b8a1ce48cf915723061ca41f98f9927d22abc8da93ff0c7609ca129c1bd007e45dc129813d01b60bc429f4253a2ee06f43e88428837b094c13581bd1f0e46f20decf53007e166c2ce8613027a1f0c1dd81f7088206f4a6189630f06112a135c2530e72467c01f82791f0e50742cb81f7245a) (q (ReplayFast.packedGroup 6 0xd8c396872900164e34003803f1f1e50748a2850b22760da4465840b05020fcc11185650a1e17242e382a900a650ec15880050dca0f940aa81d90606512c8f68177112621245e78bdf09ea176a029cf2907260c7434a400ba71a001c01f805b00c2015c1a6800b06ee04e453392b900a60f2c46540538e7243941e4400b800e4e3402b805b06e60d3449f882b00a6002c39687290e5e0564030803f27164ae49ef862880171fec0058a6280af4e3402d8061000e00fc39c805706ee04e4034824d14ce09c4077874d0a463d52077c3c9073d01a60038377027204cc01f83d70e720dbc1378b0d0672243495c82eb1f4215f42cf812100d247fc543805f0922178498484bf212e10f2034c0051d3e09847599453212a395c3e68ee080af4e34030836306ce1ca402b4061800e00fca0e850b13020a0421683f906720d2c1f8405ba71a001c01f914506f60dd455b81330e5e1ca402d833d06a201a4221844700c2298c0f681cf02d645aa062ccb5081e3242034c75d0c51016e00383750e520dec099938d1eb2451402bc03f0eba1ca439788cb0afa167c31489f907e6094a022c9d503010106aa685bf236100ee2de80e4800f001c2da803e800f00fc95c800680731f5c1f6400780721f44062805b0072001c9c68041233a09cc01d837b23020ddc1f984c100a6097201dc03b008a4ccc6768057233a01a41fb9041089a09144764069898201a4122811880d30f8c034403b80761572020d38d018a016c01f844700820dec8c0837706ce0fcc3f788cb10e60f8a020c03f018a1124003805b007203bc02b83730212410441c804082131ce411a404186e6015c0748739021208cc0f4859f0afa0c1414e804100d1042682c824d19da0854034854f053903be439811081d31ce4155805706e608bc18f862b0551001e062805b007227e49c6800706f646041bb8fdd06ce0fcc26083ff0fde0832003c03900b603144fc938d000e467407480ef1fba015c26083f72082113412283c281df46747ac83750e5e4c62074d19d06720cfc9f780e9047e08f482084c1219221da003c0c500b600e401f87390ea6112431e810902223f7402b837301de0914865800681df0dcc3a980ef145d04467ac837507e618641064109818a00fc2248339069603942e5803e818b03143e8803881df0dcc39c87ed07221cc408a859f09f9031602d803f0212031400d805701de0dda062d38d018a00e48c0825d06ed031602d938d018a04440849333007200fc08f8687048a1fb408a859f0afa0b643a8839f087a205c13880c3052d047e084837300b60444075811e84e30f0c31e4265959e16a456b410980b600fc084837484bb121c41541559dfe24a46c6411180b64e340628111079e001408fc37506ee015c0a1859f0afa08140188efd1b1623ac21792eb0fa5044601f810986ce03be394872f0c51031601f805b01de0ddc1ba805704a20312077c03f0ea60442062c75303d2167c16c405b807200fc3e8805b018a4e34077919d023e04241bb83f325ed042601f80ef233a1f4439c813f026e1a1c084844d24fe08cc4764109883624fc22181092236029c05c411fa71a00fc1bd8375017604fc1f9811f088620e4084c4bf09821aa434d827081df111c2a4811f0939031602d8039007e146c39c938d11e2243c2ab92f9026e031407483b906e64412074c37506ca279419c820a818b111c0aa405b80724e343338039271a04dc34380390fa203a4077810926660e7c0758373026e00fc28d873904ba205c864815b04ca243c66880c3018a1d44676805b052d099640b851b0a7a1594132875100ba0a5c7ee863d0786135c88d429799da0f941d7834684cb146c1c8873107721aa42038f43014e131212ec43d121e12b2084c03f0a363d641bd83750176494447488cb027e1ca43968365159a00d448784ad0812122441c40ef8fa200fc28d87390ea603bc7aa81090f260ddc24e813f0a9209343548c4c821345fc1b9864681df1e4c1ba40e980721f449c688f1121e4be409b80e901de08bc41089e506963f747a1848f098103be9c688f1121e00fc28d8f5906ea02ec3968365023e232c20489e5119e12b2074c039271a00fc498848702a900e601c803f0ebe294a01cc03914a5011686a801f27bd00e601c8045271a00fc39c851b01d208bc11e8a5907ee100c07783630a9e14f2077c045271a00e401f80e9045e08f452c840307ee04241ea823f233a143c465829d0aae23e2074c10900724674074403994a6042401c804506720f54287820b047e03bc1bb82eb04b712b41e3843c81df011401c833902120f54105822f271a08f452c8031047e00fc28787290e5a0d8c07788ca84170dd4153836504d90426022803904160422106c3e31195082e01f938d06720d2c22482ee82ab152424e836706ca30da084c045007e24c41ea850f021207f411f803f0ea605520fec42904c905561ba81118e5e0d9c3144109808a4e3401c803f0a9212741b38365186e007c0848fa110a90426022938d007e152424e8753159a24c41ea850f06f614eca308264808b011452940718b3e15f40904045807e0114084918106ee1ca43968071233a23e2038c109230223a41bd83d506ee0d9c229807082130f5401c803f027e04dc08887ff02120d240fe837313ba05520fec7ff0212146c287873906ea) (ReplayFast.packedGroup 6 0x14ec018800703fe090c11a824484d3241c106805c848714eca4b815f0ebe297210dc00701f2015c0e0837b06ea14ec394875d0436013c7fc8105048509863a1876a84bf05ac12e84551c9a375212ece6302d238a212dc12104b2117c2358ec284b338ac0b48e6484370dd4394875d06f614ec0038739043609649f782aa84b30704121d49714b9086e87282aa81f3015c00380f91eb2460414a822f047e08f448c80cf01c61fac0578515043601b45ac421b8a76086c2478b58843713045ac41df849e1f7207cc057000e077c117823d0fd6296407c806d0ec208ca07cc0f9009e03340a481df045e08f452c80570fd6001c10d834f234a08ce0e08a5c8437033439c83730466154c65140f983be08bc11e8a5901f2462c018822f047a1fac134853c81f3077c117823d14b200c43f580f9230e060641a8c2881f3001c0ef823f045e08f40c0824514b21fac02b81ff0e7214ec1218725049e03e42c787650d560c24105821b12ba1142127c74b27d5090e0ef8373045e08f452c8739046749cc49d40f983fe03e4002805c83bf001c1e68057038207fc39c837b06ea494409f872f0e520d9461b821d0466094c0ef8243009e040c06794cf049e3fe40039081021e01ac6e28e5d1615090e12180c284a71cbc4ee853c83bf3e3407cc9070382009c50889a3130a284c50a8a0713a60a0c35881df01f1090ea968fb905b2037c066844702b108ce1ba805706ca494461b837b027e08cc02794cf06ca090c067824f84da22e2121c10f209508ce1ba836524a230dc1bd80070466090c122424d819e09b2122c3cd03fe221c10a836c84870dec1ba82ab000e1cbc119853b0e5a090c029c50f13f2014c31e42438a7607fc11ac20b07fe24ea119c5552a59086e260919d0415085610a817902d234c210ace1b02da34fa0aac739009e3fe408180cf0015015e8b080568237165c95c859e80af015c0aa823d042a04541bb81430236045c8b7411586c620ac0b78114842b015c52942138cae19145f3420d96aa191426f420b879a0d74022890682c700c42fe814306ee4604394811907fe2b32045c57d0b3e4604338808b120e058a045c3770e521cbc8c0873902e6013c04280cf1cba556c0458aec80af0d4c02b41d9936e064e2d589bc82331a5c1f7868c818f20d41f780c680af0554117823d14b21fac003805700c2460408c8937009d0466018815f0bfa1fac0ff8499032624dc2e984e509d2038c204930907a60d641e380c3013e086c4dd856f1379027e72e89b280c300c4077405782aa08bc11e8a590bfa00c43f5823f04461ce4137854702320d8c1948731062a1cec3a6800503b2013c7fc8105019e0344376807d0932018429e829108160fdc02b809f14ba295c2c5817683d330c42788c2683b3001c0aa822f047e08f408c83632302071419487390fd629642fe87310e9a001418a803103fe0aa402e93ef0bc21f4c03e80610a7a0fdc12d41cf81be03341ac41c5a8a642541d3411994b204641bb87290bfa126447c418194b200c4878416b952228e208cc11914b105560aa837b1eb20bfc52941638a1e009c2cf857d013e3b6a0acc3592b1d05561ba837b1eb20d9408c8918824338bc0b48e6881b31144a2680d8823f09e445c4119893224ea08ac72d00e220aa088d4131ee60aa201ac48720d200d2084c6b719b903be24c8c2881d70f9c1f4833903e2039205fc9450f0e21047ef8a5e817316247e2408b8cfe05946d98e27059e3892038c49121dd01a62fe869480c308f439c85530345014e2448408809f3fbc7a4804b06f5002e17682f50d3a4712003c00b000e021402383ec808338e422a8e3e807f390c73a8ddd02d229aa005c00706f63f4c1f6800722060dea003c007007e002c8f891651f8a164491687390eca0ec40eb8053009e499c030919b05ce20fc7ac8443008207f2027c739245a3f141d8916506220cbc1ab80fd0b7e530c5b3854d0aa6013c1b9839080a7001c0058fc522ca0c4401f922d120a00ea005c007007e002c3d280530c42091405f86a7231e49043f68375156e0fdc39490a30c51016e04c8093117a005c4a84053807e4ae49c6800b0596001c0cc8061006600c400f8053287246047ac94d50afa167c03880eb0a5e362c74f80ad0a4209fc6f090c901163ee41d04053800e002c030841500a6016c1f64061956e08cc1218a6c80b7001c0f6842b03e6232c005803f0e7200cc018801f00b6492c290884701724c2407182c880b7149401980eb0a8e1ce42878071079204f41b483bb06ee1ca421f951319da09640e290b500af3c2474d8f0107c23be2029c00b000e1ce479180710f324512005c00b22ee00fc95c938d000e002c179801f006200cc01f87ed0c42003c0298057047e0aca02bc59f073e1e6c34383a880a74e34003800b05e600c401f87ed0d0e00c43cd801f000e188401f859f001e0ea41cf8339047e082a007c0310ea618ba005d38d000e00fc005805304be0f9c1f681f3079620bc007870d254e1c42029c00b271a001c01f873900a60ddc1ba8133027a04e402b80a9049e016c2be859f075a048202dc1390e721d341f68731034a084c0f44057800e014c1bb8139027a002c01f92b90b3e232c02b8f4507d9015e0b1829c80a70d8c1b387290e5e4e34003803f00a64ae431488cb07e609cc1e4405386ca))))) (q (q (q (ReplayFast.packedGroup 6 0xd8ca7280070e7200dc0109181026e25c47ac8739045e0d8c01a8017047a1fac29e886112320fdc036823f0446001c02987d300ae010c80b843c80af1f4c39d840b0bca16d42db95510a2631ec05582b902ee39744e8405380423d6411e8971045e1fac00b9181123201b41b180070a7a0fdc0e280c30086405c21e8026802f00841b191811eb208f411794e512e2001c39c80170286166c08b8f6923420d148cf80df00a3073c2e74017800e1ce400b8051219a086a028c0350bbe00848c0853b12e23d641178919006a08f411f836329ca001c39c805118f602bc2ee8dcd211a0f4c8d08765062e1694336883680a300847ac823f002e1f4c8c0853b006a163411e8971045e1fac48c856506c6071411194e50e720e942ee8765095a46f488283050e760444154869b27de26fc028803f850627b450984f1007d01460bb8411136d005e01083631eb208bca7280070e72005c01bd19f052a0cec15489d90629005e003801718f6436c0038027002e00848c0853b006a16341b181c5000e17746e6804507a646f418889d8802f00d400385df004e00841b183a5074e460429d80350b1a3d6411e8971045e1fac0e2823f29ca001c39c85dd0b4a01143b291bd060a017408882a90d364fbc00b8037193e195c64a40378cc2246a010c007079a00dc06480d303f6008201bc007079a00d439c805300ae00dca7282370d7a1f54397872906ce43541528293152e014401380b701d203c407c83db0b82334427293df00ee06ec15540f99d9226fc79181d481e31ca439780c3008608b440a800a81d3353489c81c0816f16d4a96403780ae00dc1bb87291f1a00dc1bb837b047a20ac11f822f00ae014c003873901d210a407890cd038202dc00888b081d3001c01b837b047e009c1bb823d105608bc02b8053079a00d439c80e9219a03e400889070b6a0f6c0c68ec881f30dec9ce837706ce0f34a29819d02be058c0e08d4d1b6e05ac4c240e9800e08fc01383cd016e004448385b507b63b244df8413137102de1b3800702b6057c06f81cf023e173a01bc05700a6001c1e68a97006e549c11f8375054a5174397872928c204749ef81c10dca0b646a6830307b63b8a01bc053152e015c2828761000e071c8708036813f3b5c75486751dc500de0e38007004e014c54b8057006a00dc35d873902160e8c87e80e91e6500de00383cd00ae014c0ef80c3120e071c01a85d5013e081400d803700a208f405b826f1cce38b46b581e71c9e03e40cb42058a12050c057811712f2393c05bc5b507b5027e02b80350e72027c11e810b0555027e0e3954d0292001c1e6805700a6077c06180350e721d9408586ab016e0f6c04f41c7800e009c14e8057806a177c02b4101879a0d74080890702da059418c419d838e10aa02bc05706ee1ca43ae819c80af014c0ce9527103a00d40ce85912a5a014c00383cd00ae221c10a86c680af00d40ce8f870b2254b400385dd00ad070e2f486050bfe16620cec0530b3616d401a41818cc2196c50440b7804e09441e6873921aa02dc1b98345000a01741348e691bb239440ce897880a7014ca7286bd0e5e0d9448c823500a6001c01a8593004e177c00381c30b261af42c6952d101e53941b28919079a45840e08d4d042a28445058a15142617ac35895a5090e27b2029c0530f22014c09b82250a7a06044f98204848b0914716816d1ad509160b8817f1a6108963978b8e8437467c0e080ab815626120c0c41b0449014e029837b06ee505c117823d0e5e0d9c0c0420b8d8203d44d08d3080a700d42ef80350b26163402980070e72467c0e083cd2a5a353410a8985219a02ae2d989ec80a700d42c6952d0a7604fc2c9800700a608fc08e946106ea20ac49d83ff0bba070402b821b13c5015e8df820a80a704dc02b8821048e04dc02b80531041021e39883ff0c5a0c1434a91ff0551015e09f873906ea20ac19a813f1056014e29b8060806b001c0ff8035019225c4043804f004300846fd8093012a05cc4838db7115900d601a805329ca0d8c02b80ab14a5014e01a94e50e5e0d8c1b286bd1232014c11ac25300da081653d893a823f1ca46174053806a1af4a728365123204fc11b872f06c61ca40aa94ed000e0d9c0ff853b023e163c0af8245046a539411b872f06c61ca40aa94ed0e5a014c155411fa9ca0d8c1b28237000e07fc2ce8027023e499c223850f0aaa082a01ac03500ae081400381c10ec2018a102c0350235077e00382051f720dcc07cc1cf055500d60038057038207fc07c803506c6460414a81c5019e248c0ef8761018608ca0efc00706c60a547ac80cf12460cec11781df062a0aa2119c9850b5a281a10dc045004d00d601a918b027e04dc00380350ec2015c10d822f10421fac0368232843700d402b813f000e07041ba872f0e5220ac3ae806d14b900d600380570382086c117823d14b200d41bb834f0e521d7452e4243820a013a01ac21b045e08f452c8031048600d405b424384360dcc117823d14b21fac11f80f900ae001c0ff8739048640bc8728271048a09842ce93cb290a0524651426180620f340e0875f121a09a410a89a3139628545058a11141e0abc13042718062057c0ad890d01be173a121c21b06e608bc11e8a590062001c07c805703821ce4121804f010a0a6c38893170a92093c21c8a688487) (ReplayFast.packedGroup 6 0x22e007840701164d7ca93840500de00cc39c949101f7539411b872902aa02ba045c00b07f2101c037800f000e07046a683cd0a1e022c1818ed51dbe3b3422a81bc80df003c2fe84990d1a1a740348f2900660b0406794991509015e03780571d8611ac767406f9da601bc76e408ba83a18d4a3e80618ea61654085400f800e002c007805500c2509c58683f703361f4420080fa80c3002c003810d0016003c02a84e700660fdc20191dd283a022c08c80610eba1ca43a58377262e1bbc44d896c80c300cc6ff8d59000e07046a680331bfe10041fb801f09ce0f348bb802700c23b147538177088e4c5c37790ad01660c4c7638dd51d6a128c1678b0e823310644ad81188117003c01991dd0016022c0db8403003e015427380070e723e1c0ad86ed1e820be422880df0d3a1d34059804f0406441408f82a08117002c007840100aa022c07dc6e5088e05da045c00f07ee022c078c23f0239022e007803323ba007c04582371171022e005800f07ee507401991dd0802007c00384e70e72143c013859f0afa22e407d8049076a011c078808b06e6189a02ac09907fe2c32007c0550fa2003a0c0ced11db6117c770400f83020154005800f035206de7c386e48353549c0cd8981050210bc019803107fa01f411b8521060203fa0cdc69b299653c40cbcb0d00e317f40b78070801f060402a873920ee1b940cb800b00aa0a040c08007284e2c341fd800f02ed065e0058007284e2c34019801f0bf214ac204418d82d2399a0c0c00b01322c34247805482371d843ae872906ee04f408d41778b4e13a452d40c789be02dc5aa81130a3217a4305853280ab031ca93800b02ee01542144177a83a51d20adc0cf01a21bb2085c0070a1e09ac08840c7800e002c063815b0215050e1e681431d6e375c1678ea882c717f408c415baa4245dc01384290746090c07c414986260d620a1c3cd15d63b5c76d8dd709462bc208fc3730369042e003800b018e5484287802701f210f4214804f047e4cbca6740c7800e002ca138b0d018e08dc8a2859e818f042c0a1801f006200cc00580070b3e04f4a0e83fd018e516c98b81d1155e080c0da410b8286007c08586ad0bf210643688007001607046a683cd0b3e093c8bb813d228a18ec01388ab0536047c1058a111346272c5058a15055e3eb20a1c1430291054e0a9831d12d9054e376896f0b9d052627491af0dda033c4894143800e007c018802d079a002c2cf859d0a1e08ac09e9145098e009c45593310536050c077820b007d050e48384df1a9a26b432d80e71a75047e8c8901b0369044e0db8bcc822303e4013410b80160264586810b07f2138c00381110ec2009a088c0f90a2204141d1410b8016026458683f9283a046a081cccd19863322004c63900120aa207dc3a92a9e0aa207cc0fb27b203e4778845d1dd503ee38b876f1dde117c77440f988d2115c77c40f1800a10a438b8f051de6467424f819a81df35b476e84611da503a69e1861680ef00143ce406180c201dc65c40cba23a1b2a05fc5170b6202de5df8b7907662d92057c2ab02a60a9a055c4990a52102203fcec91d52032c0308077112901f634d90ef0b021a3203bc40f08263252030c4110826320a029c11d0d3220d43c64051923a018461b4021804226fa021c3dd02bd00d60ee81db1859008632a891a802f3aac75c82cf1bb1002e01a8017008e013c08285e5002e013c03f800b151208dc00b804f019a001c03f800b00860524544829b047e088c08280d118f63fe40678103008e00d439c8021149616447c3875d0e520ddc54b82e100a60144483803680df1154765405788be11647634053a33e33ba028c4510dda0144443805320ee06fc73581691c61014e44380be80a3096c1068b550226188c0b4804080870d8c8c087c1234100861ee815a8017159400b804f020a001c63d8ff900fe033c0648103008e01bc01a87390b1a164c863800b06c63d648c083a529ca088c117823f123204dc29b853b058601f42fe919f03461264148873b0eaa102421a86270086008401fc1810505008601f875b11162244444884f1052210c23f8021137d010e021898917e6195c27f8c3303b629f2021c043175a08640b480fa808715943ad888b1122222442788291086120423f8021071a07a2010c6070822152c5d0400b802e013c7fc80cf02061ce401094e5046e1cbc394800a8043005c02780350b1a431c2c9810501a2001c63d80cf0192040c023873900420dd41bb822f047e246409b85370a76009c028919f0e2206a40e086271a9a096c4e34021802e013c0668149006a16348638593020a001c63d8ff9008e1ce43978367008643348cf8027038235343c58c29271200840554043802e013c39787390e52032403f882b06ce014c0dc94a70085014e00b804f019e1cbc0038c7b0e721ca4aad80c900fe20ac1b38365019a052401a858d218e164c023826f0a760dcc02887c728c20704a67826d1a9a0c0c7568e6b1c62394c74981692111014624380438eca03bc355402184be096200bc0170ec200d400b802106c646047ac823d29ca1ce42c98143022e3da48cf802106c6001c8c08f59047a00d400b85930286045c8d094e501be3e1c0284037938a27044df8fdf1391005e010836323023d6411e8007002e050c08b8dcd2341005e0108f59045e)) (q (ReplayFast.packedGroup 6 0x237c4688fdf11990186a29819d0361012617280b30092047a01fc00b00121cb46ad8b0d003e018411b811506e600fc336810923fe3ca41544061801600243968d5b161a007c1b28047815e22e4126804e807f002400380688013003c0058007018a3e1c004836328723d648c094e5079e54b40f7803f03820a5406783db0b363fbc1b580c3141500fe0058009002f25c4008c09f161900260038f8700160044a728377027a002458680c901aa00fc91a8359033e024c04b83cd008e005c4854047929202dc2d7894c8013002c0088377027a03140038f870e720024023840107b6166c31380c6808f001c7c3800b001207046a6801106ea53941bb813d018a0f3c0218021879a009c1ed859b030204348178244801317e4005801106ee04f406294e506ea0f3c0218f87000e1ce40048401010e0f6c2cd8020801317e4005801106ee04f409980c529ca0dd41e7823d045e001c7c38009053618e436e82c1004e166c3b6902f01f100262fc800b00220ddc09e813306ea08f411783cf29ca3e1c003804700123ca4013876d07450026154800923fe1db40884047801600441bb813d1f0e03142cd40118e5e002c0088100807f035c06a81c10dd60182008c367018a057c7c3800701620dec11f803f0776009c1ed859b021a0044010c29f008e008201fc0b106f608fc35e800f1f0e031400580071c324cc418e832d06f64cc414d8e19063a00b41b3815f0db607d40b98027007e0202058c01f005a0d9c062815f06ca1cb40078f870016001c09e837301620fdc222947d004e0f6c2cd88b9021a477413181f5004203a406140b1801604f41b28f87018a001c70c9331063a02c40e08dff299e2d749b28d4d023204143b8801307b6166c1ac8aaf0285041670c9331063a02c40058f8716ba533c1b28373009e04f400394cf0556052404581fc81633864998831d06e6002c09e801f005a0d9c06283650e5a1ca43978007001e3e1c36d81f5020900861e68e5d0162241c01089d281630f34058810f031a38b2087cd4d09be19545c2402180423b82082d32f02be009c1ed859b021a030c0aa804f020a3ca43b680f8821b0f34483803f1dc10406a648b0c818f0f340e08d4d17de2fcc3748bf681031ab41bd822306ce057c00f802d004e0f3436d86dd022a07d40da81732322241c080808104d6159406389a31426274c50a832704f9031e2678124818b16d400740a19a9a2cec483400f8016003c4b88363161a5394054809f831e14a424c85a68133038c9be406982b6013c0a94061833e026404b83cd12e6353437c400f8016001c007810c80ab09b4151400f80aa003c030806929ca3564268895a80d3001c0058055023645dc013800f00c207046a6801f005a00cc1e682c7018e0fe41fb83fb07fa027c0348cd90142058c0b786450df24ec2050cee51d5a19140b780fa80d304f429f890f06ee51cc1af81830212043c06280a10c8a01a2087cee51daa119c6b741098092515204fc031021e18e470c863506ea093c14d890902be091404f8a10818f00cc163800703820f34a0e846328ea009c6a68cd90212031c0878163082605bc3228eca818f159c2ca8ec9018e3aa2030c6970bfa018434694e512b60ffc70c416f8b5233820b1ccc719821ae466741099d9a3ab4063c41301f5031667d8cf30d7233da050c0c501420e6c42640c5982a3062034cc9b0b563382030c01f006200cc984869702c610ec24b82c12932033c60b40558066003c003800b00aa4c24030808b02de0fd4062840b050201a408183cd1dca3ab4063819b171a090432085a918a501a65aa84df00d2191444340c5801e015400580610212001c1e683f500664c24045941d02de031ca0e80332612022c0b78007079a05dc0df80c508263b2c753819b8c8a195c4648cfc82ef001c1e683f5283a3b9410988a904810426005941d001e015498483f500c2001c0848886823b17a431291a90c0d042e93e888e8213137c05b8413041a3bd4081c0c50b521acc6718109168903ee663887f180d031e4cf8bcf0b52300465d8cb523662c4a062c103197e4d72045c237049101a605b84df16aa4b444268f1d0b522f6447f93c518550186007810f00aa1dc40058007261207041e68f87004e353403083f7283a159c2ca827719b2195c77040618c7238641ba8377053224242ce813d1d6e3b8c77086f504ed0156063806108060fdca3e800b283a001c02a84010066003c034808b01f60f341639457018a042c446899e8217143c32b864519320a2466f84ef1d8d03167658ee50df203149e4935d0205022e0038887041a022a034c0c700c2100c00580550066003c34680690d3a0b04a4c8f15019e2a12063c06108060fdc005941d00aa003c00383cd088e111428780c703823e1c01385670b2a042a045c4df110e2d540e1884d1e3a022c647410b9a9a0a1c76d40c780661a34034869d0582037c2e9408ba78a1192037c0b70226241c2b680c680c3001c1e6800b00de0704007808b00c208aca938d4d0606042a030c00b00de018439c811c823f033c2e7408b8e7238641e794e529210186045806f0066003c0058007283a0464a728375058e08fc030850f079a047c02b9456823f137c05b8887041a104c342846480c317e49af80610c690476214813d0d7a524208cc72f11a5042e2cf857d1dc5) (q (ReplayFast.packedGroup 6 0x19c0258031001a020436a80678aca14748c585b723322494a04878b127606540a0404b974616145c5400d8c9200c4006804b16960e1c4f5404b934e0036018807d0e6a16e402585ef28c2109c049937f099e224444487851e3a02040068ba92596288a006d4612492102c040807d001a16cc513400d80ce13c435684cb0e0210d419086391ee600342d98a18812748c43a9955c80971d5c2dc807d006202042da87550a3a47b4448878501560284205918701ee06842bf9403032a05040258093037e129c37d409380fa47b44488785010a13c40498700815716d45d48b8b174e1abc0f08ba0814347b444887851052222c433944b0b66028447283071499028603384f10f9211f453f843714dd024e19082b28123500459b408b892605f427482f8810f124c0be82f902b61374301408580623292040c699229d01fe1c5850080fb4cbc1454077800a1c142d8806e8063001c018406f953a0e2c5bc406b8b4636ea034c6e10dbe0392031cacf197219646654061800e00d2008c0111541016e002866280a3036ca904035800a44f4018c031071652a2018c00514e900663ac8b7c802b2f2c3a38be880230e3c4df4009a96e2a7a002c009254200d4004874f000a0d8c4b887390022018c10b8139002a1c1c1178031043d00468c080058012172401a8f870012001400880190093568c5de40198022024448e80190022012411b94e50d7a49441b2805100c230da024c0110ef21ce428e80350e9e012410e891d0032004409b813f00a2016c4158061890e1b12024c0490069016e01a88750e9e1ce41ef8731045e2c2200cc035047e0f3c00c9460806b00d4950800880a70af42614035806a0d8ca72803500c60184002805300b6062c5f04063800e00140088233190e05aa030d481006b00240028035177a16e4ad140538ff2016a01ac05b1886002401a87d100b500d62e480050b72018c2dc805b006a08bc243891d12321de201ac007000a16e40348bf300a60dec028953b03fe00f42ce806b00c200d477e4069a2ba016a030c59d00d639e202dc009254216e40028c8d00c216e402d88bb227501862dc805b000a1674a908c8c80b70024950800527aa28e202cc437023900d64418035086e250a029cbe10c822fa2002c007000a45840e04005800a001c0e095ab01e2014c20e82f3000e00140e080f100a6109411f80bb1511014e002823f1eb2001411f8007038203c4ad58651000a08fc00381c101e20024a2c8f6b00a60de402c87c7106a0b04370916680a7001c0e08005047e03c4a2c8f6b0be21ce439787291302014a002c005000e1efc0e0404f8bce01f200bc4eb1edd001600280118b720022002c0070382004400280171672001ca138196802f24ac002c0070eae07040088009123a1474027869b0b92124c2d0873f00a2049c00b918b188a30a4205856506f200bc002822300fa1d6c2f3888b109e182442540518a3a04f498c404f8eae0024471864880931474004874f0bee24d41b2836700a1011e60585a9180900fe2d78bfe802325c4008803e802b45040c780150e61010e34d8f98807f2db4003873920ee28f201bd3df23e646f201ac9d3006a2912018c5fb044100b62dd80e480570e9448b83d2804f35b4765846d1db9005ea658016803f3fbc042850d0e2500662138550802f0b742a1400f8bee158c8fe869280172d8c1d98b768013002c004800f0e72467c9709486801f1ce400490cd001e002c39c8009233e006411f8237018a010ca3b823d000e007c00b87610eba0a3c02487270e4a10a48de923d161a10242ef85a50361008623984791d8d005e1e681c11a9a005c09e941d06ee516c451835f0306027c4e58a11142a268ca478a0e803f006411f82370016002406280430e72467ca3b823d045e001c1e681c11f0e353400b813d283a184c52c83bb06ee516c4518e1906be060c04f86ad1396284450586791345006600383cd00161ce4004919f03820dd48a2872f0e524b8486691770eba08746a680c5002f10a4013859b07b601fa004c00906c63d64117800b29ca0ad4004801700150026005800f003e2c34a0881290056006404988311bf6184c06b80c90042001c0e083cd0012113402780312a4e1644851842f005a00dc04580ed06ba016a01bc0d5019200ac0ac86ab044642c403485e3048900c66fd86e5079a3534181807711b5007e0108009001e002c39c80612a4e16443b291bd003e1af41bb86ab0e52123c7c681190bbe310200fc00b0012003c03085910a5246f439c8765006216ec0ae9527003e00cc0108007079a04a409e802d008e1d843ae8223046e1c9435580870bbe00dc372806f04b200fc0df845f04b900b626f8b55110e1914016403f807e39aa016c02d0d9e020204fc6c10d7d021e25c8308810302dc26f8b5502261eb444340779c6205b46b74061803e00cc00480210dca001c0e083cd1a9a01dc11f8046807f05a40bc8e311ade3fe403040218012002c01090a3007e2c3404a866b1ab500fe005803f06ee04f4007802106ea08fc851869b0852164411794e5001217f406c80aa80df38bc090816d1fa635b2016c0b709be221c209806e8043002c01f8377027a04cc1ba823d047e08bc00380090e7203143aa815f005a2c347ab923529260284010402d82661d541ba823d0e7200b40d1406991b2) (ReplayFast.packedGroup 6 0x25042c18ffd00e2308404840718026005c4e7806703e607b401e83e700d3173441e403d8b9a1dda00bc0130c02005c0498069014600f41f4803900e2141444f40a38026024c0348017081602444a0858324ae222c42786050bce495c4488785113a05f41d786ad0f5501a6a0f88e900d1024e00b840b014602447fe8583278d005e049801301621a6ca65806901221cf42c1875b11221e144a080bf07ca0c8400b8700817f004c058869b299601a404883af0b062272034c69b07d23ddc03440b18162024e8af80928163028c04889410b061cf492b88891e3a3ff48d186b1075e4912051c3e9078a0fb403385cd0191024e04985a9135101fe25e93e480d30f1403f80a500d2079203fc07f036901360f981ed0d5202b419f937324960adc072848d29e2013441d930926ad022e800924a810f1cac34d849322de069c7a284c2810b05f4345807480ff06c408b939924a500f634d8f77035a00f41df807f01a2208a03fc3bf035a1a6c25d81232b3900f68cf872307ce0e9c1a881890d363ddc0d681232b3a21c200cd01f23bd004e009865b0032033c03f8013003219543ab830b0516190c199849308310066009865b0c0200f400c4083851603b454640198026196c30082ad0032004c145819f011601fa00cc0130cb6180405140138eae006403080130eae02c2009c019002616e47ca4019800e006404195830f46507c083872903961a242e6881880d31a6c034959c8107020c0098bd90b5a28ea00cc083011e0064041807f12561cdc791807f1256023c00980910eae021c7fe80851f0616b46128229143902162e48084810f124c2e4893b0ef102163a0943d070e26ea041c013005d01f650e80778b622c9a017c5b9012100662c283368027021406a807f0026006448e804b0c02010c9ed83d7072a00bc60d82ac805f1804002873d183e03147c1802f07a22402025c9050b6e12ec075401980320352017d25711221e1444588670e7a3e0c3588417040e1bec14295c0803324ac03f8013009600bc30080190b6a030200cc00500fe0064a7086a927662502025c07f0ece004c017892b09261dfc34d92350eca020c482871f010e22fc0be402f8d42457c9db834d0eca07241de959b0af5004e03f80130382124c01782672b02102c2b292571e3e222c356884f066205f2017c0130eae01dc00987670eae4ddc2d493f90b6a04142b580bf1139004e003806700fa004c03f8601005e030c495804b018b01fc35492571122307c30e84b28187180403f801300fa00bc19f86a9092624ac13395810aca227478f83af0d5a0f94348800320fe3c549b0402f800a1d9cacc802f029e450c4a080c3075e4d34a70407d80fa00140098601018a24ac06c804b8aca56048cc82ad0096120c2058585232e2f4a06cc01324ae222c06c8c24818b031403f407d800a004c300807d0186495c44588891e3a006406c8afd25962bfa06cc867109e03a45998b31081a2c7a00cd25711161cf4a708c0d1f0600641148b26818716d40699217055901f6009807f0926030c2da8601018201f460640c185ee0ab203ec00524ae222c00c8b27070e2aa200cc84f0b6228743d892c0802701fc009801900fa499c488407d80261d5c0e0807f000a006404a93f90b524f6c9bb40198eae01fc00981c100fa001406c87050b5a006203ec013038201fc24387570c0201f4058d3f90eae16b42af407d89261a8428384411f320c3a009c07f0fa2019c079801300fa01fc1a686a1184a24ac28e8c1f01824c64241917b0e261ab479584b111ba27ea03ec34d09f601fa009c07f11d2043c00987d10926106406c80930b5202c4429889100fa495a058c07f009e2edc0588a9c802701fc3b3834d00260316249892b0187560402785651c01004e474810d021216ec00986cd0fe102566fc810e80f3147403c8f6e81171a6c83b84930e3e1dfc20c817d11ea140c04a40838d5248d43b287230e3e020a017c6a90eca1c7c7928493185245bc2db808b02fa01d401780c32002031445f410f8d52124c83b87210e3e169c0be81d10d9a048c2818968821b054490f8507233e4524391871f00261b34041828d22a5013e28e849304ce30a4205802f009e1812084c5070b7637e435083c10e1e180c24587fa81070aec8a6808323a212ea06cc4931259033e00288c6802707c4009407f81b201fc0678a9b01b2033c3ab85b30e09041651f8b2882031a5c91d40f9800a21a2078c69709ed03b634b84f7168503a60c286e32581036e9c790b281b3033c06ac00700cd033e00280cf0d9226da069c3870af22ca2067c387143a032e2d98b2481930d2c19c84c901c902562748094818f001447740c38036030a05dc699017501b628f806c818b03244b340c381a6064205dc0e30db100b691685b7005902ce924957d230d02c699b8af2812b1c4c54787fb012a23a4a1583431ab502ae28e91872222328a018c72b026a150a006d19b00620034050d445070e0762040d4b116550036040800d0382453c05085b90bb102860e080a903ee063c0d88201236a3f12049d593153d01f62698385153e161454c400d801a00c4033ca4f071e0e144d2401383f2048a006c085001a1a9c9b9832300260cfc0654055875e42ca006c52d010a003434f945f090a0d340a593d300a9012e5ea85851731003600680810062)))) (q (q (ReplayFast.packedGroup 6 0x122036c763233630e2030cb3900da01842d4806b177901b603085a900d64ddc002806e80c301ac03086a922d64fe2031c06304ca16a4047406180d62c14045806107021c62035c06b0ec500be01780a880d7053459c405f977e16a45ec403f80be00fc5fd405f8b521bf202dc3f50462135202ac74b0ea6166a029c13113ae29240958b3c80a315a47c940198032092a027c257085212f4a614041809e01440208e4280a3116422f8e36809f38fc71d846b1c650136162804d1a5e187c69e404d88f211cc71b402d805a1dd4027402d809a2e647c3875d0e4e1c940278051114226d41c18a9900a60a3c5c685b1005a289a029c73328ea2e442d58b8b1e46258457788a900e22e4a028cb991f0e4a845ce93631729013e02680071645013640d800504aa2a62022c1b50362045ca9e4043855e0b548b99436804f010c5fb80270b722f5a013c061166a000c0c58b7106c22fbc58082af0bd603042d48bbd0a3a016c01393d70642201402a83ea8087251c3b38045177a010c5f986a10b522f5c00185b70b7607dc283818b0ff621c4559832a8087000c021404580064f6c5f980439602062c00ac04516e1000e34d80532b46124c0018bf308322fa434d85b5012a11040278bcb002a45ac580840b00a200bc59a8bbd16e214648bb8be1015a17a438d884c8007010c2dc86f1000628e402184930d36251c3b2871f0b7616dc03d804c80a73e645de404397ae16a40218bbc809f124c04a892c80071a6c2d885ad177a2f5c5cd8737092616e42da85b71796000c5f48437009e43345f9404f97d22fdc37882fd05f217c45f040038b5a2f5c2d88bbd0b76124c34d89470832000c2b18bf3117e0af4029804f1ee201e4053800e809f1a6c0cc85f7128e16c45de8b9b22da124c2dc851d02fa2f842b18bf70d5a16ec02f865700da0af402988a100f2029c427804e808b2fbc35882af173601ac5f080bd008a030c5de406b8182195c03540c3855e1ac406784830cf621ac452805e808b1ac416585b11472030c0228b34817b03145d682af17362f5c27a80c9017a2fa43f285a917790326358887b10f2219c78e91b6817741d405d91fc818b16ac5eb86b1055e03148b4886f0fc6202406a82230191035615783251e220b5416b8aa5170e0c8404e800514722cd402a9002818b0abc24180c5019f14742d3805f030622844018867028e0e72064c6b122d221b4433883310f62e6c2f684f10c961bfc5f482d328c2102c25540c58b5e2ef2061c0c3000e2e1a061c00507b103061148227166a001455240ad8452439a022c673160216e45fb805f1142219c4018045177a16bc5d680c116e2062c05640c190ce0abca1b80ada2ba2f82022c6730a3a01145b894d1055e060c33d84830b4d011602880451735017e2da85710ed1016e02d8fa5230e12f47cc405b9f320144352805f0d361aa43508be116e22fbc5808bf3055e17ac02d8007166a08a401380ad036604a418682d10dea1a02056c22906c217ac0c1851d29a24f5c402405b80a21a845f986a91602017c5b88b87064e009c02d8b34804f14740134051815a07dc0288b5e815b02b406181b10182169426040c1815a06d409e80c30a760302061d2950a0e2fcc5cd80ad1f321a9434d86a917c22fbc0c58b010cae17ac5b880c50bc6030c81781b4818b15143d981290f6a2cd2061c50717e62e6c32b89c70e6e178c0618129027a2cd4114830d0bd641dc5f740c38f3e150ca418172815b02b4580809b1f321a9434d86a117c22fbc0c58bf317362dc432b82af0f2e014459a40c19f0a2d7a022d2292a66271c3cf851d0a8654b429e818f2452177c2ee958703623fe402240278e6e0d8437b907717c22fbc11485eb05aa4f5c3ef4021804e00846b4846b1ac902fe54a8aa6816311e422f8d66814b114422780d11879021e043844e8147003421086188127264c10487a8804b00940498adc814304ec3dc8960812f1d149e2951b2771024e5ad83831415020e325808281231adc82a408f8cb233aa045cb170b522c52043c0f70775021607d8ccf1996081c66340598452191402c40838756216406e407582fa01d48b7893703a21a2a03dc6d7057901c6427818514e64b02036d4c90b6e0392034cdcd07a5013634d84c30d1a43bc052868a805f1a6c7969170802f001c00b865b0c86197401781ab010500be00b865b0c020ab200bc013002e00bc7e2833f00cd00be050801700ce0cfc0098601015a492c07f80970422088c11c8069012200bc026856500da20b2026c73d0eb63e0c4458ffd109e18342059252805f1804009801700ce01a4048873d067e03fc111924b012e160c0178f83009a3ff2034c33f01fe492c10880970d52560c7cc914307da0134a11402f815a06c419f808b2675005e00b801300ce00b68b28fc5062224140164017811e005ca079442802f004c00b93db00d245941978043075e15944a08ffd269a00ba034c017008601a404889410c023ff461082ad0b1616144d54069802e1cdc00987cb11d2019c03881ed00d200f41f340698026005c39b87cb00ce0e5c474806880e3004c00b87370f96019c1cb88e900d20fa200bc013002e0cbc2b29165075e16e404240178026005c0f681f300ce273c2c180710d424edc1a683af00f6021644e809080e3004c00b81f303da01c4043808480e3) (ReplayFast.packedGroup 6 0x4ac01e814507b62f2c5f48b9b0b3610dc0198e0e807b00640108025006a001459a812b17962fa400e8b9b010e10dc01e8e110c9619145f98be1069a2c644ab91930a1a3d2201ec02117d22f2c5cd84370aee006401a8005010e0074a96803d0a76010458c84ad17e6178c325805c808300d400e8905113500f671e816d02d235f47e98e6e806b0084015802f80ce51c4552402b800e007200fc69f003d009651c8387071e28740028a168043007400c828f1f0e1d740038725028a00845138a33145a28ac50e8437025e0e0c0198a171c22192c3228a3714620d3458c92bd20ae464a010c28f004216c45d840219f0e0a3c01085b1176d008600e8f87000e00641478145004200ac0178025086e00cc708864b24d100ce5a480a51bea1144227920101c60384019816104da03d4026816d01ce11ac691402f851e0074003802b1f0e008400c8145005e2cbc5948a8b0ca610dc0398e11014a34aa017c383005d00960798019000e05141a68b1909f63fe4052802515e22bd45798afb081e10dc4b58e06805704b40958b26804b0d3427d8001013a2e845d384371c2219148bb8ba4804300640038145005a014c0b380f315322bbc1a68b1909f63fe43b98b8a803b0064014828f003a001401e838914c10076530837f00f9006600c801d00521d842ee8042803b00648b28fc503ee48b418881d701ca03f40d885b903ae09d200cc4db01a2038c01292a100321d748b287290e96008401590a31e2a00d47a48089003a2a1416f8187058500d6012875d0e9600648b292a101c61ca4010802b1e2a428c0688035030e4c1c52382a6806b00d4012875d0e9600648b292a101c61ca4010802b1e2a16440688a8519da0d0454c4035804a1d743a5801922ca4a840718729004200ac78a90a3051e03440228a85008e0dd44c082e30c1e4c6a010c0250eba1d2c00c916501c216440b092a101a2038c01a80411a3e173c67680bf153201445a4802080831d743a5872522ca164495080a51136228c06380411035011e68f85cf195101068b284ad008e3fbc44d86150081011606880e3008a0d649218432808b4f2c9fe8428806b00943ae874b003245943b0856501c216440b0828f2542177c2728035000a0114024890700a2220201ac0e101a2038c06b93070fea0d6a012c02922ca3f1401285c30b1100960128029806a2d7a012c0d11f0a001c2b284e50b7a166c39b8f99004a00b40148959009e12b47fc889b2985013e0fb853b0a6a530c0d7807f155d00a60fb8fc51f0a00a404482e9095a14eca6140259f8a0d343ec91770049006639992a10b221d841478099105e54a43ae856500aa3f143b281f7000e46f4022804f16324f2c3ec93fd266a10a400c817b012501167fc8044809f00b40038fc5095a013c8ae86a70c1e516405783c280874a84021805701720f3202bc0430eba1ca49508e8700ae3f140fb84bb01fa513a02bc06901be12d2021c75d0e5252e48b280430eba1d8414780550b22114495892a100ae241c028825513162734002842280af4a842c8828f0ec215943ae805508a2010c447804880a303bc0588ecf08ce35a2024d16502e60854094811316aa02dc443851900a21e042564043851e3fe40248fd31fe6001402240418082015c0b28b5509be191402140499ff216443b092a1111e06d2023c3cd120e015a021ce151c2211544518e0a807f2d7c58c8066807b285c017c5b1153900a61f683e906220d5a007cb39007a0184165892b005e01ac037803f10fa0c9c0218081000a4f341aa804718721964113889900524014036869b09261ad4007805f079a0ecc7424043807e21f4037892b16720184165802f00d60d841c0804900e230e4950806300be40141d9804280e301bc1c0804900c208a40148f8700d900a6030806f007e21f4193892b16720b2c017806b268a19042f48029109e055c802887b01361a6c24988c50e0100fe59c806f007e4f349e5838b009101be01e84a0807f00140408b390d420e0401f406d976e16a45e8406380c64cba01ec03d1671018e24980ba807b457401e4043855e010a01ec03d002e30e201ec03d000e020201ec03d008f1cd483e8b38807b00f461c40438d620e640e688090e2a229c8d1403fa146012201ec03d1256428c64680610596009a01ec03f007a2ce403082cb125600bc34d86a1008e0d8403185eb055e010c1d781cd0eba1d2c3a4810280871a8434d94f50085018e41386411f0e33742d48cbc808f011c3208f87180616a4604404380c208a402186ad1f121d743a58102807b00fc0cf8061045224ac1658c8d005e1a6c350827b28f6018c03683af00de0b543ef87db0fe6214443282d123de14c41f383e9010a07b401e406f80c23234350892b059600bc13d869b28f6482c036c5eb055e0d8411490b3039a201440387f310a21f8416891ef05aa14c437a8cca807f018411482cb125600fc646802f0d3609ec037947a807f00fca8f8b38807f018411482cb125602a40368465007e01be6dd82af09da2134190880101b501b64958061059602a4114806d200a36ec42b87f700de3e1c5db406f8b5232841b8812f1f0e280a036c0610d4224ac16580a9200a018411491ab109a2004036804706c20abc276920b073101b603082292356213443281eb00d72d942d48b6880c301ac030806d002e)) (q (ReplayFast.packedGroup 5 0x5c00c8b211652078c2b98b231f0e46f45978645086e39c40858efc80330004007875f2542000c1bf8b891f0e2dd45bd8b810c8a10dc04b82fd170623845c24017965a0dfc5bf40158002003c00185ab0b5a0034008875f1f0e00545d28bc317b62e4c9e5951f17be020c5ee40158002003c7c3875f25421cdc00b83ad002a03340f98038802f16ac5c58baf17422e9c3228437012e0bf45d488e117550056000800f0eba1c9c7c380032796456c0168f4904260004007875d279600b439b83ad22121c9c7c3875f25424ac48de805d03da328c05581a50972039c07a89a11a75004600787370b5a16ac0148025175a2f847918026801b000c3ab83870052009400b800d01f20042006c62101422c92001c001137a22dc001800d0052271c00b89bf0b5616b44db897912c21084018400d800226f495089c9136a00344df8015138a13d4ab88f871381005600a88e11385005600689bf000626d495089c90ebe26ec3ae874b1382191404b400d800600344db8013a1ee2582006c0010325000e00780018032000400189c7051e2aa2001c7570052001c00c800112f2000c2d989b680070064009915d10d1000600085910006251c00085910056000c014802f120a0064012800d113648c401e400d800216440158003005200bc4828019002a007c0064015802a00042c8802b0006006c014802f120a007400fc08d22860cfc0f882a90556083c15882630075007601a8591003a2fcc5f086570b8e1ddc0f883e903a6017200ec90507da0f9c15482ab03e20c6c373820f01ca0af442284490959006e3ba8b46802b000c0008591005200ac017890500321cd411d907d001b2c0401280b5175a02740068015246217040b8817f1f72344200ac00d246216342e08fb91a3205b46d9400d8ab62882001c0010b2200a4015802f120a00640128013070e21a448a8b230b16000c11d8ae522ba02d4592809d001a193c1458661165e03c44a0400d8056000400c8d1b1bc205d42c68a2080073d247f7801b00b60032000c01d000e00cc00f80190042009400e8b3502560e0c552803f128e0df400c80411602000c5f9834d020213ec5d680b3013a000407b857f022e24148af906d076d000e5fb89470b662eb4001804b002901062d9814f175900fe01980210032009401ec5b1177900d61a684fa806700640108025070e00cc0158076806700ac1c380190026007c0108025165a1f94065401f803200840128035000a00cc009838701a62cb45978b29007a2c9c0518b23003e2504930889110b616cc06e8b2500ca2cc200fc01f007d00f600c80210b620092019c035000a00640108025166a) (q (ReplayFast.packedGroup 3 0x2e4459590a3001e2f3c2f4801115ee03cc0a68bd517461adcad2400f9722003c5e88bd90d3e258434c8bd50a1e1b945d184f1006e3bea008c22900b2008c35c8bd5233e2f4a006c0051655002e00180010b5616b4007800d001616b42d5801101422eb49508f870eba2ebc5c58ba70e7645dc5d584f50121004651480130049002e2d585ad0002003c006800300224a843af800b145a28a44258a3b0a3a289c7c3875d14661c943228075012e28d2005c001001e000c2d585ad001a00443af92a1002a005ca138005027a45148c08ff706ee22d41e68c45013e002c5d740178002003c00185ab0b5a0034008875f2542) (ReplayFast.packedGroup 1 0x8003001600245eb8007282a2df45958389000a2a7a004c387001a0022003c00b00021ccc9508f870eba2f645e887290e4a1cec3a68bc1000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35246 : (runProg 6 (evenMask 217) (s35246,get4 s35246 0) p35246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h64 h76 h91 h94 h100 h109 h111 h116 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s35246 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z808,(R Z4875 u76 76),Z808,Z808⟩,⟨(R u65 Z1700 65),Z5545,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z7081,Z2560,Z2560⟩⟩,⟨⟨(R Z188 u76 76),Z3830,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u28 Z979 28),Z5050,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1843,Z5714,Z1843,Z1843⟩,⟨Z2749,Z7508,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z365 71),Z4176,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),(R (R Z5220 u27 27) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,Z5866,Z2058,Z2058⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7835 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z568,(R Z4746 u76 76),Z568,Z568⟩,⟨(R u28 Z1407 28),(R (R Z5438 u27 27) u91 91),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2257,Z6869,Z2257,Z2257⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3645,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z859,Z4950,Z859,Z859⟩,⟨Z1755,(R Z5595 u100 100),Z1755,Z1755⟩,⟨Z2623,Z7198,Z2623,Z2623⟩⟩,⟨⟨Z269,Z3882,Z269,Z269⟩,⟨(R Z1017 u92 92),(R (R Z5096 u27 27) u91 91),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u46 Z1926 46),Z5752,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 Z2812 126),(R Z7632 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4300,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,(R (R Z5314 u27 27) u91 91),Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z6739,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2952 121)⟩,⟨⟨Z663,(R Z4773 u76 76),Z663,Z663⟩,⟨Z1485,(R (R Z5455 u27 27) u91 91),Z1485,Z1485⟩,⟨(R u111 (R u109 Z2332 109) 111),Z6894,(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z906,Z4984,Z906,Z906⟩,⟨Z1791,(R Z5665 u100 100),Z1791,Z1791⟩,⟨Z2667,Z7278,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z314 7),(R Z4010 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1070,Z5138,Z1070,Z1070⟩,⟨(R Z1972 u110 110),Z5781,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2848,Z7729,Z2848,Z2848⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4354 u27 27) u91 91),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1220,(R Z5357 u100 100),Z1220,Z1220⟩,⟨Z2186,Z6785,Z2186,Z2186⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4808 u27 27) u76 76) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1583,(R (R Z5474 u27 27) u91 91),Z1583,Z1583⟩,⟨(R u111 Z2434 111),Z6942,(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3799,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,Z5014,Z947,Z947⟩,⟨Z1825,(R Z5695 u100 100),Z1825,Z1825⟩,⟨Z2683,Z7453,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z331 71),Z4052,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1108,Z5188,Z1108,Z1108⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5845,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z2866,(R Z7792 u116 116),Z2866,Z2866⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4504 u100 100),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u57 Z1242 57),(R (R (R Z5419 u27 27) u91 91) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2235,Z6835,Z2235,Z2235⟩,(R (R (R Z3123 u92 92) u116 116) u128 128)⟩,⟨⟨Z775,(R (R Z4846 u76 76) u100 100),Z775,Z775⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5497 u27 27) u91 91),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u111 Z2489 111),(R Z7032 u116 116),(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R Z4891 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,Z5567,Z1706,Z1706⟩,⟨(R Z2584 u58 58),Z7147,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3858,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z983,Z5067,Z983,Z983⟩,⟨Z1898,Z5734,Z1898,Z1898⟩,⟨Z2761,(R Z7520 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4194 u27 27) u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),Z5242,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,Z5872,Z2071,Z2071⟩,⟨Z2920,(R Z7848 u116 116),Z2920,Z2920⟩⟩,⟨⟨Z628,(R Z4754 u76 76),Z628,Z628⟩,⟨(R u28 Z1411 28),(R (R Z5442 u27 27) u91 91),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨Z2261,Z6877,Z2261,Z2261⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3656,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z882,(R (R Z4955 u27 27) u91 91),Z882,Z882⟩,⟨(R Z1759 u100 100),Z5610,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2652,Z7258,Z2652,Z2652⟩⟩,⟨⟨Z291,(R (R Z3915 u27 27) u91 91),Z291,Z291⟩,⟨(R (R Z1021 u92 92) u116 116),Z5102,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1937,Z5759,Z1937,Z1937⟩,⟨(R u126 Z2818 126),Z7656,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z440,(R (R Z4318 u27 27) u91 91),Z440,Z440⟩,⟨Z1198,(R (R Z5318 u27 27) u91 91),Z1198,Z1198⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6744,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u121 Z2957 121)⟩,⟨⟨Z683,(R Z4789 u76 76),Z683,Z683⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5460 u27 27) u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6899 u116 116),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z911,(R Z4992 u100 100),Z911,Z911⟩,⟨Z1808,(R Z5670 u100 100),Z1808,Z1808⟩,⟨Z2671,Z7298,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z318 71),(R Z4024 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1075,Z5145,Z1075,Z1075⟩,⟨Z1977,Z5785,Z1977,Z1977⟩,⟨Z2853,Z7772,Z2853,Z2853⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4368 u27 27) u91 91),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1224,Z5363,Z1224,Z1224⟩,⟨Z2198,(R Z6791 u116 116),Z2198,Z2198⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4812 u27 27) u76 76) u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1595,(R (R Z5478 u27 27) u91 91),Z1595,Z1595⟩,⟨(R u111 (R u109 Z2439 109) 111),Z6974,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3805,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z967 u91 91),Z5018,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1829,(R Z5700 u100 100),Z1829,Z1829⟩,⟨Z2688,(R Z7459 u116 116),Z2688,Z2688⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4064 u27 27) u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1118,Z5201,Z1118,Z1118⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5849,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z2874,Z7799,Z2874,Z2874⟩⟩,⟨⟨(R u28 Z552 28),Z4674,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1279 121),(R (R Z5424 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2244,Z6851,Z2244,Z2244⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨Z783,(R Z4852 u76 76),Z783,Z783⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5501 u27 27) u91 91),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2509 57),Z7046,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3611,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R Z4899 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,Z5575,Z1724,Z1724⟩,⟨(R Z2607 u116 116),(R Z7156 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z987 28),Z5082,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1903,Z5739,Z1903,Z1903⟩,⟨(R Z2769 u125 125),(R Z7586 u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4246,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),Z5267,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2078 u100 100),Z6714,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨(R u109 Z638 109),(R Z4761 u76 76),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u28 (R Z1415 u27 27) 28),(R (R (R Z5447 u27 27) u91 91) u100 100),(R u28 (R Z1415 u27 27) 28),(R u28 (R Z1415 u27 27) 28)⟩,⟨Z2274,Z6885,Z2274,Z2274⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3670,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,(R (R Z4960 u27 27) u91 91),Z894,Z894⟩,⟨Z1763,Z5640,Z1763,Z1763⟩,⟨Z2658,Z7264,Z2658,Z2658⟩⟩,⟨⟨Z295,(R Z3986 u76 76),Z295,Z295⟩,⟨Z1044,(R Z5129 u100 100),Z1044,Z1044⟩,⟨Z1954,Z5773,Z1954,Z1954⟩,⟨Z2827,(R Z7680 u116 116),Z2827,Z2827⟩⟩,⟨⟨Z459,(R (R Z4330 u27 27) u91 91),Z459,Z459⟩,⟨Z1207,(R (R Z5323 u27 27) u91 91),Z1207,Z1207⟩,⟨(R u46 Z2154 46),Z6755,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z4799 u27 27) u76 76) u91 91),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1556,(R (R Z5464 u27 27) u91 91),Z1556,Z1556⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6912,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z916,(R Z5000 u100 100),Z916,Z916⟩,⟨(R Z1816 u100 100),(R Z5678 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2675,(R Z7368 u116 116),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z322 71),(R Z4032 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1082,Z5159,Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z5796,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2857,Z7778,Z2857,Z2857⟩⟩,⟨⟨(R Z514 u27 27),(R Z4472 u100 100),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1228,Z5378,Z1228,Z1228⟩,⟨(R u111 Z2220 111),Z6806,(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4832 u76 76),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1603,(R (R Z5489 u27 27) u91 91),Z1603,Z1603⟩,⟨(R u111 Z2446 111),Z6988,(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3505⟩⟩,⟨⟨⟨Z156,Z3818,Z156,Z156⟩,⟨Z971,Z5027,Z971,Z971⟩,⟨Z1833,(R Z5704 u100 100),Z1833,Z1833⟩,⟨Z2692,(R Z7472 u116 116),Z2692,Z2692⟩⟩,⟨⟨(R u7 Z341 7),Z4084,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1126 u94 94),(R (R Z5211 u27 27) u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2042,Z5854,Z2042,Z2042⟩,⟨Z2878,(R Z7810 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u28 Z556 28),Z4712,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5429 u27 27) u91 91),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2248,Z6856,Z2248,Z2248⟩,(R u111 Z3254 111)⟩,⟨⟨Z794,(R Z4861 u76 76),Z794,Z794⟩,⟨(R u1 Z1663 1),(R (R Z5505 u27 27) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),Z7059,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R (R Z4922 u27 27) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,Z5586,Z1735,Z1735⟩,⟨(R Z2612 u116 116),(R Z7172 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3868,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z997,(R (R (R Z5090 u27 27) u91 91) u100 100),Z997,Z997⟩,⟨(R u109 Z1914 109),Z5744,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u126 Z2803 126),Z7623,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4264,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),Z5297,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),Z6727,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2946 57)⟩,⟨⟨Z652,(R Z4765 u76 76),Z652,Z652⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5451 u27 27) u91 91) u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2291 u76 76),Z6889,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z902,(R (R Z4964 u27 27) u91 91),Z902,Z902⟩,⟨Z1787,(R Z5657 u100 100),Z1787,Z1787⟩,⟨(R Z2662 u116 116),(R Z7270 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z3996 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1054,(R Z5134 u100 100),Z1054,Z1054⟩,⟨Z1962,Z5777,Z1962,Z1962⟩,⟨Z2836,(R Z7703 u116 116),Z2836,Z2836⟩⟩,⟨⟨Z483,(R (R Z4344 u27 27) u91 91),Z483,Z483⟩,⟨Z1213,(R Z5340 u100 100),Z1213,Z1213⟩,⟨Z2171,Z6760,Z2171,Z2171⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4803 u27 27) u76 76) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1578 u27 27),(R (R Z5469 u27 27) u91 91),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u111 (R u109 Z2430 109) 111),Z6928,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z940,Z5007,Z940,Z940⟩,⟨Z1821,(R Z5691 u100 100),Z1821,Z1821⟩,⟨Z2679,(R Z7421 u116 116),Z2679,Z2679⟩⟩,⟨⟨(R u71 Z327 71),(R Z4040 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5178,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),Z5841,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2862,(R Z7785 u116 116),Z2862,Z2862⟩⟩,⟨⟨(R Z519 u27 27),(R Z4490 u100 100),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1232,Z5404,Z1232,Z1232⟩,⟨Z2224,(R Z6816 u116 116),Z2224,Z2224⟩,(R u28 Z3091 28)⟩,⟨⟨Z758,(R (R Z4840 u76 76) u100 100),Z758,Z758⟩,⟨(R u28 Z1611 28),(R (R Z5493 u27 27) u91 91),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2472,(R Z7007 u116 116),Z2472,Z2472⟩,Z3524⟩⟩,⟨⟨⟨Z164,Z3826,Z164,Z164⟩,⟨(R u28 Z975 28),Z5039,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1837,Z5710,Z1837,Z1837⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7484 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z4128,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),(R (R Z5216 u27 27) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,Z5860,Z2052,Z2052⟩,⟨Z2897,(R Z7825 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u28 Z563 28),(R (R (R Z4736 u27 27) u76 76) u91 91),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1339 u94 94),(R (R Z5433 u27 27) u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2252,(R Z6861 u116 116),Z2252,Z2252⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z804,(R Z4866 u76 76),Z804,Z804⟩,⟨(R u65 Z1692 65),Z5532,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z7070,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z809 u76 76),(R Z4884 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1701 65),Z5546,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,Z7114,Z2576,Z2576⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3833,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z980,Z5053,Z980,Z980⟩,⟨Z1871,Z5715,Z1871,Z1871⟩,⟨Z2751,(R Z7510 u116 116),Z2751,Z2751⟩⟩,⟨⟨(R u71 Z366 71),Z4177,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),(R (R Z5221 u27 27) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2059,Z5868,Z2059,Z2059⟩,⟨Z2907,(R Z7838 u116 116),Z2907,Z2907⟩⟩,⟨⟨Z599,(R Z4747 u76 76),Z599,Z599⟩,⟨(R u28 Z1408 28),(R (R Z5439 u27 27) u91 91),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2258,(R Z6872 u116 116),Z2258,Z2258⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3647,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R (R Z4952 u27 27) u91 91),Z864,Z864⟩,⟨Z1756,(R Z5596 u100 100),Z1756,Z1756⟩,⟨Z2632,(R Z7200 u116 116),Z2632,Z2632⟩⟩,⟨⟨Z287,Z3883,Z287,Z287⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z5099 u27 27) u91 91),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1928,Z5754,Z1928,Z1928⟩,⟨(R u126 Z2813 126),Z7639,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4304,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1193,(R (R (R Z5315 u27 27) u91 91) u100 100),Z1193,Z1193⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6740,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u46 Z667 46),(R Z4782 u76 76),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1487,(R (R Z5457 u27 27) u91 91),Z1487,Z1487⟩,⟨(R u111 (R u109 Z2334 109) 111),Z6895,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,Z4986,Z907,Z907⟩,⟨Z1802,(R Z5666 u100 100),Z1802,Z1802⟩,⟨Z2668,(R Z7285 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z315 7),(R Z4012 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1072,Z5141,Z1072,Z1072⟩,⟨(R Z1974 u110 110),Z5782,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2849,Z7769,Z2849,Z2849⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4358 u27 27) u91 91),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1221,(R Z5358 u100 100),Z1221,Z1221⟩,⟨(R Z2187 u110 110),Z6786,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4809 u27 27) u76 76) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1588,(R (R Z5475 u27 27) u91 91),Z1588,Z1588⟩,⟨(R u111 Z2435 111),(R Z6944 u116 116),(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3800,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z950,Z5015,Z950,Z950⟩,⟨Z1826,(R Z5696 u100 100),Z1826,Z1826⟩,⟨Z2684,Z7454,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z332 71),Z4058,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1109,Z5190,Z1109,Z1109⟩,⟨(R u71 Z2019 71),Z5846,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2868,Z7793,Z2868,Z2868⟩⟩,⟨⟨Z548,(R Z4510 u100 100),Z548,Z548⟩,⟨(R u121 Z1268 121),(R (R Z5420 u27 27) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2239,(R Z6837 u116 116),Z2239,Z2239⟩,(R u126 Z3204 126)⟩,⟨⟨Z777,(R (R Z4847 u76 76) u100 100),Z777,Z777⟩,⟨Z1640,(R (R Z5498 u27 27) u91 91),Z1640,Z1640⟩,⟨Z2498,(R Z7036 u116 116),Z2498,Z2498⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3606,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z4892 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,Z5569,Z1712,Z1712⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7150 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z984 28),(R (R Z5073 u27 27) u91 91),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u109 Z1899 109),Z5735,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2764,(R Z7562 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4196 u27 27) u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),Z5245,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2072,Z6030,Z2072,Z2072⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z7851 u116 116),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z631,(R (R Z4756 u76 76) u100 100),Z631,Z631⟩,⟨(R u28 Z1412 28),(R (R (R Z5443 u27 27) u91 91) u100 100),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2262,(R Z6879 u116 116),Z2262,Z2262⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3658,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z885,(R (R Z4956 u27 27) u91 91),Z885,Z885⟩,⟨(R Z1760 u100 100),Z5634,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2655,Z7260,Z2655,Z2655⟩⟩,⟨⟨Z292,(R Z3974 u76 76),Z292,Z292⟩,⟨(R (R Z1022 u92 92) u116 116),Z5122,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R Z1947 u54 54),Z5770,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2821,(R Z7658 u116 116),Z2821,Z2821⟩⟩,⟨⟨Z452,(R (R Z4320 u27 27) u91 91),Z452,Z452⟩,⟨Z1203,(R (R Z5320 u27 27) u91 91),Z1203,Z1203⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6746 u116 116),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u121 Z2961 121)⟩,⟨⟨Z689,(R Z4792 u76 76),Z689,Z689⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5461 u27 27) u91 91),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6900,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z912,(R Z4995 u100 100),Z912,Z912⟩,⟨(R Z1813 u100 100),(R Z5671 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2672,Z7303,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z319 71),(R Z4026 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1076,Z5146,Z1076,Z1076⟩,⟨(R u7 Z1981 7),Z5786,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2854,(R Z7774 u116 116),Z2854,Z2854⟩⟩,⟨⟨Z493,Z4372,Z493,Z493⟩,⟨Z1225,Z5370,Z1225,Z1225⟩,⟨(R Z2210 u47 47),Z6793,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4824 u76 76),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R Z1600 u91 91),(R (R Z5479 u27 27) u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u111 (R u109 Z2440 109) 111),Z6977,(R u111 (R u109 Z2440 109) 111),(R u111 (R u109 Z2440 109) 111)⟩,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3806,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z968 u91 91),Z5019,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1830,(R Z5701 u100 100),Z1830,Z1830⟩,⟨Z2689,Z7460,Z2689,Z2689⟩⟩,⟨⟨(R u7 Z336 7),(R Z4074 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1121,(R (R Z5208 u27 27) u91 91),Z1121,Z1121⟩,⟨Z2030,Z5850,Z2030,Z2030⟩,⟨Z2875,(R Z7801 u116 116),Z2875,Z2875⟩⟩,⟨⟨Z553,Z4682,Z553,Z553⟩,⟨(R u121 Z1280 121),(R (R Z5425 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2245,Z6852,Z2245,Z2245⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z784,(R Z4856 u76 76),Z784,Z784⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5502 u27 27) u91 91),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z2512 57),Z7048,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R Z4901 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,Z5578,Z1726,Z1726⟩,⟨(R Z2608 u116 116),Z7158,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3863,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z988 28),Z5083,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u109 Z1905 109),Z5740,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2770 u125 125),Z7604,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4254 u27 27) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),Z5271,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2079 u100 100),Z6723,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨(R u109 Z641 109),(R Z4762 u76 76),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u28 (R Z1419 u27 27) 28),(R (R (R Z5448 u27 27) u91 91) u100 100),(R u28 (R Z1419 u27 27) 28),(R u28 (R Z1419 u27 27) 28)⟩,⟨Z2280,Z6886,Z2280,Z2280⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3677,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,(R (R Z4961 u27 27) u91 91),Z895,Z895⟩,⟨(R Z1764 u100 100),Z5641,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2659,Z7265,Z2659,Z2659⟩⟩,⟨⟨Z296,(R Z3988 u76 76),Z296,Z296⟩,⟨Z1046,(R Z5131 u100 100),Z1046,Z1046⟩,⟨Z1956,Z5774,Z1956,Z1956⟩,⟨Z2828,(R Z7683 u116 116),Z2828,Z2828⟩⟩,⟨⟨Z472,(R (R Z4332 u27 27) u91 91),Z472,Z472⟩,⟨Z1209,(R (R Z5324 u27 27) u91 91),Z1209,Z1209⟩,⟨(R Z2160 u58 58),Z6756,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z4800 u27 27) u76 76) u91 91),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1557,(R (R Z5466 u27 27) u91 91),Z1557,Z1557⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6913,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,Z5002,Z917,Z917⟩,⟨Z1817,(R Z5688 u100 100),Z1817,Z1817⟩,⟨Z2676,Z7369,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z324 71),(R Z4034 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1088,Z5163,Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z5800,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2858,(R Z7780 u116 116),Z2858,Z2858⟩⟩,⟨⟨Z515,(R Z4474 u100 100),Z515,Z515⟩,⟨Z1229,Z5379,Z1229,Z1229⟩,⟨(R u111 Z2221 111),Z6807,(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z748 71),(R Z4836 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1604 u91 91),(R (R Z5490 u27 27) u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u111 Z2452 111),(R Z6990 u116 116),(R u111 Z2452 111),(R u111 Z2452 111)⟩,Z3506⟩⟩,⟨⟨⟨Z161,Z3823,Z161,Z161⟩,⟨(R u28 Z972 28),Z5036,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1834,(R Z5705 u100 100),Z1834,Z1834⟩,⟨Z2719,(R Z7477 u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z342 7),Z4096,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1127 u94 94),(R (R Z5212 u27 27) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2044,Z5855,Z2044,Z2044⟩,⟨Z2884,(R Z7813 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u28 Z558 28),Z4716,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1322,(R (R Z5430 u27 27) u91 91),Z1322,Z1322⟩,⟨Z2249,Z6857,Z2249,Z2249⟩,Z3255⟩,⟨⟨Z798,(R Z4862 u76 76),Z798,Z798⟩,⟨(R u1 Z1666 1),(R (R Z5506 u27 27) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z7062,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),Z4927,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,(R Z5588 u100 100),Z1743,Z1743⟩,⟨Z2613,Z7193,Z2613,Z2613⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z999,(R (R Z5091 u27 27) u91 91),Z999,Z999⟩,⟨Z1920,Z5745,Z1920,Z1920⟩,⟨(R u126 Z2806 126),(R Z7625 u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4274,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),Z5301,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2112 121),(R Z6729 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z653,(R Z4766 u76 76),Z653,Z653⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5452 u27 27) u91 91) u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6890,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3694,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z903,(R (R Z4965 u27 27) u91 91),Z903,Z903⟩,⟨Z1788,(R Z5659 u100 100),Z1788,Z1788⟩,⟨(R Z2663 u116 116),Z7273,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4002 u76 76) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1058,(R Z5135 u100 100),Z1058,Z1058⟩,⟨Z1966,Z5778,Z1966,Z1966⟩,⟨Z2837,Z7723,Z2837,Z2837⟩⟩,⟨⟨Z484,(R (R Z4346 u27 27) u91 91),Z484,Z484⟩,⟨Z1215,Z5348,Z1215,Z1215⟩,⟨Z2177,(R Z6762 u116 116),Z2177,Z2177⟩,Z3018⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4804 u27 27) u76 76) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1579 u27 27),(R (R Z5470 u27 27) u91 91),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u111 (R u109 Z2431 109) 111),Z6934,(R u111 (R u109 Z2431 109) 111),(R u111 (R u109 Z2431 109) 111)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z941 u27 27),Z5009,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1822,(R Z5692 u100 100),Z1822,Z1822⟩,⟨Z2680,Z7439,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z328 71),(R Z4044 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,Z5180,Z1103,Z1103⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5842,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨Z2863,Z7787,Z2863,Z2863⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4492 u100 100),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1233,Z5406,Z1233,Z1233⟩,⟨(R u111 Z2226 111),Z6817,(R u111 Z2226 111),(R u111 Z2226 111)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z770,(R (R Z4842 u76 76) u100 100),Z770,Z770⟩,⟨(R u28 Z1612 28),(R (R Z5494 u27 27) u91 91),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2479 u47 47) u64 64),Z7023,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3527⟩⟩,⟨⟨⟨Z165,Z3827,Z165,Z165⟩,⟨Z976,Z5040,Z976,Z976⟩,⟨Z1838,Z5711,Z1838,Z1838⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7488 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4130 u27 27) u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R (R Z5217 u27 27) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2053,Z5862,Z2053,Z2053⟩,⟨(R (R Z2899 u54 54) u64 64),Z7826,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z564,(R Z4737 u76 76),Z564,Z564⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5434 u27 27) u91 91),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2253,Z6864,Z2253,Z2253⟩,Z3318⟩,⟨⟨(R Z805 u76 76),(R Z4870 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1694 65),Z5535,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z7073,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z810 u76 76),(R Z4886 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1703 65),Z5548,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7124,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R Z190 u100 100),Z3835,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u28 Z981 28),(R (R Z5058 u27 27) u91 91),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1894,Z5716,Z1894,Z1894⟩,⟨Z2757,Z7513,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z367 71),Z4179,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),Z5237,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2064,Z5869,Z2064,Z2064⟩,⟨Z2908,(R Z7844 u116 116),Z2908,Z2908⟩⟩,⟨⟨Z620,(R Z4749 u76 76),Z620,Z620⟩,⟨(R u28 Z1409 28),(R (R Z5440 u27 27) u91 91),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2259,Z6874,Z2259,Z2259⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3649,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z871,(R (R Z4953 u27 27) u91 91),Z871,Z871⟩,⟨Z1757,Z5601,Z1757,Z1757⟩,⟨Z2634,Z7234,Z2634,Z2634⟩⟩,⟨⟨Z288,Z3884,Z288,Z288⟩,⟨(R Z1019 u116 116),(R (R Z5100 u27 27) u91 91),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1931,Z5755,Z1931,Z1931⟩,⟨(R u126 Z2815 126),(R Z7641 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4306,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1195,(R (R Z5316 u27 27) u91 91),Z1195,Z1195⟩,⟨(R u121 Z2123 121),Z6741,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2955 121)⟩,⟨⟨Z679,(R (R (R Z4784 u27 27) u76 76) u91 91),Z679,Z679⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5458 u27 27) u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u111 (R u109 Z2336 109) 111),Z6896,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3718,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,Z4989,Z908,Z908⟩,⟨Z1803,(R Z5668 u100 100),Z1803,Z1803⟩,⟨Z2669,(R Z7288 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z316 7),(R Z4014 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1073,Z5142,Z1073,Z1073⟩,⟨(R Z1975 u110 110),Z5783,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2850,Z7770,Z2850,Z2850⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4362 u27 27) u91 91),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1222,(R Z5360 u100 100),Z1222,Z1222⟩,⟨(R Z2188 u110 110),Z6788,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4810 u27 27) u76 76) u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1589,(R (R Z5476 u27 27) u91 91),Z1589,Z1589⟩,⟨(R u111 Z2437 111),Z6955,(R u111 Z2437 111),(R u111 Z2437 111)⟩,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3801,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z964 u91 91),Z5016,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1827,(R Z5698 u100 100),Z1827,Z1827⟩,⟨Z2685,Z7456,Z2685,Z2685⟩⟩,⟨⟨(R u71 Z333 71),Z4060,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1114,(R (R Z5193 u27 27) u91 91),Z1114,Z1114⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5847,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z2872,(R Z7796 u116 116),Z2872,Z2872⟩⟩,⟨⟨(R u28 Z549 28),Z4516,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u121 Z1270 121),(R (R Z5421 u27 27) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,Z6848,Z2242,Z2242⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z779,(R Z4849 u76 76),Z779,Z779⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5499 u27 27) u91 91),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7038,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3609,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z4893 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1715,Z5570,Z1715,Z1715⟩,⟨(R (R Z2586 u54 54) u58 58),Z7153,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z985 28),(R Z5076 u100 100),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1900,Z5736,Z1900,Z1900⟩,⟨(R Z2766 u125 125),(R Z7576 u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z386,Z4201,Z386,Z386⟩,⟨(R u71 Z1158 71),(R Z5253 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2076,Z6674,Z2076,Z2076⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨(R u109 Z632 109),(R Z4758 u76 76),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u28 Z1413 28),(R (R (R Z5444 u27 27) u91 91) u100 100),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2269,(R Z6883 u116 116),Z2269,Z2269⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z887,(R (R Z4957 u27 27) u91 91),Z887,Z887⟩,⟨(R Z1761 u100 100),Z5636,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2656,Z7261,Z2656,Z2656⟩⟩,⟨⟨Z293,(R Z3976 u76 76),Z293,Z293⟩,⟨Z1023,(R Z5127 u100 100),Z1023,Z1023⟩,⟨Z1951,Z5771,Z1951,Z1951⟩,⟨Z2825,Z7659,Z2825,Z2825⟩⟩,⟨⟨Z453,(R (R (R Z4322 u27 27) u91 91) u100 100),Z453,Z453⟩,⟨Z1204,(R (R Z5321 u27 27) u91 91),Z1204,Z1204⟩,⟨(R u46 Z2147 46),Z6749,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z699 u94 94),(R Z4793 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1499 u125 125),(R (R Z5462 u27 27) u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6909,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z913,(R Z4997 u100 100),Z913,Z913⟩,⟨(R Z1814 u100 100),(R Z5673 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2673,Z7362,Z2673,Z2673⟩⟩,⟨⟨(R u71 Z320 71),(R Z4028 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1077,Z5151,Z1077,Z1077⟩,⟨(R u7 Z1984 7),Z5787,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2855,Z7775,Z2855,Z2855⟩⟩,⟨⟨Z497,Z4380,Z497,Z497⟩,⟨Z1226,Z5371,Z1226,Z1226⟩,⟨(R u111 Z2216 111),Z6795,(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z742 71),(R (R Z4826 u76 76) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1601 u91 91),(R (R Z5480 u27 27) u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z6978,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3808,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z969 u91 91),Z5020,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1831,(R Z5702 u100 100),Z1831,Z1831⟩,⟨Z2690,(R Z7466 u116 116),Z2690,Z2690⟩⟩,⟨⟨(R u7 Z339 7),Z4080,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1123 u94 94),(R (R Z5209 u27 27) u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2036,Z5851,Z2036,Z2036⟩,⟨Z2876,(R Z7806 u116 116),Z2876,Z2876⟩⟩,⟨⟨(R u28 Z554 28),Z4684,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1282 u91 91),(R (R Z5426 u27 27) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2246,(R Z6854 u116 116),Z2246,Z2246⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨Z787,(R Z4857 u76 76),Z787,Z787⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5503 u27 27) u91 91),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2518 57),Z7049,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R Z4903 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1728,Z5579,Z1728,Z1728⟩,⟨(R Z2610 u116 116),(R Z7165 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3864,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z989,(R (R Z5088 u27 27) u91 91),Z989,Z989⟩,⟨(R u109 Z1908 109),Z5741,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R Z2771 u125 125),Z7608,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4256 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),Z5275,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u100 100),Z6725,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u109 Z644 109),(R Z4763 u76 76),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1447,(R (R (R Z5449 u27 27) u91 91) u100 100),Z1447,Z1447⟩,⟨(R Z2289 u100 100),Z6887,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z899,(R (R Z4962 u27 27) u91 91),Z899,Z899⟩,⟨Z1765,(R Z5653 u100 100),Z1765,Z1765⟩,⟨(R Z2660 u116 116),Z7266,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z297,(R (R (R Z3990 u27 27) u76 76) u91 91),Z297,Z297⟩,⟨Z1049,(R Z5132 u100 100),Z1049,Z1049⟩,⟨Z1957,Z5775,Z1957,Z1957⟩,⟨Z2829,Z7697,Z2829,Z2829⟩⟩,⟨⟨Z473,(R (R Z4334 u27 27) u91 91),Z473,Z473⟩,⟨Z1210,(R (R Z5325 u27 27) u91 91),Z1210,Z1210⟩,⟨Z2164,Z6757,Z2164,Z2164⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R (R Z4801 u27 27) u76 76) u91 91) u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1563,(R (R Z5467 u27 27) u91 91),Z1563,Z1563⟩,⟨(R u111 (R u109 Z2428 109) 111),Z6920,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3782,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z924,Z5005,Z924,Z924⟩,⟨Z1819,(R Z5689 u100 100),Z1819,Z1819⟩,⟨Z2677,(R Z7390 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z325 71),(R Z4036 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5175,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z5838,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2859,Z7781,Z2859,Z2859⟩⟩,⟨⟨(R Z517 u27 27),(R Z4478 u100 100),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1230,Z5380,Z1230,Z1230⟩,⟨(R u111 Z2222 111),Z6812,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R Z3069 u91 91)⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z4838 u76 76) u100 100),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R Z1605 u91 91),(R (R Z5491 u27 27) u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2454,Z7001,Z2454,Z2454⟩,Z3517⟩⟩,⟨⟨⟨Z162,Z3824,Z162,Z162⟩,⟨Z973,Z5037,Z973,Z973⟩,⟨Z1835,(R Z5706 u100 100),Z1835,Z1835⟩,⟨Z2735,(R Z7481 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z343 7),Z4112,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1128 u94 94),(R (R Z5213 u27 27) u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2047,Z5857,Z2047,Z2047⟩,⟨Z2885,(R Z7817 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u28 Z560 28),(R Z4733 u76 76),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R (R Z5431 u27 27) u91 91) u100 100),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2250,Z6858,Z2250,Z2250⟩,(R u111 Z3256 111)⟩,⟨⟨Z799,(R Z4864 u76 76),Z799,Z799⟩,⟨(R u1 Z1672 1),(R (R Z5507 u27 27) u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z7064,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R (R Z4937 u27 27) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,(R Z5591 u100 100),Z1744,Z1744⟩,⟨Z2619,Z7194,Z2619,Z2619⟩⟩,⟨⟨Z267,Z3880,Z267,Z267⟩,⟨Z1002,(R (R Z5092 u27 27) u91 91),Z1002,Z1002⟩,⟨Z1924,Z5748,Z1924,Z1924⟩,⟨(R u126 Z2807 126),Z7626,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4276,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),Z5304,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6731,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u121 Z2949 121)⟩,⟨⟨Z654,(R Z4767 u76 76),Z654,Z654⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5453 u27 27) u91 91) u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6892,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z904,Z4980,Z904,Z904⟩,⟨Z1789,(R Z5660 u100 100),Z1789,Z1789⟩,⟨(R Z2664 u116 116),Z7274,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4004 u76 76) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1060,(R Z5136 u100 100),Z1060,Z1060⟩,⟨Z1969,Z5779,Z1969,Z1969⟩,⟨Z2839,(R Z7725 u116 116),Z2839,Z2839⟩⟩,⟨⟨Z485,(R (R Z4350 u27 27) u91 91),Z485,Z485⟩,⟨Z1217,(R Z5353 u100 100),Z1217,Z1217⟩,⟨(R Z2183 u110 110),Z6763,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4806 u27 27) u76 76) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1581,(R (R Z5471 u27 27) u91 91),Z1581,Z1581⟩,⟨(R u111 Z2432 111),Z6937,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3469⟩⟩,⟨⟨⟨Z88,Z3793,Z88,Z88⟩,⟨(R Z942 u27 27),Z5010,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1823,(R Z5693 u100 100),Z1823,Z1823⟩,⟨Z2681,Z7440,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z329 71),(R Z4046 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1105,Z5181,Z1105,Z1105⟩,⟨(R u71 Z2013 71),Z5843,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2864,(R Z7789 u116 116),Z2864,Z2864⟩⟩,⟨⟨(R Z541 u76 76),(R Z4494 u100 100),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1234,Z5409,Z1234,Z1234⟩,⟨(R u111 Z2232 111),Z6825,(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R (R (R Z3119 u92 92) u116 116) u128 128)⟩,⟨⟨Z771,(R (R Z4843 u76 76) u100 100),Z771,Z771⟩,⟨Z1614,(R (R Z5495 u27 27) u91 91),Z1614,Z1614⟩,⟨(R u111 Z2485 111),(R Z7029 u116 116),(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3528⟩⟩,⟨⟨⟨Z166,Z3828,Z166,Z166⟩,⟨Z977,Z5045,Z977,Z977⟩,⟨Z1839,Z5712,Z1839,Z1839⟩,⟨(R (R Z2744 u54 54) u61 61),Z7490,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4148,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R (R Z5218 u27 27) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2054,Z5863,Z2054,Z2054⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7828 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4739 u76 76) u100 100),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1405 28),(R (R Z5436 u27 27) u91 91),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2254,Z6865,Z2254,Z2254⟩,Z3319⟩,⟨⟨(R Z806 u76 76),(R Z4872 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1695 65),Z5541,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),Z7076,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3594,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,(R Z4887 u76 76),Z811,Z811⟩,⟨(R u65 Z1704 65),Z5549,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7145,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3854,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z982,(R Z5061 u100 100),Z982,Z982⟩,⟨(R Z1897 u45 45),Z5732,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2758,Z7518,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z368 71),Z4192,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),Z5240,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2070,Z5871,Z2070,Z2070⟩,⟨Z2914,Z7845,Z2914,Z2914⟩⟩,⟨⟨(R Z625 u45 45),(R (R (R Z4753 u27 27) u76 76) u91 91),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u28 Z1410 28),(R (R Z5441 u27 27) u91 91),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2260,(R Z6876 u116 116),Z2260,Z2260⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z877,(R (R (R Z4954 u27 27) u91 91) u100 100),Z877,Z877⟩,⟨Z1758,Z5602,Z1758,Z1758⟩,⟨Z2651,Z7244,Z2651,Z2651⟩⟩,⟨⟨Z289,Z3886,Z289,Z289⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z5101 u27 27) u91 91),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u46 Z1935 46),Z5757,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u126 Z2816 126),Z7652,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z436,Z4308,Z436,Z436⟩,⟨Z1197,(R (R Z5317 u27 27) u91 91),Z1197,Z1197⟩,⟨(R u121 Z2125 121),Z6743,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2956 121)⟩,⟨⟨Z680,(R (R Z4787 u76 76) u100 100),Z680,Z680⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5459 u27 27) u91 91),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6897,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z910,(R Z4991 u100 100),Z910,Z910⟩,⟨Z1805,(R Z5669 u100 100),Z1805,Z1805⟩,⟨Z2670,Z7295,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z317 7),(R Z4022 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1074,Z5144,Z1074,Z1074⟩,⟨(R Z1976 u110 110),Z5784,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2852,Z7771,Z2852,Z2852⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4364 u27 27) u91 91),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1223,(R Z5361 u100 100),Z1223,Z1223⟩,⟨Z2189,Z6789,Z2189,Z2189⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4811 u27 27) u76 76) u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1594,(R (R Z5477 u27 27) u91 91),Z1594,Z1594⟩,⟨(R u111 (R u109 Z2438 109) 111),(R Z6957 u116 116),(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3803,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z966,Z5017,Z966,Z966⟩,⟨Z1828,(R Z5699 u100 100),Z1828,Z1828⟩,⟨Z2686,Z7457,Z2686,Z2686⟩⟩,⟨⟨Z334,(R (R Z4062 u27 27) u91 91),Z334,Z334⟩,⟨Z1115,Z5198,Z1115,Z1115⟩,⟨(R u71 Z2022 71),Z5848,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2873,Z7798,Z2873,Z2873⟩⟩,⟨⟨Z551,Z4564,Z551,Z551⟩,⟨(R u121 Z1271 121),(R (R Z5422 u27 27) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2243,Z6849,Z2243,Z2243⟩,Z3211⟩,⟨⟨Z780,(R Z4850 u76 76),Z780,Z780⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5500 u27 27) u91 91),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2507,Z7044,Z2507,Z2507⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3610,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z4896 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,Z5571,Z1723,Z1723⟩,⟨Z2605,Z7154,Z2605,Z2605⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z986,Z5078,Z986,Z986⟩,⟨(R u109 Z1902 109),Z5737,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2767 u125 125),Z7584,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z387,Z4244,Z387,Z387⟩,⟨(R u71 Z1161 71),Z5266,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2077 u100 100),Z6713,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R Z2928 u128 128)⟩,⟨⟨(R u109 Z635 109),(R Z4759 u76 76),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u28 Z1414 28),(R (R (R Z5445 u27 27) u91 91) u100 100),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2271,Z6884,Z2271,Z2271⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,(R (R Z4959 u27 27) u91 91),Z892,Z892⟩,⟨(R Z1762 u100 100),Z5637,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2657,(R Z7263 u116 116),Z2657,Z2657⟩⟩,⟨⟨Z294,(R Z3980 u76 76),Z294,Z294⟩,⟨Z1032,(R Z5128 u100 100),Z1032,Z1032⟩,⟨Z1953,Z5772,Z1953,Z1953⟩,⟨Z2826,(R Z7665 u116 116),Z2826,Z2826⟩⟩,⟨⟨Z456,(R (R Z4326 u27 27) u91 91),Z456,Z456⟩,⟨Z1205,(R (R Z5322 u27 27) u91 91),Z1205,Z1205⟩,⟨(R u46 Z2149 46),Z6751,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u121 Z2963 121)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4797 u76 76),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1553,(R (R Z5463 u27 27) u91 91),Z1553,Z1553⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6911,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z915,(R Z4998 u100 100),Z915,Z915⟩,⟨(R Z1815 u100 100),(R Z5676 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2674,Z7366,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z321 71),(R Z4030 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1079,Z5155,Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z5788,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2856,Z7777,Z2856,Z2856⟩⟩,⟨⟨Z500,Z4412,Z500,Z500⟩,⟨Z1227,Z5375,Z1227,Z1227⟩,⟨Z2217,(R Z6804 u116 116),Z2217,Z2217⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z745 71),(R Z4831 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1602 u91 91),(R (R Z5488 u27 27) u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u111 Z2444 111),(R Z6980 u116 116),(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3503⟩⟩,⟨⟨⟨Z141,Z3809,Z141,Z141⟩,⟨Z970,Z5025,Z970,Z970⟩,⟨Z1832,(R Z5703 u100 100),Z1832,Z1832⟩,⟨Z2691,Z7470,Z2691,Z2691⟩⟩,⟨⟨(R u7 Z340 7),Z4082,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1124 u94 94),(R (R (R Z5210 u27 27) u91 91) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2041,Z5852,Z2041,Z2041⟩,⟨Z2877,Z7808,Z2877,Z2877⟩⟩,⟨⟨Z555,Z4698,Z555,Z555⟩,⟨Z1288,(R (R Z5427 u27 27) u91 91),Z1288,Z1288⟩,⟨Z2247,Z6855,Z2247,Z2247⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨Z788,(R Z4859 u76 76),Z788,Z788⟩,⟨Z1659,(R (R Z5504 u27 27) u91 91),Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z7056,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R (R Z4906 u27 27) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,Z5582,Z1729,Z1729⟩,⟨Z2611,(R Z7168 u116 116),Z2611,Z2611⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3866,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z990 28),(R (R Z5089 u27 27) u91 91),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1909,Z5742,Z1909,Z1909⟩,⟨(R u126 Z2800 126),(R Z7621 u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4260,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),Z5296,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2082 u100 100),Z6726,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u57 Z2945 57)⟩,⟨⟨Z646,(R Z4764 u76 76),Z646,Z646⟩,⟨Z1461,(R (R (R Z5450 u27 27) u91 91) u100 100),Z1461,Z1461⟩,⟨(R (R Z2290 u76 76) u100 100),Z6888,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3375⟩⟩,⟨⟨⟨Z35,Z3690,Z35,Z35⟩,⟨Z901,(R (R Z4963 u27 27) u91 91),Z901,Z901⟩,⟨Z1773,(R Z5656 u100 100),Z1773,Z1773⟩,⟨(R Z2661 u116 116),Z7267,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z298,(R (R (R Z3992 u27 27) u76 76) u91 91),Z298,Z298⟩,⟨Z1053,(R Z5133 u100 100),Z1053,Z1053⟩,⟨Z1960,Z5776,Z1960,Z1960⟩,⟨Z2830,Z7701,Z2830,Z2830⟩⟩,⟨⟨Z476,(R (R Z4342 u27 27) u91 91),Z476,Z476⟩,⟨Z1212,(R (R Z5326 u27 27) u91 91),Z1212,Z1212⟩,⟨Z2166,Z6759,Z2166,Z2166⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z705,(R (R (R Z4802 u27 27) u76 76) u91 91),Z705,Z705⟩,⟨(R Z1574 u27 27),(R (R Z5468 u27 27) u91 91),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z6923,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z938 u27 27),Z5006,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1820,(R Z5690 u100 100),Z1820,Z1820⟩,⟨Z2678,(R Z7393 u116 116),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z326 71),(R Z4038 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5176,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),Z5840,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2860,Z7783,Z2860,Z2860⟩⟩,⟨⟨(R Z518 u27 27),(R Z4488 u100 100),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1231,Z5381,Z1231,Z1231⟩,⟨Z2223,Z6814,Z2223,Z2223⟩,Z3071⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z4839 u76 76) u100 100),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1606,(R (R Z5492 u27 27) u91 91),Z1606,Z1606⟩,⟨(R u46 Z2469 46),Z7005,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3519⟩⟩,⟨⟨⟨Z163,Z3825,Z163,Z163⟩,⟨Z974,Z5038,Z974,Z974⟩,⟨Z1836,(R Z5707 u100 100),Z1836,Z1836⟩,⟨(R (R Z2740 u54 54) u61 61),Z7482,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4124,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,(R (R Z5215 u27 27) u91 91),Z1129,Z1129⟩,⟨Z2049,Z5858,Z2049,Z2049⟩,⟨Z2888,Z7823,Z2888,Z2888⟩⟩,⟨⟨(R u28 Z562 28),(R Z4734 u76 76),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5432 u27 27) u91 91),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2251,Z6859,Z2251,Z2251⟩,(R u111 Z3257 111)⟩,⟨⟨Z800,(R Z4865 u76 76),Z800,Z800⟩,⟨(R u65 Z1689 65),(R (R Z5508 u27 27) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),Z7067,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R Z4940 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,(R Z5593 u100 100),Z1746,Z1746⟩,⟨Z2620,Z7197,Z2620,Z2620⟩⟩,⟨⟨Z268,Z3881,Z268,Z268⟩,⟨Z1008,(R (R Z5095 u27 27) u91 91),Z1008,Z1008⟩,⟨Z1925,Z5750,Z1925,Z1925⟩,⟨(R u126 Z2809 126),(R Z7628 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4296,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),(R (R Z5313 u27 27) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),Z6733,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2951 121)⟩,⟨⟨Z657,(R (R (R Z4769 u27 27) u76 76) u91 91),Z657,Z657⟩,⟨Z1484,(R (R Z5454 u27 27) u91 91),Z1484,Z1484⟩,⟨(R (R Z2294 u76 76) u100 100),Z6893,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z905,Z4981,Z905,Z905⟩,⟨Z1790,(R Z5661 u100 100),Z1790,Z1790⟩,⟨Z2665,(R Z7276 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z309 7),(R Z4006 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1067,(R Z5137 u100 100),Z1067,Z1067⟩,⟨(R Z1971 u110 110),Z5780,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2847,(R Z7728 u116 116),Z2847,Z2847⟩⟩,⟨⟨Z486,(R (R Z4351 u27 27) u91 91),Z486,Z486⟩,⟨Z1219,(R Z5356 u100 100),Z1219,Z1219⟩,⟨(R Z2185 u110 110),Z6784,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4807 u27 27) u76 76) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1582,(R (R Z5472 u27 27) u91 91),Z1582,Z1582⟩,⟨(R u111 Z2433 111),Z6940,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3795,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z943 u27 27),Z5011,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1824,(R Z5694 u100 100),Z1824,Z1824⟩,⟨Z2682,Z7443,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z330 71),(R Z4048 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1106,Z5185,Z1106,Z1106⟩,⟨(R u71 Z2016 71),Z5844,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2865,Z7790,Z2865,Z2865⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4502 u100 100),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1235,Z5417,Z1235,Z1235⟩,⟨(R u111 Z2233 111),(R Z6827 u116 116),(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨Z774,(R (R Z4845 u76 76) u100 100),Z774,Z774⟩,⟨(R u28 Z1623 28),(R (R Z5496 u27 27) u91 91),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u111 Z2487 111),Z7030,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3530⟩⟩,⟨⟨⟨Z179,Z3829,Z179,Z179⟩,⟨(R u28 Z978 28),Z5047,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1842,Z5713,Z1842,Z1842⟩,⟨Z2748,(R Z7499 u116 116),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z364 71),Z4168,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),(R (R Z5219 u27 27) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2055,Z5864,Z2055,Z2055⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7832 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4742 u76 76),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1406 28),(R (R Z5437 u27 27) u91 91),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2256,(R Z6867 u116 116),Z2256,Z2256⟩,Z3322⟩,⟨⟨(R Z807 u76 76),(R Z4874 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1698 65),Z5544,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),Z7078,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3586⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35246 ok35246)
