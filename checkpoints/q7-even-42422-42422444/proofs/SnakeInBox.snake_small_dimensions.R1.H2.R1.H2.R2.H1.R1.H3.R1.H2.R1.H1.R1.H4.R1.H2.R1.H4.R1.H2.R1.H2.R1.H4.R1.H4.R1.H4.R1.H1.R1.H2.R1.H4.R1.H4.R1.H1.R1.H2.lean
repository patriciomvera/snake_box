import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s32430 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 90117) (lf 90117)) (node (lf 12819095707) (lf 9150503887250951602216) (lf 12819095707) (lf 12819095707)) (node (lf 14564335815) (lf 7674521151578461880332) (lf 14564335815) (lf 14564335815)) (lf 1892521)) (node (node (lf 92919001391241) (lf 10201686040) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005875364007) (lf 15033172026) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843434573) (lf 7674728321559367811092) (lf 62127843434573) (lf 62127843434573)) (lf 1974385)) (node (node (lf 11879456905) (lf 981884783653765174) (lf 11879456905) (lf 11879456905)) (node (lf 11879702699) (lf 1117021358502264890) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568218308758) (lf 7453367399271520305184) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 14093884496544902529086)) (node (node (lf 2214797333) (lf 136349643374616) (lf 2214797333) (lf 2214797333)) (node (lf 34638576148511) (lf 6272523563778688778248) (lf 34638576148511) (lf 34638576148511)) (lf 9371954918371161129118) (lf 3195173))) (node (node (node (lf 1597573) (lf 3424613) (lf 1597573) (lf 1597573)) (node (lf 15100813471) (lf 15435874348) (lf 15100813471) (lf 15100813471)) (node (lf 1663051) (lf 7969732107153134878732) (lf 1663051) (lf 1663051)) (lf 131407411765419)) (node (node (lf 42334217805837) (lf 11274616843) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288670217) (lf 123159530176596) (lf 3288670217) (lf 3288670217)) (node (lf 16175079633) (lf 7453232285785140805654) (lf 16175079633) (lf 16175079633)) (lf 974947)) (node (node (lf 12013723795) (lf 1117009265149542484) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795094032) (lf 8855446078252865290324) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1777817) (lf 7453340379872779288612) (lf 1777817) (lf 1777817)) (lf 3293443)) (node (node (lf 119307280490633) (lf 9150620972045170425880) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819243169) (lf 5903651732698609958920) (lf 12819243169) (lf 12819243169)) (lf 1013431976446263456) (lf 3522861))) (node (node (node (lf 1409392645) (lf 3408241) (lf 1409392645) (lf 1409392645)) (node (lf 12013854883) (lf 1117004865827602476) (lf 12013854883) (lf 12013854883)) (node (lf 59928820162629) (lf 8781559983183671934988) (lf 59928820162629) (lf 59928820162629)) (lf 7315497005)) (node (node (lf 81605370723245044590002182) (lf 12214255627) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827831894059) (lf 131956428636256) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698569923) (lf 7010483408616565243930) (lf 14698569923) (lf 14698569923)) (lf 958565)) (node (node (lf 954846693886673028) (lf 1144042957541720170) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228309015) (lf 8855473108646722584676) (lf 4228309015) (lf 4228309015)) (node (lf 122610245066955) (lf 8191264187117543702566) (lf 122610245066955) (lf 122610245066955)) (lf 3293453)) (node (node (lf 85232590831888008332066826) (lf 15033171996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 7674593206973476683784) (lf 1613893) (lf 1613893)) (lf 13134604257418382426180) (lf 3162431))) (node (node (node (lf 73735) (lf 3391869) (lf 73735) (lf 73735)) (node (lf 1026913085091496068) (lf 1117024657037197356) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7449731147) (lf 6125057704176870785044) (lf 7449731147) (lf 7449731147)) (lf 132507192090799)) (node (node (lf 1187857) (lf 15704342535) (lf 1187857) (lf 1187857)) (node (lf 59926672416781) (lf 139654083887216) (lf 59926672416781) (lf 59926672416781)) (node (lf 14967054535) (lf 7969849208440028119066) (lf 14967054535) (lf 14967054535)) (lf 16577781943)) (node (node (lf 12282175639) (lf 10200907800) (lf 12282175639) (lf 12282175639)) (node (lf 1107989974220062870) (lf 738671711003901972) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12913288357382577569822) (lf 7969903263730184568880) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3326231)) (node (node (lf 1302559) (lf 116559507521576) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 6272559594774731063308) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040911047) (lf 3162443)))) (node (node (node (node (lf 286727) (lf 3162463) (lf 286727) (lf 286727)) (node (lf 14966841503) (lf 9371927866530652176424) (lf 14966841503) (lf 14966841503)) (node (lf 14564253833) (lf 6272586616372495335436) (lf 14564253833) (lf 14564253833)) (lf 2040049)) (node (node (lf 1138699) (lf 1053925885017407512) (lf 1138699) (lf 1138699)) (node (lf 8486322024707362447494) (lf 16107044922) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12396716465226540220432) (lf 6051225692985136201750) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1657386792662171696)) (node (node (lf 14027202705) (lf 1080963975456096310) (lf 14027202705) (lf 14027202705)) (node (lf 11745452199) (lf 8855392030659290234956) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865689) (lf 8191264183819008819232) (lf 66526426865689) (lf 66526426865689)) (lf 140204310388927)) (node (node (lf 2214797321) (lf 8264961083723387158552) (lf 2214797321) (lf 2214797321)) (node (lf 11732696719070564040734) (lf 5682263782215928414216) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 53332689952801) (lf 3227943))) (node (node (node (lf 1204363) (lf 3359079) (lf 1204363) (lf 1204363)) (node (lf 15100813457) (lf 17046683692) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385788735498) (lf 7969759128750899150860) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 130857655943338)) (node (node (lf 79174300680324) (lf 1008898684836642856) (lf 79174300680324) (lf 79174300680324)) (node (lf 11342766245) (lf 131955623329876) (lf 11342766245) (lf 11342766245)) (node (lf 8855446076609906966672) (lf 7453250300183650320406) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1007699)) (node (node (lf 7748434236364146507923) (lf 1035947770391609434) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686377) (lf 9371981933915436531796) (lf 16174686377) (lf 16174686377)) (node (lf 14564368537) (lf 8191264186018032074788) (lf 14564368537) (lf 14564368537)) (lf 3482023)) (node (node (lf 972865490711134356) (lf 11274616860) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4765294659) (lf 6125039683181291503624) (lf 4765294659) (lf 4765294659)) (lf 7181475939) (lf 3260721))) (node (node (node (lf 4630683653) (lf 3359091) (lf 4630683653) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 1117009263874179116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724033677) (lf 7453160227091591118868) (lf 114912724033677) (lf 114912724033677)) (lf 69826572574823)) (node (node (lf 1433745) (lf 13691314252) (lf 1433745) (lf 1433745)) (node (lf 90068884532267569981440010) (lf 128658162139236) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12544308436063486623812) (lf 7969714100451206758426) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 8121147495)) (node (node (lf 116558434312324) (lf 10200776728) (lf 116558434312324) (lf 116558434312324)) (node (lf 65425170161703) (lf 9150666050922397696102) (lf 65425170161703) (lf 65425170161703)) (node (lf 122060489244826) (lf 7969786166841337839658) (lf 122060489244826) (lf 122060489244826)) (lf 3260687)) (node (node (lf 981871590588432522) (lf 16107044892) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042086981) (lf 7453277314084833198088) (lf 55531042086981) (lf 55531042086981)) (lf 15369543845) (lf 3309887))) (node (node (node (lf 1122439) (lf 3506557) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 116560447045686) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027448523) (lf 7453232284685629177876) (lf 14027448523) (lf 14027448523)) (lf 140203773485287)) (node (node (lf 5435957261) (lf 16107233392) (lf 5435957261) (lf 5435957261)) (node (lf 11068532859376786243596) (lf 8633995060882726027318) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14967005383) (lf 7674755346455666966554) (lf 14967005383) (lf 14967005383)) (lf 1693419988264583256)) (node (node (lf 6715326495144419672198) (lf 1053925882802307096) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8120508441) (lf 909811795379175450) (lf 8120508441) (lf 8120508441)) (node (lf 15101321423) (lf 7453376422963449479230) (lf 15101321423) (lf 15101321423)) (lf 3277083)) (node (node (lf 6375612447) (lf 126455112319016) (lf 6375612447) (lf 6375612447)) (node (lf 12027736546106338197510) (lf 7305577262904345001996) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 131407143526567) (lf 3391821)))) (node (node (node (node (lf 286739) (lf 3375457) (lf 286739) (lf 286739)) (node (lf 53328528777241) (lf 9371972902526925963304) (lf 53328528777241) (lf 53328528777241)) (node (lf 1777861) (lf 7453178237092054122508) (lf 1777861) (lf 1777861)) (lf 1117024664420122792)) (node (node (lf 614411) (lf 1105948) (lf 614411) (lf 614411)) (node (lf 2751782949) (lf 123158993305676) (lf 2751782949) (lf 2751782949)) (node (lf 15101206735) (lf 6125039690877872898070) (lf 15101206735) (lf 15101206735)) (lf 16175194289)) (node (node (lf 1812111379) (lf 981896878281670732) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 8855464088253328293964) (lf 16040452263) (lf 16040452263)) (node (lf 15101272277) (lf 7231871364596804927524) (lf 15101272277) (lf 15101272277)) (lf 140204243140798)) (node (node (lf 88520954929301) (lf 9150503878454858579992) (lf 88520954929301) (lf 88520954929301)) (node (lf 17114325175) (lf 7969660047360073564168) (lf 17114325175) (lf 17114325175)) (lf 1585320401457250336) (lf 3408169))) (node (node (node (lf 1597587) (lf 3359083) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 1026920777309929516) (lf 2885984291) (lf 2885984291)) (node (lf 129207314784459) (lf 7231979437793722482700) (lf 129207314784459) (lf 129207314784459)) (lf 7315742821)) (node (node (lf 139275) (lf 1116985075893731368) (lf 139275) (lf 139275)) (node (lf 97318121808009) (lf 125358956118106) (lf 97318121808009) (lf 97318121808009)) (node (lf 6107586627) (lf 7453340372176197894166) (lf 6107586627) (lf 6107586627)) (lf 2023651)) (node (node (lf 46731190509573) (lf 1117015862219309152) (lf 46731190509573) (lf 46731190509573)) (node (lf 3959873587) (lf 9372026969911710318676) (lf 3959873587) (lf 3959873587)) (node (lf 16711884953) (lf 7453277330577507614758) (lf 16711884953) (lf 16711884953)) (lf 3227913)) (node (node (lf 1269787) (lf 1116985074618007580) (lf 1269787) (lf 1269787)) (node (lf 97322144410151951708749891) (lf 6493992579054663139336) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 15772459235) (lf 3277113))) (node (node (node (lf 11074084997) (lf 3408249) (lf 11074084997) (lf 11074084997)) (node (lf 55528357404677) (lf 1117015860944044076) (lf 55528357404677) (lf 55528357404677)) (node (lf 114362968211596) (lf 7010456383720266088468) (lf 114362968211596) (lf 114362968211596)) (lf 69826572574767)) (node (node (lf 1695883) (lf 14228217940) (lf 1695883) (lf 1695883)) (node (lf 128654538793098) (lf 128658296356966) (lf 128654538793098) (lf 128654538793098)) (node (lf 118761551708356) (lf 6272640667264605274138) (lf 118761551708356) (lf 118761551708356)) (lf 7986798647)) (node (node (lf 10256524826167014998022) (lf 1116976278524887064) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015642742935) (lf 9372063014101892137072) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 7674755355251759988778) (lf 1826911) (lf 1826911)) (lf 3195157)) (node (node (lf 18143888236565) (lf 1144030862041055260) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182403) (lf 7969903241739952013320) (lf 125908377182403) (lf 125908377182403)) (lf 13208400242012121219142) (lf 3178821))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 126456051843126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198023) (lf 7674611227969055965204) (lf 13893198023) (lf 13893198023)) (lf 140203773485231)) (node (node (lf 3288604689) (lf 16643981323) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 8412724203990356328502) (lf 4228259887) (lf 4228259887)) (node (lf 14966907031) (lf 8781623041275036631066) (lf 14966907031) (lf 14966907031)) (lf 1007707)) (node (node (lf 1677910037) (lf 112160387203096) (lf 1677910037) (lf 1677910037)) (node (lf 34638576115739) (lf 909820591069544490) (lf 34638576115739) (lf 34638576115739)) (node (lf 140202833862815) (lf 8781560010671462629438) (lf 140202833862815) (lf 140202833862815)) (lf 3440925)) (node (node (lf 4228112407) (lf 139649252048936) (lf 4228112407) (lf 4228112407)) (node (lf 1630403) (lf 8191020978444014092300) (lf 1630403) (lf 1630403)) (lf 135805189808295) (lf 3211601)))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 10625756950164884652048) (lf 14227767340) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14564335753) (lf 7231844329804901122060) (lf 14564335753) (lf 14564335753)) (lf 109412288176133265261609002)) (node (node (lf 1663115) (lf 128649974218759) (lf 1663115) (lf 1663115)) (node (lf 2751782921) (lf 131955086458956) (lf 2751782921) (lf 2751782921)) (node (lf 14027432081) (lf 6493992586751244533782) (lf 14027432081) (lf 14027432081)) (lf 974965)) (node (node (lf 10403094675) (lf 1144026464867303500) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672361) (lf 9372026965513663807564) (lf 62125695672361) (lf 62125695672361)) (node (lf 1843417) (lf 7453250307880231714852) (lf 1843417) (lf 1843417)) (lf 3195139)) (node (node (lf 119307817394327) (lf 8486484142194890063896) (lf 119307817394327) (lf 119307817394327)) (node (lf 140200551833759) (lf 6493929528659879837704) (lf 140200551833759) (lf 140200551833759)) (lf 123710025113761) (lf 3244331))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 11476967587) (lf 1008918473160097836) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 7674737324360576057356) (lf 1679437) (lf 1679437)) (lf 7584194637)) (node (node (lf 385035) (lf 131950724382764) (lf 385035) (lf 385035)) (node (lf 792726454291169416) (lf 139652607492186) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14295916691) (lf 7453376400973216923670) (lf 14295916691) (lf 14295916691)) (lf 1859763)) (node (node (lf 10182981046450943836164) (lf 1117018061242564708) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499191) (lf 9150621011627589025888) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 7674728331454972461094) (lf 50033349713947) (lf 50033349713947)) (lf 3178765)) (node (node (lf 50031738724379) (lf 12214255644) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 8191093033839028895752) (lf 15235326147) (lf 15235326147)) (lf 15772442787) (lf 3440955))) (node (node (node (lf 11074183301) (lf 3506553) (lf 11074183301) (lf 11074183301)) (node (lf 125905424130181) (lf 1117018059967332396) (lf 125905424130181) (lf 125905424130181)) (node (lf 6376005711) (lf 6051252713483388846100) (lf 6376005711) (lf 6376005711)) (lf 110621361578709332299202606)) (node (node (lf 1433759) (lf 15301927012) (lf 1433759) (lf 1433759)) (node (lf 59926672416811) (lf 131957099724906) (lf 59926672416811) (lf 59926672416811)) (node (lf 118761551593620) (lf 7453250302382673575962) (lf 118761551593620) (lf 118761551593620)) (lf 17114783975)) (node (node (lf 100615582834835) (lf 8486258962213521129496) (lf 100615582834835) (lf 100615582834835)) (node (lf 855784546461073558) (lf 666609718919331852) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 69825364451407) (lf 7453340386469849055280) (lf 69825364451407) (lf 69825364451407)) (lf 3211543)) (node (node (lf 1279039888305635348) (lf 1026913080728453160) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15369674949) (lf 5682263784414951669772) (lf 15369674949) (lf 15369674949)) (lf 16040911075) (lf 3227975))) (node (node (node (lf 9740061023700435124228) (lf 92368036757515) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127004935774371) (lf 139650191573046) (lf 127004935774371) (lf 127004935774371)) (node (lf 16040714439) (lf 7969786154746709934100) (lf 16040714439) (lf 16040714439)) (lf 9372026984762366017710)) (node (node (lf 10805715085) (lf 17046683659) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 1026940568519524410) (lf 7449468971) (lf 7449468971)) (node (lf 999917878626533526) (lf 8781397864592202580000) (lf 999917878626533526) (lf 999917878626533526)) (lf 2089087)) (node (node (lf 1677910025) (lf 125354526933016) (lf 1677910025) (lf 1677910025)) (node (lf 11585104751532957909018) (lf 5460866824533992112136) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699612367) (lf 8781587038866296668234) (lf 140202699612367) (lf 140202699612367)) (lf 3211553)) (node (node (lf 10805829783) (lf 1053934678895444008) (lf 10805829783) (lf 10805829783)) (node (lf 14027382981) (lf 6272568601973985820684) (lf 14027382981) (lf 14027382981)) (lf 15504023721) (lf 3424597))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 155653) (lf 155653)) (node (lf 14966579355) (lf 8412670153098246389800) (lf 14966579355) (lf 14966579355)) (node (lf 1712327) (lf 5903651734897633214476) (lf 1712327) (lf 1712327)) (lf 1974501)) (node (node (lf 10268844169) (lf 819738704125280280) (lf 10268844169) (lf 10268844169)) (node (lf 6715398561535624495238) (lf 15301640250) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62128917192783) (lf 7674755343157132083220) (lf 62128917192783) (lf 62128917192783)) (lf 62129856716849)) (node (node (lf 14026940553) (lf 1008906381418037302) (lf 14026940553) (lf 14026940553)) (node (lf 11879702695) (lf 1144050653250650170) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 7453376406470775062560) (lf 1777753) (lf 1777753)) (lf 14093884496544902398014)) (node (node (lf 1677893641) (lf 139648178307096) (lf 1677893641) (lf 1677893641)) (node (lf 69823216705591) (lf 6493884492663606050824) (lf 69823216705591) (lf 69823216705591)) (lf 1843297) (lf 3227941))) (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (node (lf 10805780625) (lf 15704342572) (lf 10805780625) (lf 10805780625)) (node (lf 50032947060803) (lf 7453232280287582666764) (lf 50032947060803) (lf 50032947060803)) (lf 129207851638955)) (node (node (lf 80999653353768227677749252) (lf 11275427880) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10920688686960707141640) (lf 125358553464916) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 15101206673) (lf 7969741119849947774998) (lf 15101206673) (lf 15101206673)) (lf 974931)) (node (node (lf 14161207443) (lf 1144030862913814612) (lf 14161207443) (lf 14161207443)) (node (lf 11879702697) (lf 8634112170965712289876) (lf 11879702697) (lf 11879702697)) (node (lf 16711884953) (lf 7453367401470543560740) (lf 16711884953) (lf 16711884953)) (lf 3318163)) (node (node (lf 119307817394313) (lf 9371999915328597213208) (lf 119307817394313) (lf 119307817394313)) (node (lf 1450145) (lf 7453178234893030866952) (lf 1450145) (lf 1450145)) (lf 123709555343520) (lf 3178801))) (node (node (node (lf 2483134469) (lf 3441009) (lf 2483134469) (lf 2483134469)) (node (lf 15235080355) (lf 1008922871206674476) (lf 15235080355) (lf 15235080355)) (node (lf 44535388872717) (lf 5903633724897170210836) (lf 44535388872717) (lf 44535388872717)) (lf 1957999)) (node (node (lf 1187979) (lf 12214951990) (lf 1187979) (lf 1187979)) (node (lf 90067113590792198824411146) (lf 136354475212896) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1744981) (lf 7231844337501482516506) (lf 1744981) (lf 1744981)) (lf 958549)) (node (node (lf 116558434312338) (lf 1117024658312331376) (lf 116558434312338) (lf 116558434312338)) (node (lf 3691307031) (lf 9150639028225121796196) (lf 3691307031) (lf 3691307031)) (node (lf 122610245066907) (lf 8781559997477323096102) (lf 122610245066907) (lf 122610245066907)) (lf 3162383)) (node (node (lf 85232590957989897477251082) (lf 15301640220) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 46734412128323) (lf 8191102041038283653128) (lf 46734412128323) (lf 46734412128323)) (lf 13134604257418382426148) (lf 3211583))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 125355399856260) (lf 1144050653250650156) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989319) (lf 6493992585651732906004) (lf 6375989319) (lf 6375989319)) (lf 140203907735783)) (node (node (lf 1140957193) (lf 15704580202) (lf 1140957193) (lf 1140957193)) (node (lf 11068532859376786292772) (lf 139654620758136) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14967054487) (lf 7453367395972985421850) (lf 14967054487) (lf 14967054487)) (lf 2023607)) (node (node (lf 100615985488019) (lf 954846689523761176) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691323417) (lf 765696606900404250) (lf 3691323417) (lf 3691323417)) (node (lf 15101321435) (lf 8191264192615101841456) (lf 15101321435) (lf 15101321435)) (lf 3162395)) (node (node (lf 2214846491) (lf 119858042454056) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 6493920523659648335884) (lf 1630279) (lf 1630279)) (lf 16040911015) (lf 3195211)))) (node (node (node (node (lf 155659) (lf 3277151) (lf 155659) (lf 155659)) (node (lf 8191210140627843104918) (lf 8412724196293774934056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630345) (lf 7010456379322219577356) (lf 1630345) (lf 1630345)) (lf 16712081577)) (node (node (lf 106507) (lf 1143997877564981272) (lf 106507) (lf 106507)) (node (lf 8486322024707295297670) (lf 16643981370) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12396716473473078771728) (lf 6125012669280108625942) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1657386792661942320)) (node (node (lf 7674638256168252833928) (lf 1116992772475125814) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226795) (lf 8634085144969901506636) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769369) (lf 8781559994178788212768) (lf 66526963769369) (lf 66526963769369)) (lf 140203773386943)) (node (node (lf 48930482233353) (lf 918817891968040984) (lf 48930482233353) (lf 48930482233353)) (node (lf 96114251522628260181950494) (lf 5903624711100845686792) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 53332287299617) (lf 3260711))) (node (node (node (lf 1335435) (lf 3408231) (lf 1335435) (lf 1335435)) (node (lf 1008894837821472912) (lf 954863182198259756) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 120410416455883) (lf 7453277316283856453644) (lf 120410416455883) (lf 120410416455883)) (lf 129207784521898)) (node (node (lf 918813498284261508) (lf 1026913083346157608) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318121824393) (lf 136353669906516) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728595) (lf 7674611229068567592982) (lf 1728595) (lf 1728595)) (lf 811091)) (node (node (lf 1220629) (lf 1053962168901124186) (lf 1220629) (lf 1220629)) (node (lf 132503030800529) (lf 8855491114249139077204) (lf 132503030800529) (lf 132503030800529)) (node (lf 136903762026649) (lf 8781559996377811468324) (lf 136903762026649) (lf 136903762026649)) (lf 3514795)) (node (node (lf 972861642219094152) (lf 819747494782369820) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5033730115) (lf 7453205256490795139080) (lf 5033730115) (lf 5033730115)) (lf 7181492323) (lf 3309873))) (node (node (node (lf 4630814725) (lf 3391859) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 1144030862041055276) (lf 1351717) (lf 1351717)) (node (lf 114362968260804) (lf 7969669061156398088212) (lf 114362968260804) (lf 114362968260804)) (lf 62129856897103)) (node (node (lf 1695889) (lf 13691347020) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 131956697071716) (lf 129204361715875) (lf 129204361715875)) (node (lf 12544308436063486623764) (lf 6125057707475405668378) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 8121147447)) (node (node (lf 1237015) (lf 954846689523630104) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 9372063008604333998182) (lf 105015642841255) (lf 105015642841255)) (node (lf 122060489179290) (lf 7453340383171314171946) (lf 122060489179290) (lf 122060489179290)) (lf 3293455)) (node (node (lf 119857371897994) (lf 16643981340) (lf 119857371897994) (lf 119857371897994)) (node (lf 11953868503918561476612) (lf 7453340364479616499720) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 125909249589412) (lf 3350935))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (node (lf 56628540153895) (lf 119858981978166) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027448519) (lf 7969741118750436147220) (lf 14027448519) (lf 14027448519)) (lf 131407411994831)) (node (node (lf 2214731785) (lf 16107266160) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 8265096208204882935862) (lf 1433647) (lf 1433647)) (node (lf 14967005335) (lf 7969903251635556663322) (lf 14967005335) (lf 14967005335)) (lf 16712122584)) (node (node (lf 1253401) (lf 1116976278525018136) (lf 1253401) (lf 1253401)) (node (lf 171527438139416) (lf 909815093511405600) (lf 171527438139416) (lf 171527438139416)) (node (lf 17114603743) (lf 7674755366246876266558) (lf 17114603743) (lf 17114603743)) (lf 3293467)) (node (node (lf 2080595991) (lf 128654135607336) (lf 2080595991) (lf 2080595991)) (node (lf 1468229558381068294) (lf 7453151215494289850380) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 127008828350631) (lf 3457357)))) (node (node (node (node (lf 548883) (lf 3408225) (lf 548883) (lf 548883)) (node (lf 53328528744465) (lf 12214255660) (lf 53328528744465) (lf 53328528744465)) (node (lf 14564237449) (lf 7674539165976971395084) (lf 14564237449) (lf 14564237449)) (lf 1925227)) (node (node (lf 1155211) (lf 229387) (lf 1155211) (lf 1155211)) (node (lf 22542605918217) (lf 125358016593996) (lf 22542605918217) (lf 22542605918217)) (node (lf 16174948559) (lf 6272613643467817746454) (lf 16174948559) (lf 16174948559)) (lf 132507191877809)) (node (node (lf 1812127763) (lf 1026932874555457612) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 9150611993433217990732) (lf 16040583343) (lf 16040583343)) (node (lf 1777877) (lf 7453232293481722200100) (lf 1777877) (lf 1777877)) (lf 140203706269886)) (node (node (lf 84122774184073) (lf 8412670144302153367576) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325167) (lf 8781316786604770230280) (lf 17114325167) (lf 17114325167)) (lf 1585320401054597152) (lf 3424553))) (node (node (node (lf 1597603) (lf 3391851) (lf 1597603) (lf 1597603)) (node (lf 2886000675) (lf 1053942375476805676) (lf 2886000675) (lf 2886000675)) (node (lf 8043708269824413548682) (lf 7453340366678639755276) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7315742797)) (node (node (lf 253969) (lf 1105964) (lf 253969) (lf 253969)) (node (lf 11879653541) (lf 126458467762266) (lf 11879653541) (lf 11879653541)) (node (lf 1745107) (lf 7969849206241004863510) (lf 1745107) (lf 1745107)) (lf 2023635)) (node (node (lf 10182728842672787832836) (lf 1144037459983581280) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12282388643) (lf 9150621008329054142554) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 7453340380972290916390) (lf 1794139) (lf 1794139)) (lf 3260681)) (node (node (lf 17044376608787) (lf 1144006672784883740) (lf 17044376608787) (lf 17044376608787)) (node (lf 13356277955) (lf 7010501413119470108680) (lf 13356277955) (lf 13356277955)) (lf 15772475619) (lf 3309881))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 10773096719422698307588) (lf 1144037459110920236) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1695823) (lf 7305604288900155785236) (lf 1695823) (lf 1695823)) (lf 69826438324327)) (node (node (lf 1302663) (lf 14630871130) (lf 1302663) (lf 1302663)) (node (lf 128654337392778) (lf 131956831289446) (lf 128654337392778) (lf 128654337392778)) (node (lf 118761551708308) (lf 7453232287984164061210) (lf 118761551708308) (lf 118761551708308)) (lf 17114800375)) (node (node (lf 10256632912558071889926) (lf 756688303235072024) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135802505322663) (lf 909801899371872264) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034767) (lf 7969903260431649685546) (lf 53332690034767) (lf 53332690034767)) (lf 3227925)) (node (node (lf 18143888236557) (lf 1144037459110920220) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295867589) (lf 8191264170624869285896) (lf 14295867589) (lf 14295867589)) (lf 13208400242012121219110) (lf 3227973))) (node (node (node (lf 22541666230281) (lf 3441023) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811120685952419553286) (lf 128655075131446) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14966972619) (lf 7969759133148945661972) (lf 14966972619) (lf 14966972619)) (lf 140203773452495)) (node (node (lf 5436088337) (lf 16644137080) (lf 5436088337) (lf 5436088337)) (node (lf 7449485359) (lf 8486529194683838267446) (lf 7449485359) (lf 7449485359)) (node (lf 16577716375) (lf 6125057710773940551712) (lf 16577716375) (lf 16577716375)) (lf 1007675)) (node (node (lf 18143619768329) (lf 116558433779736) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576050203) (lf 909820591472197674) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070927) (lf 8191327255104513048646) (lf 14967070927) (lf 14967070927)) (lf 3490077)) (node (node (lf 6375596055) (lf 819747495050919976) (lf 6375596055) (lf 6375596055)) (node (lf 1695943) (lf 8781316788803793485836) (lf 1695943) (lf 1695943)) (lf 9076870067985174806694) (lf 3244369)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 10625756950164884619280) (lf 14630469676) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1712265) (lf 7305631306099873546252) (lf 1712265) (lf 1712265)) (lf 109412288167125515646877738)) (node (node (lf 1155085) (lf 128652189450268) (lf 1155085) (lf 1155085)) (node (lf 3288670245) (lf 136353133035596) (lf 3288670245) (lf 3288670245)) (node (lf 132506252353741) (lf 7231862349700968775702) (lf 132506252353741) (lf 132506252353741)) (lf 958563)) (node (node (lf 12013707411) (lf 981901276328181844) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672337) (lf 9372062994310682837068) (lf 62125695672337) (lf 62125695672337)) (node (lf 16711950553) (lf 7969759141945038684196) (lf 16711950553) (lf 16711950553)) (lf 3227907)) (node (node (lf 119307280507017) (lf 8412724187497681911832) (lf 119307280507017) (lf 119307280507017)) (node (lf 1144019320927797406) (lf 7453160220494521352200) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 123709958062288) (lf 3260715))) (node (node (node (lf 1409359877) (lf 3309935) (lf 1409359877) (lf 1409359877)) (node (lf 12013838499) (lf 1026932871938015276) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921925) (lf 7674755338759085572108) (lf 44535388921925) (lf 44535388921925)) (lf 7584194605)) (node (node (lf 385055) (lf 136348770959404) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 125359358771296) (lf 1400875) (lf 1400875)) (node (lf 1794259) (lf 7674755344256643710998) (lf 1794259) (lf 1794259)) (lf 1728691)) (node (node (lf 117108257235091) (lf 1117019160754192486) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228309043) (lf 9371981940512506298464) (lf 4228309043) (lf 4228309043)) (node (lf 12765696389844703002698) (lf 7453376409769309945894) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3195149)) (node (node (lf 32437673615379) (lf 475164) (lf 32437673615379) (lf 32437673615379)) (node (lf 13624729795) (lf 6494001586253917896712) (lf 13624729795) (lf 13624729795)) (lf 8634112179769926238370) (lf 3473723))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 92370051022980) (lf 1144040757645852716) (lf 92370051022980) (lf 92370051022980)) (node (lf 7449747535) (lf 6125039689778361270292) (lf 7449747535) (lf 7449747535)) (lf 132507192090855)) (node (node (lf 1695903) (lf 15301640203) (lf 1695903) (lf 1695903)) (node (lf 24741897609229) (lf 136355146301546) (lf 24741897609229) (lf 24741897609229)) (node (lf 14967054547) (lf 7453277323980437848090) (lf 14967054547) (lf 14967054547)) (lf 2089207)) (node (node (lf 10268893331) (lf 8633832914803465977880) (lf 10268893331) (lf 10268893331)) (node (lf 1107989974220161190) (lf 693631316280950796) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12913288357932669026382) (lf 7453367408067613327408) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3227927)) (node (node (lf 1279039888305635340) (lf 100066832859176) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14295801989) (lf 5903624713299868942348) (lf 14295801989) (lf 14295801989)) (lf 15504007367) (lf 3260743))) (node (node (node (lf 9740061028098481635332) (lf 756688309341978648) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 100617059377319) (lf 13690830906) (lf 100617059377319) (lf 100617059377319)) (node (lf 16040845519) (lf 7453340371076686266388) (lf 16040845519) (lf 16040845519)) (lf 8855513644349823500462)) (node (node (lf 11879456909) (lf 17046790270) (lf 11879456909) (lf 11879456909)) (node (lf 4228243495) (lf 1117012562409111610) (lf 4228243495) (lf 4228243495)) (node (lf 1108007568621060246) (lf 7453250305681208459296) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 69826975227999)) (node (node (lf 48929945346057) (lf 126454038577176) (lf 48929945346057) (lf 48929945346057)) (node (lf 11585104749883086422042) (lf 5682227753418909384712) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 140202699612319) (lf 3244321)) (node (node (lf 12819112095) (lf 1144006672785031208) (lf 12819112095) (lf 12819112095)) (node (lf 14564253893) (lf 6493929530858903093260) (lf 14564253893) (lf 14564253893)) (lf 1974503) (lf 3490133))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 286725) (lf 286725)) (node (lf 12819095703) (lf 9371900844932887904296) (lf 12819095703) (lf 12819095703)) (node (lf 14027382921) (lf 6051225687487578062860) (lf 14027382921) (lf 14027382921)) (lf 2040037)) (node (node (lf 11342651529) (lf 819738704393715736) (lf 11342651529) (lf 11342651529)) (node (lf 8486285992611741450374) (lf 15435874362) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192781) (lf 8781623037976501747732) (lf 62128917192781) (lf 62128917192781)) (lf 62129722499121)) (node (node (lf 11879587985) (lf 1026920779927552054) (lf 11879587985) (lf 11879587985)) (node (lf 12819243183) (lf 8265096220299510841420) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769429) (lf 7674755349754201849888) (lf 66526963769429) (lf 66526963769429)) (lf 14093884496544365527102)) (node (node (lf 48929945329673) (lf 7527091320773662916632) (lf 48929945329673) (lf 48929945329673)) (node (lf 11732412989545260630046) (lf 7453115184498247565320) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 53332690018385) (lf 3162407))) (node (node (node (lf 1335431) (lf 3506533) (lf 1335431) (lf 1335431)) (node (lf 123705863905425) (lf 16107044908) (lf 123705863905425) (lf 123705863905425)) (node (lf 58829979623499) (lf 7010528436916257636364) (lf 58829979623499) (lf 58829979623499)) (lf 130857656139978)) (node (node (lf 81000833945388945089052676) (lf 954855489308098600) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318121824421) (lf 126458065109076) (lf 97318121824421) (lf 97318121824421)) (node (lf 16174948497) (lf 8781397859094644441110) (lf 16174948497) (lf 16174948497)) (lf 974899)) (node (node (lf 12013756563) (lf 1008926172627337306) (lf 12013756563) (lf 12013756563)) (node (lf 16174686383) (lf 8855473099850629562452) (lf 16174686383) (lf 16174686383)) (node (lf 15101272277) (lf 7674755351953225105444) (lf 15101272277) (lf 15101272277)) (lf 3326211)) (node (node (lf 720660063086346376) (lf 9150666008041444212760) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12752126112) (lf 7969687068957837836296) (lf 12752126112) (lf 12752126112)) (lf 1859683) (lf 3211569))) (node (node (node (lf 4630618117) (lf 3457393) (lf 4630618117) (lf 4630618117)) (node (lf 12013887651) (lf 1053958868151468076) (lf 12013887651) (lf 12013887651)) (node (lf 12249124497688531337228) (lf 6051207677487115059220) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 62129856929895)) (node (node (lf 1187975) (lf 475147) (lf 1187975) (lf 1187975)) (node (lf 90068884478223274941366282) (lf 139653010145376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972369477) (lf 7305631313796454940698) (lf 48933972369477) (lf 48933972369477)) (lf 2023543)) (node (node (lf 954846693886673028) (lf 1144046256076603504) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307680295) (lf 9150666049822886068324) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610245001371) (lf 8781587019075087368230) (lf 122610245001371) (lf 122610245001371)) (lf 3211535)) (node (node (lf 85232590957989897410068490) (lf 15435874332) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505150531) (lf 6494019600652427411464) (lf 55530505150531) (lf 55530505150531)) (lf 13134604257418382180388) (lf 3244351))) (node (node (node (lf 319495) (lf 3441021) (lf 319495) (lf 319495)) (node (lf 125355601207428) (lf 12214288438) (lf 125355601207428) (lf 125355601207428)) (node (lf 7449731143) (lf 7453223277486374420500) (lf 7449731143) (lf 7449731143)) (lf 140203907735759)) (node (node (lf 2214731789) (lf 15704342539) (lf 2214731789) (lf 2214731789)) (node (lf 11068532859376786292748) (lf 981884780365168694) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16577667271) (lf 7453376403172240179226) (lf 16577667271) (lf 16577667271)) (lf 2039929)) (node (node (lf 12282159251) (lf 1008889885857513496) (lf 12282159251) (lf 12282159251)) (node (lf 8120623145) (lf 792718204664676378) (lf 8120623145) (lf 8120623145)) (node (lf 140202833862875) (lf 8781560002974881234992) (lf 140202833862875) (lf 140202833862875)) (lf 3195163)) (node (node (lf 2214846487) (lf 123156577386536) (lf 2214846487) (lf 2214846487)) (node (lf 56630151012419) (lf 7010429357724455305228) (lf 56630151012419) (lf 56630151012419)) (lf 16577781927) (lf 3244363)))) (node (node (node (node (lf 286731) (lf 3318163) (lf 286731) (lf 286731)) (node (lf 1318945) (lf 9371954888128416448552) (lf 1318945) (lf 1318945)) (node (lf 1712325) (lf 7231817308207136849932) (lf 1712325) (lf 1712325)) (lf 1974441)) (node (node (lf 221195) (lf 92361661317127) (lf 221195) (lf 221195)) (node (lf 1384489) (lf 17046683706) (lf 1384489) (lf 1384489)) (node (lf 14027448525) (lf 6493947550754970746902) (lf 14027448525) (lf 14027448525)) (lf 1657386792527724592)) (node (node (lf 1204243) (lf 128652189450298) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 8486529206778466173004) (lf 16040452267) (lf 16040452267)) (node (lf 1549291054346960920) (lf 6494001601647080685604) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 140204243271902)) (node (node (lf 5972959257) (lf 981868287690752024) (lf 5972959257) (lf 5972959257)) (node (lf 12819292335) (lf 6051198663690790535176) (lf 12819292335) (lf 12819292335)) (lf 1585320401457315920) (lf 3309863))) (node (node (node (lf 1597579) (lf 3424615) (lf 1597579) (lf 1597579)) (node (lf 1335331) (lf 981884780365135916) (lf 1335331) (lf 1335331)) (node (lf 129206509478091) (lf 7674638245168773726220) (lf 129206509478091) (lf 129206509478091)) (lf 1071985919098699946)) (node (node (lf 112159850864778) (lf 1035920282600914984) (lf 112159850864778) (lf 112159850864778)) (node (lf 11879653543) (lf 139652204838996) (lf 11879653543) (lf 11879653543)) (node (lf 6107603027) (lf 7969759134248457289750) (lf 6107603027) (lf 6107603027)) (lf 679987)) (node (node (lf 46731190509587) (lf 1117012563684425818) (lf 46731190509587) (lf 46731190509587)) (node (lf 16174686353) (lf 9371999948313946046548) (lf 16174686353) (lf 16174686353)) (node (lf 16711950553) (lf 7453250308979743342630) (lf 16711950553) (lf 16711950553)) (lf 3178761)) (node (node (lf 972865490711134344) (lf 92362869375004) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 5570601027) (lf 6125057697579801018376) (lf 5570601027) (lf 5570601027)) (lf 6913024067) (lf 3178809))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 55528357404707) (lf 1053965465221333036) (lf 55528357404707) (lf 55528357404707)) (node (lf 114362968260748) (lf 5903651739295679725588) (lf 114362968260748) (lf 114362968260748)) (lf 62129856897071)) (node (node (lf 1302667) (lf 14227767303) (lf 1302667) (lf 1302667)) (node (lf 95668988559498) (lf 136354743648356) (lf 95668988559498) (lf 95668988559498)) (node (lf 12544308434414017740820) (lf 7010501423015074758682) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8523800679)) (node (node (lf 30238650343447) (lf 1008889885857382424) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841239) (lf 9150666053121420951658) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410617757850) (lf 7453367404769078444074) (lf 120410617757850) (lf 120410617757850)) (lf 3326223)) (node (node (lf 119857170497674) (lf 17046683676) (lf 119857170497674) (lf 119857170497674)) (node (lf 14295802051) (lf 7453376393276635529224) (lf 14295802051) (lf 14295802051)) (lf 1892455) (lf 3547567))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 123157516910646) (lf 56628540203047) (lf 56628540203047)) (node (lf 14966989007) (lf 6494019607249497178132) (lf 14966989007) (lf 14966989007)) (lf 131407411994799)) (node (node (lf 3288473609) (lf 16643981319) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 8412670160794827784246) (lf 3288719403) (lf 3288719403)) (node (lf 14161600663) (lf 8191264180520473935898) (lf 14161600663) (lf 14161600663)) (lf 1040507)) (node (node (lf 18143619768341) (lf 100065759117336) (lf 18143619768341) (lf 18143619768341)) (node (lf 171531867439144) (lf 909815093914058784) (lf 171531867439144) (lf 171531867439144)) (node (lf 15101321375) (lf 7969903271426765963326) (lf 15101321375) (lf 15101321375)) (lf 3375389)) (node (node (lf 4228112411) (lf 131952670539816) (lf 4228112411) (lf 4228112411)) (node (lf 1468229558850871302) (lf 7674512144379207122956) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 135805726941351) (lf 3490125)))) (node (node (node (node (lf 548899) (lf 3440993) (lf 548899) (lf 548899)) (node (lf 10625473221738958618640) (lf 475180) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1613961) (lf 7969687071156861091852) (lf 1613961) (lf 1613961)) (lf 61030076604459)) (node (node (lf 1269899) (lf 1138716) (lf 1269899) (lf 1269899)) (node (lf 3288670247) (lf 126457528238156) (lf 3288670247) (lf 3288670247)) (node (lf 15101206733) (lf 7453205264187376533526) (lf 15101206733) (lf 15101206733)) (lf 16174948529)) (node (node (lf 5570256915) (lf 1053954472319729740) (lf 5570256915) (lf 5570256915)) (node (lf 1450033) (lf 8855491109851092566092) (lf 1450033) (lf 1450033)) (node (lf 16711885013) (lf 7674593222366639472676) (lf 16711885013) (lf 16711885013)) (lf 3162371)) (node (node (lf 119307280507029) (lf 8486457120597125791768) (lf 119307280507029) (lf 119307280507029)) (node (lf 17114325151) (lf 5903633718300100444168) (lf 17114325151) (lf 17114325151)) (lf 123710025179345) (lf 3162411))) (node (node (node (lf 7158066364012550996100) (lf 3441003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6644097059) (lf 1080963973643681836) (lf 6644097059) (lf 6644097059)) (node (lf 8634004080183119200394) (lf 7453367388276404027404) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7315742765)) (node (node (lf 385041) (lf 1138732) (lf 385041) (lf 385041)) (node (lf 11342749833) (lf 128657491050586) (lf 11342749833) (lf 11342749833)) (node (lf 14698586323) (lf 7453367393773962166294) (lf 14698586323) (lf 14698586323)) (lf 2023603)) (node (node (lf 83418980732527781374738436) (lf 1053967666459263076) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 9372063002007264231514) (lf 12282388627) (lf 12282388627)) (node (lf 52232909905947) (lf 7969849215037097885734) (lf 52232909905947) (lf 52232909905947)) (lf 3293449)) (node (node (lf 32437673631771) (lf 360476) (lf 32437673631771) (lf 32437673631771)) (node (lf 13624713411) (lf 7453223270889304653832) (lf 13624713411) (lf 13624713411)) (lf 15504007331) (lf 3359035))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 10773348921001831055364) (lf 1053967664244621356) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436465227) (lf 7453178241490100633620) (lf 5436465227) (lf 5436465227)) (lf 69826438291535)) (node (node (lf 1433735) (lf 15033491552) (lf 1433735) (lf 1433735)) (node (lf 26941055131685) (lf 136354877866086) (lf 26941055131685) (lf 26941055131685)) (node (lf 972894631594852500) (lf 7674593216869081333786) (lf 972894631594852500) (lf 972894631594852500)) (lf 2040055)) (node (node (lf 10256632915856673923078) (lf 92369177608216) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 135802505322647) (lf 909801899774525448) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701915) (lf 8191264189316566958122) (lf 69825498701915) (lf 69825498701915)) (lf 3277077)) (node (node (lf 15944730714125) (lf 11274649640) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369609413) (lf 8781559980984648679432) (lf 15369609413) (lf 15369609413)) (lf 13208400238163494748198) (lf 3162439))) (node (node (node (lf 79790579942186610048679940) (lf 3473791) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120685952352403462) (lf 131953610063926) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714443) (lf 8781415872393642328084) (lf 16040714443) (lf 16040714443)) (lf 140203773452463)) (node (node (lf 5436219409) (lf 17046683655) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 8634103147273783115830) (lf 3154468903) (lf 3154468903)) (node (lf 16577519767) (lf 7453223284083444187168) (lf 16577519767) (lf 16577519767)) (lf 1007725)) (node (node (lf 2214797335) (lf 119856968712216) (lf 2214797335) (lf 2214797335)) (node (lf 32439015923739) (lf 1071950177655177258) (lf 32439015923739) (lf 32439015923739)) (node (lf 17114587355) (lf 7969930299621600002122) (lf 17114587355) (lf 17114587355)) (lf 3522845)) (node (node (lf 6375858207) (lf 7822239234749645635624) (lf 6375858207) (lf 6375858207)) (node (lf 15503843527) (lf 5682272791614206427148) (lf 15503843527) (lf 15503843527)) (lf 16175128805) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 1204357) (lf 1204357)) (node (lf 10625756950164750401552) (lf 15033172012) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1777801) (lf 7453205258689818394636) (lf 1777801) (lf 1777801)) (lf 131407411962059)) (node (node (lf 24740957921293) (lf 136348770959388) (lf 24740957921293) (lf 24740957921293)) (node (lf 26940786647049) (lf 139651667968076) (lf 26940786647049) (lf 26940786647049)) (node (lf 123709085556881) (lf 7453223278585886048278) (lf 123709085556881) (lf 123709085556881)) (lf 958547)) (node (node (lf 14161191059) (lf 1026937272601968724) (lf 14161191059) (lf 14161191059)) (node (lf 11215841098488869093392) (lf 8412724220483030745172) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101272217) (lf 7453277329477995986980) (lf 15101272217) (lf 15101272217)) (lf 3252619)) (node (node (lf 88520954912905) (lf 8486511163792654336024) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564849) (lf 7969669054559328321544) (lf 1564849) (lf 1564849)) (lf 123709958062240) (lf 3309867))) (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (node (lf 15235063971) (lf 1053954470104891436) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921869) (lf 7969903243938975268876) (lf 44535388921869) (lf 44535388921869)) (lf 7315693645)) (node (node (lf 647199) (lf 12214255623) (lf 647199) (lf 647199)) (node (lf 32438747504683) (lf 126458870415456) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728707) (lf 8191264178321450680342) (lf 1728707) (lf 1728707)) (lf 135255098540210)) (node (node (lf 117108257235077) (lf 1080992562758418538) (lf 117108257235077) (lf 117108257235077)) (node (lf 3691405351) (lf 9371999954911015813216) (lf 3691405351) (lf 3691405351)) (node (lf 12765696389844703002650) (lf 7674755353052736733222) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3244301)) (node (node (lf 50031738740763) (lf 13690830876) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161633475) (lf 7010510420318724866056) (lf 14161633475) (lf 14161633475)) (lf 1876069) (lf 3506491))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 125355601207458) (lf 1080992560946429996) (lf 125355601207458) (lf 125355601207458)) (node (lf 5302214727) (lf 7305631310497920057364) (lf 5302214727) (lf 5302214727)) (lf 140203907735787)) (node (node (lf 1695919) (lf 15301959780) (lf 1695919) (lf 1695919)) (node (lf 59926403964941) (lf 139653681234026) (lf 59926403964941) (lf 59926403964941)) (node (lf 14564352199) (lf 7969786158045244817434) (lf 14564352199) (lf 14564352199)) (lf 17114783927)) (node (node (lf 100615985504407) (lf 8855193843688383250456) (lf 100615985504407) (lf 100615985504407)) (node (lf 1107989974220161174) (lf 882782501033508876) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12913153249393756454942) (lf 7453376415266868084784) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277079)) (node (node (lf 1279038238836817932) (lf 11274764328) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15369543813) (lf 6051198665889813790732) (lf 15369543813) (lf 15369543813)) (lf 15504007335) (lf 3293511))) (node (node (node (lf 9740061028098951421958) (lf 83572212203544) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 127005875314855) (lf 14227767354) (lf 127005875314855) (lf 127005875314855)) (node (lf 1712209) (lf 7969849205141493235732) (lf 1712209) (lf 1712209)) (lf 9372026984762097385646)) (node (node (lf 14026940557) (lf 918834388870463542) (lf 14026940557) (lf 14026940557)) (node (lf 7449468967) (lf 1144034160575987770) (lf 7449468967) (lf 7449468967)) (node (lf 1108004269683425430) (lf 7453277327278972731424) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 69826438225983)) (node (node (lf 5972893719) (lf 128653061865496) (lf 5972893719) (lf 5972893719)) (node (lf 1564735) (lf 5903588682303826657288) (lf 1564735) (lf 1564735)) (lf 17114587343) (lf 3277089)) (node (node (lf 14966595743) (lf 8412634124301227360296) (lf 14966595743) (lf 14966595743)) (node (lf 1630405) (lf 7231799293808627335180) (lf 1630405) (lf 1630405)) (lf 16175128745) (lf 3342681))))) (node (node (node (node (node (lf 548869) (lf 3539291) (lf 548869) (lf 548869)) (node (lf 14966579351) (lf 8412697174696010661928) (lf 14966579351) (lf 14966579351)) (node (lf 1777863) (lf 6125012663782550487052) (lf 1777863) (lf 1777863)) (lf 1876137)) (node (node (lf 6198790635083801870468) (lf 981868290979348504) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322021408760414342) (lf 15704342586) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12396644407632502292496) (lf 5903651740395191353366) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1657386792662171728)) (node (node (lf 14027071633) (lf 1053942377691824182) (lf 14027071633) (lf 14027071633)) (node (lf 16040468655) (lf 8634031101774372962380) (lf 16040468655) (lf 16040468655)) (node (lf 53332287332377) (lf 7969903254934091546656) (lf 53332287332377) (lf 53332287332377)) (lf 140204310388959)) (node (node (lf 5972893717) (lf 7822239225953552613400) (lf 5972893717) (lf 5972893717)) (node (lf 11732696719070832476190) (lf 5534689829625983565832) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 53332690018337) (lf 3211559))) (node (node (node (lf 1597575) (lf 3539301) (lf 1597575) (lf 1597575)) (node (lf 15100813465) (lf 16643981356) (lf 15100813465) (lf 15100813465)) (node (lf 99740291179273090748661770) (lf 7453250294686092181516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 130857656139946)) (node (node (lf 112709673787525) (lf 981877087072370728) (lf 112709673787525) (lf 112709673787525)) (node (lf 92919941079177) (lf 128657088397396) (lf 92919941079177) (lf 92919941079177)) (node (lf 132506252353681) (lf 6494019608349008805910) (lf 132506252353681) (lf 132506252353681)) (lf 1007715)) (node (node (lf 14161240211) (lf 1026940571136852058) (lf 14161240211) (lf 14161240211)) (node (lf 11879653521) (lf 9150621005030519259220) (lf 11879653521) (lf 11879653521)) (node (lf 123709622493337) (lf 7969903257133114802212) (lf 123709622493337) (lf 123709622493337)) (lf 3350935)) (node (node (lf 7969714099905612644488) (lf 92361929850908) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1597507) (lf 6051252706886319079432) (lf 1597507) (lf 1597507)) (lf 6913040483) (lf 3244337))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 15235113123) (lf 1080980466318344236) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082885) (lf 6272568606372032331796) (lf 114912724082885) (lf 114912724082885)) (lf 69826572574827)) (node (node (lf 1302673) (lf 1138746) (lf 1302673) (lf 1302673)) (node (lf 90068884532267570048622602) (lf 126459138850916) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933972254741) (lf 7453205266386399789082) (lf 48933972254741) (lf 48933972254741)) (lf 8523817079)) (node (node (lf 116558232961156) (lf 1144050654123114616) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638307581975) (lf 9150639029324633423974) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489244874) (lf 7453277332776530870314) (lf 122060489244874) (lf 122060489244874)) (lf 3244303)) (node (node (lf 86871821664394) (lf 15704342556) (lf 86871821664394) (lf 86871821664394)) (node (lf 55531042021443) (lf 7453250292487068925960) (lf 55531042021443) (lf 55531042021443)) (lf 15369789637) (lf 3277119))) (node (node (node (lf 581639) (lf 3473789) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 112162400469046) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 7969732111551181389844) (lf 7449862223) (lf 7449862223)) (lf 140203907735727)) (node (node (lf 3288473613) (lf 15704612970) (lf 3288473613) (lf 3288473613)) (node (lf 11068532857727317475340) (lf 1053942375476838454) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14564253847) (lf 7969885237237047148570) (lf 14564253847) (lf 14564253847)) (lf 8121147481)) (node (node (lf 12282224791) (lf 1035911484024389656) (lf 12282224791) (lf 12282224791)) (node (lf 8120623129) (lf 909811794976522266) (lf 8120623129) (lf 8120623129)) (node (lf 123710025195679) (lf 7453367415764194721854) (lf 123710025195679) (lf 123710025195679)) (lf 3244315)) (node (node (lf 4228128799) (lf 125355600674856) (lf 4228128799) (lf 4228128799)) (node (lf 1468216364241534982) (lf 7231790286609372577804) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 15503777959) (lf 3342667)))) (node (node (node (node (lf 548875) (lf 3342687) (lf 548875) (lf 548875)) (node (lf 53328528793629) (lf 8855464068462118993960) (lf 53328528793629) (lf 53328528793629)) (node (lf 14027366537) (lf 7305604284502109274124) (lf 14027366537) (lf 14027366537)) (lf 2039977)) (node (node (lf 352267) (lf 92368305192988) (lf 352267) (lf 352267)) (node (lf 26940786663461) (lf 116561923440716) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085573325) (lf 7453178242589612261398) (lf 123709085573325) (lf 123709085573325)) (lf 16175194321)) (node (node (lf 1543675923) (lf 954875280517398604) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 8634103159368411021388) (lf 12819226791) (lf 12819226791)) (node (lf 1549304248956297240) (lf 7010510435711887654948) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 140204243271870)) (node (node (lf 5972893705) (lf 8633995044390051610648) (lf 5972893705) (lf 5972893705)) (node (lf 12819292319) (lf 7453151213295266594824) (lf 12819292319) (lf 12819292319)) (lf 1585320401457315872) (lf 3326247))) (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 1008906378532012076) (lf 2617548835) (lf 2617548835)) (node (lf 129206375243971) (lf 7969786150348663422988) (lf 129206375243971) (lf 129206375243971)) (lf 7584194667)) (node (node (lf 112159649513604) (lf 1053934681110429736) (lf 112159649513604) (lf 112159649513604)) (node (lf 11342766217) (lf 123159932829786) (lf 11342766217) (lf 11342766217)) (node (lf 5704933443) (lf 7453277321781414592534) (lf 5704933443) (lf 5704933443)) (lf 111830139851395718072385586)) (node (node (lf 46731190542357) (lf 1144034161448697946) (lf 46731190542357) (lf 46731190542357)) (node (lf 1080961229026295952) (lf 9150666041026793046100) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 15101272217) (lf 7010555472807673069606) (lf 15101272217) (lf 15101272217)) (lf 3211529)) (node (node (lf 972865490711117960) (lf 1053934678895296540) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 5033746499) (lf 6272631650169745866760) (lf 5033746499) (lf 5033746499)) (lf 15504023779) (lf 3211577))) (node (node (node (lf 10000343173) (lf 3375481) (lf 10000343173) (lf 10000343173)) (node (lf 55528357437477) (lf 1080987063388209196) (lf 55528357437477) (lf 55528357437477)) (node (lf 112713499443340) (lf 6125012668180596998164) (lf 112713499443340) (lf 112713499443340)) (lf 69826572574799)) (node (node (lf 1433739) (lf 14228185172) (lf 1433739) (lf 1433739)) (node (lf 1053937981793255562) (lf 139653278580836) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12544308436063486509076) (lf 7453223280784909303834) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 8523800631)) (node (node (lf 84022336846697872777953286) (lf 1035911484024258584) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 100617327796375) (lf 9372063010803357253738) (lf 100617327796375) (lf 100617327796375)) (node (lf 999919527894007962) (lf 7453376411968333201450) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178773)) (node (node (lf 981871590588432522) (lf 1008922871206674460) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15369543875) (lf 7674755336560062316552) (lf 15369543875) (lf 15369543875)) (lf 61029808136231) (lf 3457347))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 125356540198966) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040730831) (lf 7453250299084138692628) (lf 16040730831) (lf 16040730831)) (lf 140203773485263)) (node (node (lf 5435957257) (lf 16644104312) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 8486457137089800208438) (lf 3288719399) (lf 3288719399)) (node (lf 16577716423) (lf 8781559990880253329434) (lf 16577716423) (lf 16577716423)) (lf 1007723)) (node (node (lf 13745439023113) (lf 10201022488) (lf 13745439023113) (lf 13745439023113)) (node (lf 171531867439128) (lf 1071947978631921702) (lf 171531867439128) (lf 171531867439128)) (node (lf 140202833862863) (lf 8191264200311683235902) (lf 140202833862863) (lf 140202833862863)) (lf 3391773)) (node (node (lf 6375596059) (lf 136350717116456) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106338197510) (lf 7969660049559096819724) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 131407143297191) (lf 3178833)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046200935750735069642768) (lf 13690830892) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1777873) (lf 6125039685380314759180) (lf 1777873) (lf 1777873)) (lf 109412288176133265261609034)) (node (node (lf 1400971) (lf 100064886702108) (lf 1400971) (lf 1400971)) (node (lf 26940786663433) (lf 128656551526476) (lf 26940786663433) (lf 26940786663433)) (node (lf 16174948557) (lf 6272631657866327261206) (lf 16174948557) (lf 16174948557)) (lf 132507124760752)) (node (node (lf 10134659219) (lf 1117004867103031372) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688749) (lf 9150666036628746534988) (lf 62125695688749) (lf 62125695688749)) (node (lf 14564368537) (lf 8191102056431446442020) (lf 14564368537) (lf 14564368537)) (lf 3187075)) (node (node (lf 88520954929289) (lf 8855392002071987912728) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200551833775) (lf 6124994647185017716744) (lf 140200551833775) (lf 140200551833775)) (lf 123710025179297) (lf 3195179))) (node (node (node (lf 1089541) (lf 3457387) (lf 1089541) (lf 1089541)) (node (lf 11208532131) (lf 954875276826345516) (lf 11208532131) (lf 11208532131)) (node (lf 8634058124478159274122) (lf 7453376395475658784780) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7584194661)) (node (node (lf 647185) (lf 128652189450284) (lf 647185) (lf 647185)) (node (lf 11879653513) (lf 136354072559706) (lf 11879653513) (lf 11879653513)) (node (lf 14295916739) (lf 7674728322658879438870) (lf 14295916739) (lf 14295916739)) (lf 1859795)) (node (node (lf 10182981044251920580612) (lf 1080989264223535204) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 100067571941522) (lf 8486529217773582450784) (lf 100067571941522) (lf 100067571941522)) (node (lf 52232909840411) (lf 8781505954281794551846) (lf 52232909840411) (lf 52232909840411)) (lf 3326217)) (node (node (lf 32437539397651) (lf 100059182366748) (lf 32437539397651) (lf 32437539397651)) (node (lf 14161584323) (lf 7674584199774221926408) (lf 14161584323) (lf 14161584323)) (lf 15772442819) (lf 3391803))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (node (lf 125905424130211) (lf 1080989262411497516) (lf 125905424130211) (lf 125905424130211)) (node (lf 5436465223) (lf 7969687075554907602964) (lf 5436465223) (lf 5436465223)) (lf 110620845065368920025317422)) (node (node (lf 1695879) (lf 15033524320) (lf 1695879) (lf 1695879)) (node (lf 26941055131661) (lf 139653412798566) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112082825364) (lf 7969741122048971030554) (lf 117112082825364) (lf 117112082825364)) (lf 16712130743)) (node (node (lf 10256632915856606773254) (lf 756688304174596120) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135801968320663) (lf 666609718516678668) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690034719) (lf 8781559999676346351658) (lf 53332690034719) (lf 53332690034719)) (lf 3162391)) (node (node (lf 18143888187405) (lf 918826688060948520) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758931077) (lf 5534689831825006821388) (lf 13758931077) (lf 13758931077)) (lf 13208400242012120989734) (lf 3211591))) (node (node (node (lf 9739988966106397196292) (lf 3506559) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 100616656707747) (lf 136351656640566) (lf 100616656707747) (lf 100616656707747)) (node (lf 14966972615) (lf 7453277320681902964756) (lf 14966972615) (lf 14966972615)) (lf 9372026984762366017742)) (node (node (lf 9731940489) (lf 17046757502) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 9371981917422762115126) (lf 4228243499) (lf 4228243499)) (node (lf 1108007568621060294) (lf 7453232291282698944544) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 208915397509228)) (node (node (lf 48930482233367) (lf 123155503644696) (lf 48930482233367) (lf 48930482233367)) (node (lf 11585104751532957909034) (lf 855780694075883568) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14967070879) (lf 8191291228506517274698) (lf 14967070879) (lf 14967070879)) (lf 3178785)) (node (node (lf 10805829787) (lf 1026913080728567848) (lf 10805829787) (lf 10805829787)) (node (lf 1892551) (lf 6051207673089068548108) (lf 1892551) (lf 1892551)) (lf 1892581) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (node (lf 10805829785) (lf 15301640236) (lf 10805829785) (lf 10805829785)) (node (lf 972891882010476680) (lf 7453223273088327909388) (lf 972891882010476680) (lf 972891882010476680)) (lf 131407411962027)) (node (node (lf 24740957888517) (lf 11275395112) (lf 24740957888517) (lf 24740957888517)) (node (lf 2751766537) (lf 119860995244116) (lf 2751766537) (lf 2751766537)) (node (lf 132505178579089) (lf 6494001593950499291158) (lf 132505178579089) (lf 132505178579089)) (lf 1007735)) (node (node (lf 10403111059) (lf 1053958870366240852) (lf 10403111059) (lf 10403111059)) (node (lf 91882494582086001678942224) (lf 8486511196778003169364) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 2040025) (lf 7969786163542802956324) (lf 2040025) (lf 2040025)) (lf 3260675)) (node (node (lf 119307817394325) (lf 8855446045267516456984) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564833) (lf 8781325793804024987656) (lf 1564833) (lf 1564833)) (lf 123709957996704) (lf 3457325))) (node (node (node (lf 4630585349) (lf 3375473) (lf 4630585349) (lf 4630585349)) (node (lf 11476983971) (lf 1080976068271767596) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 8191264172823892541452) (lf 42336231399437) (lf 42336231399437)) (lf 7315693613)) (node (node (lf 647215) (lf 12214919222) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 128657893703776) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728659) (lf 6125039693076896153626) (lf 1728659) (lf 1728659)) (lf 991349)) (node (node (lf 83572884127876) (lf 1117021359777448042) (lf 83572884127876) (lf 83572884127876)) (node (lf 4228309031) (lf 9150666047623862812768) (lf 4228309031) (lf 4228309031)) (node (lf 12765696388194831515674) (lf 7969903258232626429990) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260685)) (node (node (lf 85231410240267290920763402) (lf 14227767324) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235375299) (lf 7453232278088559411208) (lf 15235375299) (lf 15235375299)) (lf 59930162520133) (lf 3522875))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026913085091496068) (lf 1117021358502264876) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6375989323) (lf 7453205263087864905748) (lf 6375989323) (lf 6375989323)) (lf 132507192090831)) (node (node (lf 7600842271574581133446) (lf 15436144742) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 136355548954736) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564352151) (lf 7453340374375221149722) (lf 14564352151) (lf 14564352151)) (lf 2023655)) (node (node (lf 10671562903) (lf 9371702677753190219800) (lf 10671562903) (lf 10671562903)) (node (lf 1107986125593821334) (lf 936825696562053132) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12913288357932668928030) (lf 7674755358550294872112) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3293463)) (node (node (lf 1279039888305586188) (lf 112161460944936) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125908377247941) (lf 6124985642184786214924) (lf 125908377247941) (lf 125908377247941)) (lf 16577847527) (lf 3342663))) (node (node (node (lf 10268778629) (lf 10201653272) (lf 10268778629) (lf 10268778629)) (node (lf 127005875298467) (lf 14630469690) (lf 127005875298467) (lf 127005875298467)) (node (lf 53331750412365) (lf 7453367392674450538516) (lf 53331750412365) (lf 53331750412365)) (lf 9372022478413690945710)) (node (node (lf 10805715081) (lf 954863185889493046) (lf 10805715081) (lf 10805715081)) (node (lf 7449600047) (lf 1053967664244621370) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568620961942) (lf 7453340377673756033056) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 14093884496544902529118)) (node (node (lf 18143619751945) (lf 131951596797976) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576148527) (lf 6051162634893771505672) (lf 34638576148527) (lf 34638576148527)) (lf 17114587295) (lf 3293473)) (node (node (lf 10671579287) (lf 8633995053186144632872) (lf 10671579287) (lf 10671579287)) (node (lf 13356277897) (lf 7453160222693544607756) (lf 13356277897) (lf 13356277897)) (lf 2040039) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p32430 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c3e1d78ee69c87390c0604f0d85ea3802785c7d70fc721743f14f09812e0c0406f4f07867e09d23ecc29900c203043a1885b0e5a01e40028e028e8f1bf42b0407781821d0c3a3885b109a1cb43ec8077000e0f9a782c35107353c0e07d8f00886f026421b4f0180da0c0c06f4eff80fa39e410d4ef983da023477c4efd867e380277dc3471c213be60898ef7868e391277ac2c9002206fa779c49901bd3bc603c8eef9cee1e62776c45500c239621f4c06107d13b2e3b2885d1d953bae030800700ed1d363a680c09dd301840b981509dcf18542144eb18b123ac2772ce770fe51c76030871c9dc71c9c1f64ee18e86030276fc731109a1e9c1904edd80c201f276dc0c10e86216c39680789c07380c1384ed98f8a3b4a76bc1791c21212e431884b0d5d3b560308293007a01d2769c37307093b4673b87a69d9f05cc075829705de3842766c06100ed3b2e3bc82149d93018401f80769d8f16242454ec583c23b12708c0611ca620343c6826f002200147084e5380c21cd43af8e529c87390c1394ec58dfa0e223e3c8390f8d3b0e34a832e9d83162475fc0c11c3b387410d4ebd822607ac0478373068e06fc7568ebb9c8e1d9a75cc3a908ae38ae00b80c11c561c6275bc80d0f393ad60f6808d1d691f4e42687d28fbf1f2c3ef4eb5870a06fc3e4880d0ed53ace22b8e928e8b1d140604d9d818236742434eb18182122c6cecd9d0e853abe73c82149d5b044c0a742c386e60b0a6fac06d1be93aae04782c29d5321c43dbc8630f6d3a9e723877a9d4b20e43cd4ea3858a3a860518e9f8f3a20343a04e9d812603ec7344e9b86060a0a74cc6f710a2218c430472b8e561fea6fac3031be93a5e438880190c6200274ace470f31214e42a88529d271d2c06047f790c61fda748c20107353a3e198838306f1377e07c8df890db21bc4368dde9d1b12b46c94e8b81fe065c0434e8988de037a743c47b0b013a1607b8e3e9d0701943a4878b0182195413a4e81818238ac3cb4e7f90b61e522cac59509f939f611985cf04e939ee42687889cf31dec73bc84d0e6139d603282971ce9391603180c11c8a055a3dac86f0f691c5e16287950e2e38d273ac03b00e939ce42e873a9b271abc37b8d9310911c0e73787029ce31afc6ef8e6f8dee364c4364e6d9afa2072704c6af1c122072735c0fd1cd301540544e5b811e01941198e5b058a1e1c733c85d0f2d390e72187889ccb019472d4e6383c6074c06080a50e86216c39c4e3f8126013405447278fbe0304393874c8e471e143c687170e461cb43ee8e3e9cc31d1c060471d81821d0c3a387170e3a1cb43ec8e3f9c7e01e272fc84d0fb139763c6880d0fb9396e11982709cb30ebc1f74e5782f238ea72ac06301da0a840bc80c10e861d1c38b871d0e5a1d6c729c0750006053a728c0a3063a1cec727c85d0f49393604c8e4b88d2037a724ce450181390672080c09c8f21343ad4e458eb6390e42687469c831d246d7814e8f571c8c3d54e3f800e0fa26fcc0931bf11d5e42d87569c37018c70d4e3d80c600f407581731c7701d46fdc0c11bf61cb271cc8390ed1383670687849c6f07ac0a74e358f460c72719c85b0f0938c603480869c5f21743b247d590b61f52716c0c10eca38ae42e87449c53023c17680f11c41389e032829504de389610a878510b61dda711c0df08a6388610a8e1f818238766fd8776839702540e54e1b8226386606087470e3a1d6c0a84e17822e05a270ac71d0e6201f2709c75d10721e2a708c14f00ea383e3ab8e0d90b61cb2705c85d0ea13826437884884cb025c1324da581323692703c7230f193816187835e9067218c4194e038f1a0304391874a84cb0c2c168425d84ba007c13241cf812a073a700c23304dd073e08f81ce9bff0c746fec0c10f4637ee42d87429bf3014c0544df780da0c3c6fac2370505211634487298e5221126f9c6c70e0235fe6bf86e89be30084019825a9bdf0a542e94ded812a073a6f5c6e302c20ccc1ae4de987a6134228ac5150dd5379e12082430d791cae3958858810302040d64de58422163a6f1c16106bd37860dc81d89bbf1b1c6ec46d78dae1baa6eecda70069376e36787029bb31bb43814dd78daa147c3754dd5893e1a5a3b8c7710ff321543fc4dd3900a206c3de47ff90de1ffa6e8c32d064a037a2ddc02f006216ea6e7c30b0599373618482ce9b970f7c22547d18796005c3e8885b0e293726218844a9b8f1bb437f868710da21bc41f4dc590a6215440a4dc384720b326e0c4f109d204a26dfc06902020ac40434dbd823604fa27fc3bb09fd36ee04c8471077610da6dcc1911b6f045c09f4db590b61f026d9c0cb01b608aa6d8c7db1b5f20e43ae4dad8c6e36ae36085c51b531bdc410885510c9369e11d823d0d79369623984369b4711ec06f4da18d621adc27d480990b620226cfc6d30dd5367642d87ee9b370c1c33e44ff813211c421944f989fe1acc27c4d9987f213e2223c099076a111a6cbc1fd0b3211b42c04447888e11a421944db89d6136c0d44d958a761bdc3ff8d9390de217a6c8c30d05a1363e11f82cc9b1b214440fc863103d362e37886411b130b8c6c3c6f70f3e211c4334d858de2109429f4d838bde35ea6c0c4910946037a6bfc84f1afb21bc43641c9824e072225cc4b7097200d26bdc23f06120a2a374c6bf0dd1) (ReplayFast.packedGroup 6 0xbc425881851cd6354a258c1d5052e03b403281ed011a00ec08882f11cea1cb4397885b10ba1c543b187850e76005c0df81c1014a028c25883710c823802778ce1705e2023c7ae8c5519a62e8c608803b046603b414b82d71de20b127aec08f1c2e0bc40f683731ece08cc1648799109a3d727b4cb8f03aa2e127b3c08f184631a416b811103aa0b1c3b481be9c2f07e403581911c2d1e263d187891ecb336c69887439a8e02341b982fb04661d0a7b0c08d022207440df47898f46021c3c48bc71ec20e9277fc58b1dfd3d8e2db803482ff03b40bf81d11d5e39d27b0cd2d052e03b403282f1012603e47ab816b032231bc19f8e750e5a216c3c2826f045e39a468c4e6b89ce138c6a78d551c2b118c76d479f908e1e7a700c06516e62dc400b826f04e216b41a48d928f1338041d2474385921e6442687888e63018470a87988183079c14b80ed0466019404782f1012605fc73a872d0e62216c42687430f2a1dec3d380c1058a086c19082d50906333c7358ce89ebf05fc0e88f598eca0852700c08f05e21e8c0438f5904663d5c0b581911eba21343cc82c906e62e8c62a8f5b1c1a38027aec2f10f131e24700c065067e3cfc7004f5b81da39d2778c0651de13d6607c82f10f46021c5df8cd300c203b41b98f5702d6064463482a1007601d4396885b0f2a1d6a7abc1f91c7f01ac0b480f91c7d3ca607c80a89c7f0074054c09301511e8e3d18cdb1c7e34c276cc06b03f2065c0b44e3f9a8e1f1617d8797811a08cc1b982c90f2e21743e181ed1e511e8e0438e3f1db233641d2808d05e201ac0fc819702d2007408b8e8b18de0a343ae8c2701ce01040ea8e5105be1e3615a8d188e97039c0f6808d05e21e343c28789101a216c426874b0e821dac3d187c5018202940e083210712156424085330df235546cb8d509db33b641d24f4b81ce0b5c0e9879c9e83043408b8ea11e4f3c9c0e981d117d53c9e60e81d518bd1e76047837305921e7440687411d42000c0514ef585e23bd277ec799109a1e2403282f11df93bd6078831c9db308cc04782f100d607e40cb8169003a3a2c146875d1db2304407382d70e2d3b661468ead867e3d02750c08f03da0dcc7a581be9c7f0bc46968cd3011e07b41b98e3f19ee03c47428c2305ae074c163879d101a1d043b58f588ecb023c3be8779107221743cd87651de9393e72787969c7f023c03581f9032e05a408b8c690eba308c07382d7008207543b3cea1058d1d7607f8e3e810f1d9c0438d331ab2337c6a58cb105de07ac119875d19fe03c47428c3303a60d0c0ba8e268ebb08cc08981eb011a0bbc032875d18660b5c1628799109a1e241a18eac8ebb0bbc0328343052a38043c588390eba053c0b88ddf18f5021e0438cdb1a62351c657808d03da0dcc17d8233068e3c9a043c2f11d0a3d5c76c8cd91952309c0f68113068e039c7958d19010e33ec0e981751ea307b47298ea70429021e028806901fe3d440b582b5010d3d461a38f509e570194117828f04de1e34406875f02ad3b66178808f04663cac76c8c8e9eb3028c00181be9e5708cc047806505e20d1c7ac83470466023c03282f106e63cac1644f5998220b5c1628f2b9e561e627abc2f100d234b46698ca11846023c0f683730226039c16b82c70f2e1e7442e880d0f4a1dac0df81d303aa33dc63480ff009e0674043828d06393d562318f539a7a101469d4f519ca61d7441c878b00ca0bc414a826f045a08bc68c8f49856a096a795c84d0f123ab276cc37305921e64426878900ca0bc479e8ead852a3802729c1ed00ca0d1c75647678ece3d2466f407d81da01f270ec0330062098c6e581469c233cac2c48e1c8ecf394c7088d311a5a2efc6698ca11e7a05ba3adc08f01260b241188e691a2505be08981ed01da01841b9808f05e205bc0e287671a821d6c0b98cf701f23d423adc1ed00c20bc47568ed90eb53d460b5817b1e9e34fa3b3ce4502ae15643af87c9071505be0308767109a1d6c756817302de33dc7a6cddf18d138467298f3d05f63d345d18cdb191e03b414b81f11d9e3844663816f1bbe31527a6c2fb011a07b47a6837304663c9e164879710ba3c9a7a6cf4d1a8d3d3e0fe859704553d3617d81ed19522f1c76bc2971dad3d2e3b482c89e771604769c4bb0a993a9632e87128ed33a943b44e539e763d240f68f3d1e9634c46968bbf19420bc415080ed02f23b4c72987c9901a1f227a5c1ed05f63cfc7a58bc9195e30ac0bc80e31c213d2e17d81ed1e8232a45e38ed781da3b5a7a0c2fb00ca07b47698f411c013cfe14a8f3e9e9334cc6ac8bcb19620bbc076829702f23d1e0f58f45868638427a1c2fb03da0dcc700838b1e831e2442687c49e7f0a645e44f3d867e0d046504f3b99a6337c5d18cdb191e0bec14b834701da05e40f88e108fcf1f2c3f34dbf80a236fa78dc04f1e353ce642d876282db043c0b6814e9e6f02541018f209e6b07e406f4f3380660f82798c23704bd3cbe1fb84fc9d033a041644d91812e3642796c5391b253c1e0328f069e5703d422c80c08e931d240604f29867e3b4a793c7c31da53af60328ebc9db3213476c4f258a5e168a791c10908d6037a790c1091e3f11b406f4f1d8942168a78dc193010d1d5641c87549e331a0c2444f17811e391278ac7d50e593c4e03080910e4e3bb2788cea70435)) (q (ReplayFast.packedGroup 6 0x36d473987ab03820e2405283210d9a19542ac84811b8d3a3e07f81971c6a3464746c0511d070ad47184e3581ce0bbc11782df04de38cc71a474382de0bbc03e8087067208cc3a18c1105ae3a0c162474384660bbc3a18e838f3239ec14a826e9ab339ec6e1474385920b141b982d7186501f60b78e8500fa35643a18cda8f8705cc6de407d9d0a05bc043833900fa33646a58bc703da0a5c07687c319f621540bf8ca918de014c741816b032a354c72d8d511d1703f40544e8383120ce414b82ef1d1609bc1178e829d1703b470387351daa3a0e3c48d188f870ce43e1822f1a3239d602a8f288f87377c637803b01da0a5c177826f0183381c39a807880fb05bc7428087067239d40608bcb19fe0a5c6e18e070e6a062403e40c184660bbc19c80c1052e2e8c1b98dcd0592399c3e140c184660bbc19c8dc30f0e381c733873505920b141b982d51746331c66780ed018231543c48e7d82d63b723c4c7890dc60d6a73ac3391cfa2f2c14b8dc31c0e1cd46ef8e7518f539f619c8f3f04660bbc6e187871c0e399c39a82c906e62e8c6ef8c551ceb060c7ad4e719ab2336c6a382f706e607b41198e699ce20b221b0c1111be50d661ac86b506c1387672e83ee82df021c19c8cd31a6634b4698837305ee05bc61182d7058e1e6c3e38dcc82df334c69981ed1a5a0bdc1b98d31010e0ce40498e85177e03b40b78ca100d639d467b83851cd21f0c6348e6700a6045c164822d046200d4689875b015e03f470e4e7599a607b41b980f905ee1d6c738c79b0f8e0e12735ce7700f101f6030807c9c2303d47084e6983c63d7a713c0f11c4d398e0f78e1a9cb7018477f471785da1c5a3cec2f70f3938760108e1c9ca3022c7284e0380ca380a721c0651c851c0e37687029cb30bf47414e3d81ca398a71bc45d1e251c8e03387229c03079471e4df385ee3a826edc0651e850b0e04782c29b9f03bc243486f88b23b1a435c0911dcd21a60488f0e8e8f119c3a3486785f63be2432c0671cf9218e22f8e5890bf1bb4738416d83ca05b242ec06f1e45216e0f28ee890ab079476743e988ae0fa2426c2f51cb5211e3798e8e907b1bb46f9483b8dda376a03cc06100f101d6030807480f7018403d461b8dde186a30cc6ef0c31185e37786168a771bc429d41bf811a06fa137c06504dd0b1604782c4838302340e041c5811a07121f5c06707d5028e04580a2884f024421343e780ce0f9a1f7c06707dd0fb603383ec838702340e1427580ca09d2138c06504e109ce032827282af018c0ab415180c605420a9c06302a505560318154829f018c0a740a581160292267c6c3099d133636184cc89971b0c26542c9811e0b22214c09108511bfe37686fe86ef1bcc1bb453f8de214fa29ec6f10a790dee379837a86f31bcc1bc44c98d861322380c6ed0e011c163768704858f023c16345c58d8217122e0c6c10b81170e36085c2907301ac78d482d90aa20b23c9c8550f25208642a88209037218c42f47e990c61fa23b7c8630edd1c6e426871a8f0721343c14753909a1d4a3f0c85b1dc11c5642d87148f9b216c3f047bf8f9a1efa3d0c7cd0f411dd63e687749033206c40c4805903620123fdc81b0ff51fb640d87ec8ee7206c3b943b1908e0ec241bc847106d20be423882e8fd7211c3f54823908e208a357c86f0d5d20c64378830905321bc41447cb8f9620f2407c7cb101d1ff63e587fc8feb1f2c3fa480d901a20ea3d9c80d0f65202e41c880a8f6320e43d8477d90721df238cc85d0e311e0642e87808def21ac37b486190d21bda42fc8610ded212642f86f68f9f219c37b472590ca1bda357c8490d5d0ec63e783b0802f1c9400b47218e42005a38fc71f002d1c6e38d80168e331c6400b47158e2a005a3a5c0eb00c21d2a6e6c37303da0bdc1c24dc380ca3c326dec11300c638da6c7c1e31ec1360e07b804d1c6135ee0368e9a8f8301a474545158daa14523d1c0971b991e5604b8dce8f1301646de4785812e370a219c099086502be04980ae8ecf01b46c1428380da0a0a21ac09908690a2e036828a850f01b4143428580da0a12144c06d05110b3604b82cc859f025c16742d1812e0b423b1c0971b1d0b4e04b82d282d301ac0b440ab812602aa056c0930159072604a81c8838f02540e341cd812a07323a8c06d1af50dc61898e88846b01a422980df0626350c22d84651ea50616176808f0e2d021e0438185046a34ca0bfc1e302fd08d61d28d4b0466337c0468d5905de385c63d82351866039c16b804103aa3a8a11accdf1c2e31ec6a58233011a3564177809301f21d745e580ed1eae05ac73a872d10b61e5416282d51cd234820c2c0870f461e247b282f1030a08d46698ba318223364663829701160b5c11982c51c9e3bd211ac1ed046a01941b88bc7184e33ec07682970072074c0c4874b9d5e01d21b8c08d05e20dcc11982c906e20a5c77e437185e22eac7a58b84846b02341788d2d177e33dc611837301da074c01c82d70ecd06161788e171de231bc66c8b711a5a2f1c5b98c27022200ec04681ed00ca03b414b81d5030a05ac73a872d0e5e0cfc728885b10ba1d2c1398eb505c21d8c3e0875104de0dc40e08389026a08d43668e8c830b34b45e38e1718de07e40358169005e00740c2873b845e3464258c2630c0e096a0c2c29701da01940f6808d0076) (ReplayFast.packedGroup 6 0x45c0b484e30672139c5e98dc316d62f32708c0f1052a1e245da8055011e078c1778065030a2e6c03582051eae07440548b8f019603f45e78e1117a636dc0ca8bd10b16086c3bd8ec71cf61a043418e6517aa17347aa4f5f9de2370a7aec7b10f153d5e14a809301e20bbc0328e29042a114c3bd877f1cf61eac73283210b9a192c3408bd506263bbc06f870b01fa2f4c22c8bce9eab1c2c7774f539c8e3d2e1a18dbc9c7b011422184571c791e9616d87a49e8704440994f23882a102c61a8eb9186d1d5626387548013334c0048d2c9e1b3c3422b806f1ab93bf677e845700de353a78dc7b510913c4e0708edc9e1f1f843a6872d0fbe3c3a07bc0f7198d3c3e03c800707cd3a9e2c382171d4e0542786c4591e1a08246b14f0d88a6116c77fc0df0626359277ec4591dfa08246aa4efd88a6116c06f83131aad3bbe189867c9dcf1ddc10a4ebb8aa6054475d81c09d8f0bb43bf87ab06411d561d481350eaa1c7a691c62b0b6216e413142d980120a5407bc00904660bb403e80f701da0b646918c1d05ae00e416287991cee2db403a4e8f87ca1164693cc3709e230fa691c39f00f90b6607b80ed00120bb403e8d2305b22db6047818318be05ac032818f02f2341c64a8205022e05a4271833909ce34246e18d0303de2dae70383b885b3348c07b80ed001208cc176807d0e8233d402a82d9030a3254102811716da032407e8d0516d6065476e872d0e6a38cc3d5826f06720e6c36d83210d06342c05781470e16112c25983fd09ed2dae08b8b6a96db1d0469e8cf496d705a419c8d271b851da60df876905910b6669180f70e8233d402a8b6d16d603b4004823300ca0bb4047807d18be04447ad803b0e5a1cbc7198e7f0e2a382c1378e65058a0b242d683390da20b641ba8e8f026a12bc6c94e8f836a02a43f080c9018e03f41cd8e8d9a0a38fe22d84591a161c2c6844d2381ee002403e8d231bbe060c71f4e519b4e098a71fc0ed0f1239d46324d279c0e1cd476e4d239c7e39d43a08185193a06640c88d2718ca04447ad803b0e5e382c79480571a46131c09b4e3f9cea1d040fd823305da377c7288c651eb61cb4719826f067238fa3a0c0ed05da0b5474740f7801208cc047874101ee3a3460e82d701ce1c5a746ce8d01ea039c7734e8d8466023c7468ec717093a360b580ff1d1a3bba763c2d70e2d03de07b8ec69b73115c6814d599ab21e6207bc0f71dfa39d407a8ddf1b7103de3a080f71dfb377c5c7816f1cea2ed2767c683064103de0048e75083a03dc16a8ddf18ca061c69347418e8203d40738ecf1dcf30ec20d8b849d9f1d0407a8ecf1756106c6824ecf80123a1473a823305da2ed416a82c50f3239ec13783391dce2e3c70b8ece9dcf05bc5da4ee1830a32ea741c6db0e1939460c28c9d02de31226dcc41b190605bc6924741801208cc176807d1ca236e460e8bab05ae0b143cc8eb71cf61d0413783391d063b840c28c95040a045c0b44e83983a3c9c7738c5e9b7308cc1768db9170a0b5c16287991d6e391c73d874104de0ce47418e17173607ac08981509d072e147b48ee7171d36e6741804f0466023c38b82d71b723be2778c78b0f620daa741ceef1d06065c77c82d71de13be60c28bfe9de308cc17682c51d6e1d040c28c4917fe01040ea80a29d07014407f8e829ddf08cc774c08f0f121c5c16b8c1e9dcf01040514e51801239446ef8bab1dc2360c3c482b519e93b860c98eb49d9f06145cd4e519ca23b1e7428baa9d6b061464a4e5181f23a145c7816f176a34f602a80a88773118c74941858686370c7098dbc81ef08cc0c2400980fa002467b8e510772106c69e80f7031a107469f40f781e2078c176808f01ee308c0e982150ef239cc73382d71d5f028c00282c481ef024c07b8235083a102c69f8d3b0b16019c75f473f8e7e1df410a4e718ffe154c29d4e51801233dc0788e71177e394403080f103c60bb404781890f12344c02a80a901fa34f476e8ea38e5a1ccc39a87e10efa1eac10d848306413a863bd8e771db93a7e0f181d100761d2a74dc44901553a3e118803d058a3bbc03a4e71801233dc0788e851ca3308c0e982d705da023c72880050e2d1e96021823101463a7c1624235846a08246a084591ea91e2604782d51ce10026176807d0f12308c16b80e700120ee414680ff0e8631a40ea81110082028c39e87390ea639fc16282311a260144718816b0265002661180e705ae0bb40048c6903aa01047284009984600245df803901ce0b5c17682c7863a39ac3d340099d1e344c0ce80ff00b2039c16b81fb05da023c18e87170f4a00240028e671ca20b1c0da8dff046a00a409f4e8f81ce0b5c0478e7184621c5a1dcc2a1177d0ede1dc83b70d79371e03a8e0f1b791e267428bbf05421e2473a8d128f1305bc7a642538db615ac386416f85da0b54023808784620b1412987830f3101f6043833902de01f4738474381fe06740278e30896307541b0407d80fa0e92240c86110321632060c2ef051e039c02182df1ca101f60b78295010e05bc3a18cd900fa309c1ac80e706723a3c5e380390182352c6138359178e0bbc19c826f04e608b4008822f1a3215642408c6f00b212c2240c0e703da02341778065030612046fd8f5a8ab3075463781910f11120601c80e705de394417081ed00f21cb439787351e72))) (q (q (ReplayFast.packedGroup 6 0x100c6ae47799a8e0614657877901c203bc0718d5f1856024c2018d5d06e235942e78b7286e30814035837096e70bd47328e0701521cd401b807a8ef30614657820500d608cc04682f500ca3b74396872f1c6639fc7398e0b1b86399416483391c2e31dc088803b0e2a0e9c3bc8c2b03aa1e9409a80a51a3a130c21c83c31ab62dae02e85c907c11de60468065012603e43bc8d5d0e76173c3f08d6503de0b646b1477982220234203840307fa35846af8d5b1e1a131c3f081b5026903de0048d311a8e0bd40328cdb01ee33f420d8d5f01e6078c046840b083a35746b084570b161f843bb821703a63a14615475d81e60cf239dc45308ca3bfa07bc0091a62351c1198cdb011a019407b828d05221d0c68e8c77082a01440888d5b0f820124657840b1e9635743ac872187521c6207bc00901ee1d7438bcc2b01d20cf620d8d5e810f0b6c04340f78012351c6988cdb030a32bc17a875d18560b8407b41b3856a34c4119808d05ea019468e804305b61e942058415058a06cc6ae8d5b1d6e0ea439042e1809e014463b8d1d032307543d240f784660bd43e080f70672370c3c38e6701cf0b1416d80e68267115c22c8d5d09e2358a07bc2f51c2e31dc0ea87a501cf0ad468e40c1808e04ca004c07d0012019417780f719b2023414a80c101ce2f1c0768189031e05e40c18cfb1aa632a46378ddf184e138c01c84e71aaa353c0f78e1481cf0e7c67d818d083a354a060c00901ee0a5466c807d01ce33ec0f180c1178e0644613820f8072074c3a5419180ca0bbc046829501e2078c7a38ca90322354409b8e8a8323396c6a984e31aaa116476040c199f633640f180f105de0df40c88f4b195208140b7820f03a6030468c82e11c4e08b47a442e199b233ec07882ef052a06447a58ca903c6074c10a877b0ea61de4717877f0f560c74170873b06720cf438b473b83a6064c63780411e851c5e66c8cfb03a6078c5b88b7302d204340df84839e360dda0c8c1e301e21d5c3bb821503a605be7428c2681cf03dc0b780e701da309c3ae8bc682df01f40fd800901ee0a5466c82ef02de2f1c7a38ca90906309c01c80750e5e382c38b80bd03de35540c8873a8f1b00541f7478188f63d5239dc295178e00e403a872d1c661f541778f4719521cec00e816909e20ce46a7826f002a0f9a39dc295178e00e403a872d1c660bbc7a38ca90f0209bc116873a8e2f0a545e3803900ea1cbc70582ef1e8e32a43c68191832231bc08887168f1b0194177808d052a2f1c01c80750e5a1f847198f47195207ec3c082730f1a355422c84631aa2100c6a7478d8b9a114c2788d4f08ae11946a88d570d1e3d523c0cbc7007201d43978e0b067205a470b810d18de1c5e0ea8132890703dc0048cd902de0a545e381371e510b661898da284ab16c43154137811a019401b805300aa015c03a8c6f1a3235343978111045e382c3c08719026e05fe1e3825482df002407b829519b21d74613820f02de07ac65487c105b205fa10ece5d07d905fe66c8c27041e05fc3e0420f806e013c0288c6f1a3204440ea82df014604cc3a9873c82df03dc004829519b20bbc1078197033a32a46378113068636f40b78f2b0ebe3464703826f045a096a107c41b01fe38c407b875d184e01f4004829519b23544107821d05b3385c19c8e350f19087604682ef00ca32a41a18dbd1b5e1d2477e8889110a1b8c1af86b90c55083e07f8e3102ff0ad466c8c2718de07540608d1882df044417783431e561e3207bc009046603dc16b80e7011e0a5438b40f7801205fc608829502de087407b8189031a083a10ecddf18aa060c0c3820f97461074675416f801205fc14a8c1100fa05bc0788789199e015416c81e1017a07940f48c8f19da3a145d18483015203f4674821d041e02bc21c8edd0e833b94243421d822e1d040ca8ceb0b163a8410e474182d2138c19c8ceb1b86162c3c5877d0439120e16c81e919da078414a80f10f12333c1778c551eb61cb439a8e330f56370c19083391a7a032407e839b19d21c2c3418cee85b303c414a8789199e01540478e8517460b6462a8df901fa35dc67442d981e20bbc0328f5b0e5a1ccc39a87e10efa1eac054821b064203f42418ce882df05fc6088cc70012377c14a8c5502de39d4667417f811e0024177806500fa0b6407881e30e820a540bf816b031a05d40c08c3d17fe2fac102811702d2138c19c84e7187e370c5b58c3682ff0a5411980f1011e3ba40f182ef00ca3be46918b8502fe2fac02c8db7032a30f476e872d0e661cd471987e10efa1eac732845304360c842e685870d02192c61f8f551881348e14a8ef9046603c477481e3041a01446918f271aeb064c6db4d23852a08cc0788ee905de0194714821508a61dec3bf8e7b0f56399419085cd0d02192c62083131a4619ea3a0c2d9001201f47428e1103120a5c0f180f10e82014c7638df90192031c07e8d751aef3a8c76e4d75997635dc6ba81951b6d35de14b80f11dba03c404782ef00ca1cb439987351c661f843be87ab1b86399410d83210672161c325839b1aee1c2c6bc4e798b163b7473c82169d8f0a5c0c24ea381e2023c17780651d451d0614b874103c603c404782ef00ca05fc6328055015203f46418ea31e2538460f180f1011e0bbc03282951c2205ac0c6817503022f445cd8b8f040a) (ReplayFast.packedGroup 6 0x5b40df823d042e3a7419e4217895e024c034830505ea023c1d882090b5a398c0898ebb042e1c7e7a9877a8b5b0a4474e8d28895f3a7423fc29119e90ec617a808f00ca037c2298f531cc10cf61488c9c837f024c0b68069060a0bd40478065047a061464a81c31c4208240df41c385ea023c0328e22837f32f4231845919721014770416d83c607ac64a407d80860bd4119808f00ca002403e810101f604140848ba317962eac5c282bd179e0dcc0e987650ed20b240df82170006399c39c874508fe029203ec04305ea08cc0478065001201f466f8ba30386331c0f38e85182205b4647833d067e08543bd877f0eee1df473d87c90fc209d41c484530b9a1be472c8cef0d22366a19ec1d718aa06860278d7482db3a1460881c3198e079c5b48b6705ea08cc0478065068e068462a804103ae05b408787590ebe36bc38f8e731c16399c70387491d5e029409a827505ba0f0c25785ad07ca0ec43e741a1868e3a1460881c3198e079c17a808f00ca0cf46678dbf034233ac20d840b19d233942c584571d7d1c5e6e1878b1b5e055219ec2f504660b6c16287991c8e05520e1c2f504663a14608833d191e065c6df8ccf05b6070a19ec2f504660d1c0f8833d18aa1d0c14682b11b86333c3c382db1cce0b1219ec2f50466023c0328041021e053c3ac875f1b5e1c64703874904ea0f942058ce483870a44162833f1ab101f602182f50466023c032800900fa1d7415e89a7067a2d4c5aa8bcb17560dcc6f9879d0eca0b2408a82dd042e1e6c7338e390e8a212473881c2867b0bd43d282bd067a33fc69082b11b7e1c5c41c8c7b00821cfc05284150836359c2218d6a8e2f33fc15e8caf034235b438b87570eee085c20d858b1ad50cf617a87a5046612c475e8c2b18ee064c6df833d19e9269e04d82f50466074c7938bab19fe013c1b982c90f32391c7298c951e82064c09f475d85ea08cc3e2875d17960dcc25889ad05911d7617a87a519b6348415880510e861f0463d8cb10eba269c6b88cfd860e1a441974cdb85ea08cc1b98df309623af4164810d0f3239ec66d81971db236fc19c8c651b860a343a147c581360bd411981d50f8a2f2c7b4813386e60b24099879a8f8b1f1463d804f0e86067414681851b6e32c266dcc490e860a3479e8dc2995f10740d44c77867a317a615c33d192926b63cd8b8f02671f1c09949a785ea023c03281eb1cc2116c44cc41b1ad51d7608887531c8e030438b8d2105621f023adc33f1b851d2e0358f348e2f3d2c658407d80fa010a15ec1ed03c633fa11ece8501522eac02981d1171d01f600482f5046601f4619823586e607b419f8e6880fb3a747428bb517960a4475640438012334c0218bbf00fa308c11a82bd19ee078c11e80e3007208543bd8e771d990af600483a1046908f60e983a119ed08d60218bbf00fa308c07180391a5a334c6998235037e1cb4766423599a634b40218bbf00fa308c07180391d9a074c67b81d518d234cc3968db50267373419c8e171e7901f60218bbf00fa002474e829f1a2501f60048043177e334c0998cf7046a08f401e807c847b078c3a541bf86e60bdc79c8e7f037e0044164423581f607446fc8c68837f0dcc0f681be826700240218d2d19a622345df8e9d1a2600f407d82f706e61d6c3cc8e7700f5010e6968cd3001201a40808133051a3a14611871719ee078c0e980e5067a34cc0218d1300a236fc11e81930342328469f81131d4e3504104823505f2350c15e82d8846b039408081e303a60cf469980431a2636fc0c98ca100a20a343ae8235057b00ac12d423d801234b40998e851846334c38b8cf703c6074c14680e5067a34cc0218d13011a31a4020823d0e7e028c15e8ecb1b1d08f602880e5020208543be825b005608f411a862b11321d22021c0e500850cf617b837306791c5e611828d1a5a1d0c6348717111b0e846994717896208b41188d1300a2096a099c0091a5a334c0998cf71d0a308c0e98c2b1a261c5c15889a7057a26b238bccd31a5a04cc67b8e85184600246158d1305621c5c6998cf71846039466981d303c60404046888f111a08d47104c2b81ca074c0f1804380860b6c39f80a297930c141048f2093e7082416c47798a2612cc6f4475d83c602340318e208e77162c243471785ee0dcc7428c2303a6039419e43b99e7a373219ec1e31eb10b861d483e6826700241d08132810f010404341b38cbe037a099cd2d19a6002469983731d0a308c07b8d13056201443e083591e7a27ca07bc231096231a4073c2b70e8501f674e8d12801300246988cdb1a8e019417a808d00fa039c5e48f3f0312063c0bc818319fa35846578c771bbe385c615833909c6038c6e18d6309ce381c0f783b91ab9039e0b58d3101ce0a341488d1d00a210747188d6101fe063467e40e781ce03dc3ae8cfc81ef1cec38b40e79a8e1de461580f71a620bd4170816b01fe38c46918caf026634c404681b304660bd40328e931d6e039a099c1330679348e04682f500ca07ac0be83431ac2370c20c84091c0e357c7598d5c8ef31cec07bccfd031a03da39dcddf18ee061c07bc41d1ac101f60048cdb1a8e34c403e80f717923cfc0c28caf0ef233f40f1873b041e30aa5b9c72d1db91cee04980eb03c60814035808d05ea019476e872d0fc21cec07e81331abd1cee786873b1abe)) (q (ReplayFast.packedGroup 6 0x33646a581c3032a34646df80510562309c19f8101037e33ec0e98f51195216b40ae89aa838701146138043001233641838d571a960cfc0f682fb011a019419181951a3201440df8cfb03a608543bd877f0eee39ec3e487e104e619541c441bf8f821d0c1ac8c6f03aa26aa0cac33f05f608bc778826e82db3a145e340499d3a3462022c04300120114024816d032a304414c803916d22d9c1be82f5046601d43968e331cfe370c16482c506620de416e8f1a832b0a640b68195038603ec049830505ea38cc6e18e6507420d0c6638c8f03d20af4676847b08ee33bc2e78ce4832b03ec049830516e60bd404780651c661f846e1845306860af4647416d853206540f781e303c20c1417a81bf074205b460e8d09007201d43968e331b86399419c839b0e16342c2e784f11a0506fe0ca83a101f6024c0f781e3017a078418282f502da342403582bd05b211dc6858d030b9e1c8c7324195853206fc18282f5011e01941d08195018e04241d383c30072307461d8e5b187a138c76e8c3f0e5a11643f043c384660bd439882c9011e019403a872d0e6638cc3f0877d1b86399419c839b1d1a083c10a8c3b036e3a3c38a419585ea0c1404780651dba1cb43998e330fc21df46e1845306720e9c10282bd073600a40b483c3007e00e401d8c35183a2fac10d8195187a396c2c38c3b187e0fe43858c3708ca31021e1c30504660bd439882c51dba1cb47198dc306720b241d382050736019404787e108a60af401481690e661df41e1820f05b638fc68283cb065e22bc349862887970acc67a43c385ea38cc7328065011e1f841198c1d1d3e085410d8beb036e065438a8c3d07ca161c69343a785ea3be410783a6837f0e8414c8305012603ec17a8065011e06ec39687e108a60af43ab83a707863a7c0df43c381f637e21d3cf4719290af6035820501bd06ee14c8edc809301140248009008606ec66f8299182200e403a872d1c661d6a0e1c72d1daa3a7466741bb99be0a6407d833f1b86381c39a8075006e02a20c2c6db0ad61c42024c04500860bd404780650012012407d810502120af40dd8c3319fe35ac01c81d30532061473c8075196235b439684e30fc211646b741bb85ea08cc1b982c905321cc2024c04500860a6402441a18e6e1fd42454193983e12c4632413597fe12c4624407d840e05a2024c04500860bd4119808f00ca0024024807d03da0af40c98c33007201d4396872f1c6639fc7398e0b1b860b241628339036a06ec16d8e17014a1c546908c7b08720e9c09a84c307862dac6b3419383da0af417a82331bbe31ec088803b00ea1cb43978e7f1c160b240da80c11d3a348203ec009008601141d1807d1d5a30cc1078cfe80fb01f467f8e9f1bf231ea03ec2f504660dcc39882c880930bd4119807d19620dcc16487991cee3b5403a8c9d0072012203ec2f51e8d012674e8bfe808b010c004807d00922e8c08081a1191e064c14682911072333c62a84150836014474e8ce319d2107420587c1182201142218ceb19ca331c0eb80a5098e0ea439e87d30795064e0d08c8f0386064a19ec66f0e19070e05e8205020201a418282f50742331c0f48ced056e20e419e80df05b211dc6778ce50b9e39943c784af065d064e102810100d20c141d08cc7032620e462a833d0386075c38bce8518210cf662a8cc7012630440eb888e832704041028069060a0bd4119808f00ca0ac4667819301be114c3a28e851cce304416d82c48327024c60882db010e21f40c98c5483430cf40d082f5011e01941d08cc70522333c20a841b1d3a338c674840b083a30442218ce519d6115c2c58d9c8343068419ec1e5047b0e8466341a186861c5a024c049020203ec0828b851756074c0f1810102122f3c0828bab01960bd40478065065a08543bb87e108b6115c22c8bd5179a2f4c2f0870b1b35012618282f500ca01241d08bab03c608f41468291176a3a745c281d3042a023c3bb81a10fc108f602483a11756078c17a833d173608140358305047a2e140e987a503862ed4159888e847b078c049823d038512be3e586810cad0cf618282f5011e01940f58f4b030a36bc146874903430cbc348869517aa116c5e74049860a0bd4119808f00ca01241d084af040a06843d2833d051a20e438f81e318be33d408880411b7e066c20a840b1a0e34043aa8d028e3f0a3417a87a500d2019438f80510e423b9c04787e108a6037c015889b04aa097a390c2f50466023c0328c5f0222010420a841b081634046828eb91a051c7e14682f5011e019467a832f0d221a546958d25042a116c70f433d840a0c142d68cf503c60cf22d6c0690562223c06f89af065e197c314433d840a01a4182833d19e9068604d81a0895f0e8403282f502da12bc04785ad192a105420d840b196a32ec71e8cb88b5b16b438f82148b5b0bd404780651e9636bc3a4841b081636e468244af85ea08cc047806503a632540898f4b0eb2399c16284150816027c68087211a0506fe7a58c4880930bd4119808f00ca0e840df8e85183a078c257828d10722fac0888415083630d461d80491e4512be1d08e85183a078c1028069060a068419ec1c3067a0ec6042888e867b00a41028169067238946e142178cba18a20d0c1a11e4d06fe17a808f00ca05b40df8bff1e9636bc3a4841b081630ec22b8c36837f) (q (ReplayFast.packedGroup 6 0x5ac00480430266038405b804d00e603ac07780e30746331c6828c1d012606440bc80a3192a33fc08b830506e20af41028d0b08d605a468183390b9e08746e1404d826600e4043804d1746331c079821519d101360438133016e02cc070804305ea08cc01c816b0012030407b813716a62d545d5804d01ca084c182818d02ea2e140558bd11736024c0358117040a0dc45e4816910ba2f545e98339069a0d5426f8bcd1b861af42e787870f161e3c2d2884d1cce202c3e582c90aba157c32b83750a6a1bec31d8d92826f04cc070803902d6064c00440f7883608d2060c087026603045d580f3179d030674280c0810f04cc04380f71746377c0e040f7837e021e02182f5007205ac00480f7174631546df808681ef010c01c800901ee0e8410c82f502d601346df8e85026e05bc107816c84330e8420c804c81ef00241d08133001200e402180f701d20bd40b5804d1b7e086460f8291026d08660218e85009906fe02180090742039c0264133807204cc0df82190312331a10cc1bf0266010c01c82190072010c09981bf0312028c67f42b18b723d8a10cc2f5053206245b641918306062462f40a38532028a099c04305ea0194047803902d60024099819117462eac0f1823504320424026818d02ea0c145e88b9b022e0814271816917a60ce42738bcd08c63a4c7038dc310ca0a345ea8693065d08660f182f5046601940478bcf031a05d45e88b9b09c62f4c22c85890e8a1f843a48e670eee202c164855d0372086211ec3471b9908d65d58181171d085620c818d19d506460048101008600e40b581910327013c15b8e3081470bd405141918322331c0c08c54832305ac6df82f51d0a3c9c0c887a518ca060467a419197d6060460e413380860bd411980390012064c0c8841b026506460c88ba3074201320c8c19118aa10640c38cea841f061c6b641938012010c17a82330326083c099c1331745013617a8233009904ce1d081331795083e073800883270024021823300ca00e40b580f703262e8c5c7818717a204147a78bd3074207bc22c80b11795064e004803900860bd40b58dbf03263154043cccf0522021c38b4193801200e4021819182d636fc74283a105ea04dc0b6816f18660644690416f84660a440c940f785ea05ac5e78c831b7e349414880871d0a30ea021c03900862efc07b818919ed03de0218bbf007203dc0718c2303063d3207bc03900862efc0c78d3f02f2328400484e31a82139c69d846319a607bc030888d011e0bdc058874d002a01263ef83e6808700e40b58043009e012467b818d02ea34fc65081170a260512058c08f05ee0dcc7404049801200e40b580431b7e344c6698ddf184603dc4464043807231a4021818119ed010e004803902d636fc6898c6919a608c40218c2309622232021c16b00770adc6c14039801200e401d8043178e03ac1d18cfa808700ec01c81bf19f603940b7403b8072002402480eb00760e8c663403b8072012407180eb016a010c004803b016230720e1c2991b8502c605883a1186502c614c80a2807700e40708df900720124021800903860a64182809301de03ac11980b1016a038403283a118be3414088803b1d6a08141b8885d1a16340c2e78e650f0e1c641d48d0100ae3a6a0e1c039009203ac0218233016a00240df8cff18be0dcc01d82c90f3239dc74e8cf5052601ea0dfc3a30011012601c8043001201245d181bf19be3a1460880e5047906fe0df81c1982203a420d8ce8837f3a74667833f05223d7a024c009073a0122060c0c101ca03cc61d40c1983a03a468240ab851a3b0a024c0ab0092010c1198039016a01340608cff01e6226209ac2b71071030611980b501c20dcc16487990f3639ec3e3875b051a20e41dc40ab809200240218233007202d4073804d846a2f2a024c043046600e405880b501c2002402481bf026a07043cb8c7b19fe04440798d6b1d3a3484026823300ca011c060874f01561c542248d67080a0ea46b441c1838204446f98c3301ca33fa0e0cc5f01ca2faa09ac0430466002401c80b5009206fc7428135032e36fc09b816d022237cc1488d20826f028c63d8c33010e3482051c233014504d609b813501d222620dfcbcb06c22e3a09ac2331d7a04d209bcc331d7a2ffa024c049026e3c9c74e816d03a211fa0b6c29118c904de024828d04661f1409b816d170a30cc3e0829100a2064a0b6c28d1d3a05b41488bb482db01343e04137846605b47428c33026e2ffa0b6c23317962e6c09bc3731ca63a541644049826e08cc0518048826f04dc3e28e851d5a30ca09bc2331796028e1b9833f1ab20b22024cc7b03a233fa022c6650e1900e60228009008605b401c8cd90532012461383a119f6078c10740498532336407d8137015100e60b6804519b22dc40218009062a352c17d81ed05320cfc7a381951952346401c82fb05320cfc0ca8d1903da2dc418a8111007601d4396872f1e7239cc74e8c2703aa028a01ccc6f0092309c01c80750e5a1cbc79c8e331ce609bc00881bf0147028c0e08d8b014906fe0e98cfb0ab2385a024c2fb05320cfc0248195845e3b54706826e82db00241ce8009008a2f1c0808cd9011a010c0328d4b05f607b40b6828d082a106c6a68d510816353c1d484571cc2397c1f785cf19fa355a0b6c045178e05b400480450086) (ReplayFast.packedGroup 6 0x74c0ea8c93188e067c11543b18132025c12a83b098a302140d64c49892a1132620c6df1e5d30ce2888534927b30cc16d893d199930ce5fa8c07068e302a615c8a3049e2372609c0990126304624d844c9137026404a85650a951ece3d9889a8f73026404b86350c7e1ee25d2c4ad0995251604c8095096a153249ecccb068e3222495c4b30a2e134a020c041019a00a40b48c1d11e517662ec86bc9233154441d49138f9e1ca434348eb928624c406880c30126025448b84a911d524263798097012a0dec5b18f1a920f20dc3dd4845908a1f3a475c4850142304a45cc7cf1046170245bc8370c3122a648383831281201e4978383120105be22e816e85b30b6430c47f99cde1c023dcc91504aa244a3d9c1b91255120e04c8095097615d42a743b1916a18d447343818132025c10b437f86fe24f431d88b686ff18bc31a88b883831bcc2414041805203340b48521186a010446940e3844e30aa020c0cd005223ac29a88c702d2033c02082270b46167461585510736038c0e083b1035d07060498095037207044918383182233020e0c1b90d7e1bcc256853d100e20143df88471e3a12544a289190c722182071c6bf0de6225c47f81b9095a14f440288611e3a1254484863911f90106066802911d614d4463816902d6024c04a87f91db222540dc804111fe30cc62b8c15174a04c407181c106d601d43d987348383033c0158095051a0a641418cd68083225446b86cb066206e429a804106f21ee442988d10a0a1ba2020c0291db2033429a816902d60dfc1c08041011314144684041819e026404980890056025462b8ceb182a2e941b2833f00820184071807519ae1cb414581c10fc233c422e85ef19cd1fe64758535118e1fe444b8c33037222a23fcc0cd005214d43fc81689153024c04a8c4118ad1fe60d787f906fa0e9446b83b1012a06e41b2833f11a2228c28282ab19ad1fe60d787f906ca021445447f9835e1fe41d8c36507611fe619881b906f21ee43fc88d10126025425685050996310666481d7182923ae61a88c711d60df44698c410966134446186bf0de60cc444a81b906f21efc1e983d90dee232c31e88dc988300a400d8146987f1efc1bc4c3d83723c6c1bc48eb986a234c47588c2920b026404b86350c7e241448348eb918e22540dc80291c2e231c095801b028e23ac25986bf0de622d4430877303ba02846f488ca91d70e941b288b5114618ec19488ea987715441c1885e986f155429e4c3581320254769490584aa2412619c8ff0a0a240a395c72b099530b639487ce889311242644c2b8ad61672613c65d0d2d308e35f86e910a2307e40f881b0d4e170a60ec6d50a461baa608cc5103ae302a5ffc309047e0a125eace0f029d2f4e1818237054a0a125e8c161096613441fe84fc890718d415f8482848b091412386bc979f08dc1548284979b11741d783ef1e1610a25e5c461178f0ebc2e783ee977f173c1f64bb58eba10da5d5c09108be1f825d1c2fb03ea39820bdc17b02a92e6e2c2855e971f1b343804b85820a2dce0fd80de96db04145b5c1fd01bd2da6180878496cf03fc0288e3090db18dc3b4484f90da213a4d5c06b13552d5636586e896a710f421d8be6935f1ca442b40f781ee0f9a4d6cbef02f62f5a4d5c06f09f1269e23c870c9133041c07c8bec8273115c09c83ec911f17bc145488d9032218243ec0970616037a426c6271b75043e087811317b120e60318e188fa7017401a47cb85da0c747278eaa858b0bb411882d505891f160f28e4902a91e9618182ab065d1e76297859c8f3711ec6cd47979afa1bfa3c1c34119451da62d385c28ecb174c414881c8ebb12ec2a441498232071a0a1c149003a050a3aac6470e011d4e1e984d88e9f12d46f4473f896a134239ec7cf0e521a3239cc6d50dd51cc62aa858e8e5f12d426947218d8e1ba238fc4950e37089c2d140478862011a38bc7f7103e170435584c88e2b12d426b46fb896a195e1ef84d68cab1b8c28045ad8dc60d722b9c4b309a9156604281ae8a871f3c41b861a8a6b12cc26944b18a4a1342257c3df0b95129e371816106b911fe26584498ff6218220cc4310a8d10163b9886087f31b8c0b0852109f50f9637181610a2e13ea1e5c6350c350f0e6e88696877308040e343a7894e167a1c5c66701bd0dd61cf859e86e30c4c33d4361840200e216ec3d909a10b6641b87ce846b14942cd421d824a071a10cc3f909a1085674c86e8842712b429f420f86163a420e4c0650fba397c7038e61001a09c20e0c09108c21f820dfc09301f2037a0c9c01d04b506461b9838a82ff03bc07180ed185905be1d7816d87de04e678a8078826f07f40838f1e826b018c4318db102ad04ce2d98624822300fc1f780f79e2a3b32074c3070d2611bc33d40e7823e3b62072c5730976151a060c1ff023e071a055c5430391029636d870e810f0acc76140738682053a026c1f1068e053a023c4bb0ac6151a021c16909c606ba01dc1f7038d00e60e381cb024e151a004c0090072010c696803b178e0e8c0c48cfa8077040401d8cfb02ea0604654813518dd00ee0b5841b1aa2011c074803b184d011e0b58dbf1a3208bc0328cd91aa20a4402380e718dd011e0b58dbf1a3202340888187008e354c2098d4d0076309c0ea8443014a1cf43a987830e3605fc09c40438072))))) (q (q (q (ReplayFast.packedGroup 6 0x24ce036893305420a7c686493380da01a45dd829b175924c6036806b07220d62497c2ab1c62007c141492d8e661f6c77583e6925305e47a249278e4609c2492c22f12470bf413849219cd61fca48fc5b30c5924762f38bce92370c3c782491781960324385867e922b0ed421949118dba1c3a487cde70505242e29b81c4822707ac089815692130efc35e49038a8a13fa480c2f504e9039621580e491ff14642cd89ab1b0123ae114849d0b3d230e1c88184917711d430e83bf086922c606084fa843315ac288859b0966086427b4803906e200a448c891025e233a454c8d9049e227a452c06d050a00ac06f489d90a2207c2e048978db21c32445c6c90dd1221e25988078dc61af23f6c5a90b811fae36e83910e211ee6218844e8f671fb4412471f8c82028429dc7cf0fd61112254c6e309ed120e2aa853a833f0f3c1ee80348083015c057402d9042210a004c8c700120dfc0048483033e22ec44e88fd0082033c06680990126025c0158095122e028425482bf127e0954016892d037222945fa828b068216cc605862d0cd20e6a016c939122e033c0668093005a006c4a2889b12420f841cd894707920e0c61844a98082033c0668093012e02546048bf903720d044968c2511360e6a004c4830662067c0208099012e375c45d8009128a24b425489170e3e24fc15f842519522dc4445471f833e375c24180090952251449688bb113a245c02080cf019a024c04a80a103722fd4475834107020e6c60544a98132024c1e9844e8013067c6eb88bb09060cc437989210d861c7c00489430c761f3c41b87b3127e0afc25481c1128e0df43dc893b0db21c3c32186190b5217dc49c47b98da216ac6c947b38132025c31585a50b66364c368893a8013002404c8093092e113238fc099012a12ac256854d125912a6361843d86620e0c0e04009833e375c241804101a2033c061802b001212a42fd860d0c060a2c21e40098082067c2418dd7117624c43dc800912861834301843d9162245c49088bb005a006c015893907c2097c1e4824f0e3d002648b89210d860264049802d0036025c04a84850f6624fc004825512720f841e4843c8f670cc43d947b9819e00ac141860105151ece15f81c1068232aa21ec43d068634e238fcc9b0686344229cc5a70d82364a21ec43d180210ec5fe443d887a10fc65b44c3890a1202241c19f1216120c2618c351201130e26188968a3722342c744c3920603340618029003602540dc8515183a23fc442822b028208440978c4c8907067c485837f8a361ce20cfc8c3008222d40cf8945112a234c19886bf0de6033c049802b012a06e424186f712121efc403837905ae0b6c19f8341191632241bf8c8c8907130c04c80930c8218fc3dc8c5f089e0f7c49a437f854a0a0a0cfc8b5033e010444a837f057e18d419886bf012600a400d809703822424241834117f2074c0ea8c93188e089c0a04483866218d415f890903721afc0e083831266120c492437f833e235c45a8041112a1afc37980990126025c04a837f123e095447e891d121e18fc05086f70f7e201c0dc891b1136152c61d892286ff22d402088950d7e1bcc04c8093012a14e41bf89150c82028437b87bf100e1ecc44d854b128222a4443437f8d961afc609837f1036214437485030a121c7c44448a7892a168a29cc8b50082225447e8538900f0cc45fa834106f114e619886cb0d7e1bcc06780990126025c01580950c5218ac32186b70b4a16cc2a688a7051614e432080a1114a197442481b9100e24bc482cd7d0e0123f604c8093189114e619886bf0de6024c04a8539122a1ecc1bf80a117ea1bdc1a08c3e8a731b2c35f80cf0132024c04b802b012a095431585a50b660a2c00488a70c8202843928d93114a208429c891b124e0f242e048a78f72243c6c984ad122122965fa8343180d222e1a081c08d5f1fec264419f912a22d435f86f30082067c357890511fe1bdc4a28775120206e4259888b114a160c06680c3012a2214115821103b205c464348a58966024c04a8517182a02846f488fc9117140c28588851bd223f405081dd03b604ac10681a88d5f067c35788d0910f154442f46af916a067c35f86f3114a18fc37b87bf0662251435783790372234a357c945008222d40cf86af0d7e1bcc452863f06ce212441486cb06fa222c0dc8807110e12cc36d851709fa1c3c1f186430cd224a42d385d09117010445a819f0d5e22941c1837d128a0d9c2c1804101a2033404c8097114e160444585171b4218aa453c8b5066218fc48485bd0082033c049801b0056025436d870f0cd20a2c131893c8d5f1afc37988a50c7e0d9c37b87bf06621b2c067802b012a1abc4a288a711121ecc423837912820df425985170db613f4387888f067e0d0464548a78de618fc424883106620afc2d481c1121218641be81b90c86029440346af8de618fc4248099012a247c15f85a912121abc0dc84ab0a9a246a452c33106ca317c49a88a70c0e2292453c94511ce0d941988635057e24240dc8607114d24d648e8935128a18d415f89270372242262fc099012e095446e419f916a1414020819f0d7e1bcc46188dd0d9618fc10a4c5590a21ba21d8c37d0e1d067e28286bf0de60ec437b87bf1186026404b82550b061afc06680c30126239c19882bf03820dec1a08bf9195a) (ReplayFast.packedGroup 6 0x29272cc3190d1112f625e86bc9ca71ffc29e4e4f87aa112a724c81b10e21bfa721c6ed0dde2d3a6b7c473086926be70c89af1115291623e85510b1928de51b86410c66291251bcb070c6a28da6a9cd6f1aa6288a61bc4eb0d7911263518448961712b461b4a4d949a18cc31a8a38949b2c2c3208a4c9c7f18ec10a4e3d86320b8a71bc6df0b0213a423d85f29b33385c6cc4e358d922b5a57bc6c70d961b2457b4e2994da0d9c4bb4e278b56191430c4e258de21bbc55a4e238c76288a710c37d0749386e18a83a49aa7190454b444f9aa6113a662c4b3198928f651e86330c6a18bc51f4a5d94ba18d43178a609c3319243434b159b4e096a52fc6470c2e1a843804a5d969a18ec52f4a3d947a2c543208a5c947b18e431d8a3c9c2b16d435e4d8d9b1a1ba210ac6bf0429384636f86bc906b0cfc41a882d0ba5383625a805d00b2135a705c63f10351abe35788249bf30d9c4bc4df5841a16826f9c3c90e2d37164f3836514dd36ee05081de95e314145784db9825e260a497c101125d35966b288249b6f18c431a8a1e9b471b245384da18a0a2af26cec4bb0951112636184489b1f1b8c0b084fa9b170ca434b4d838936167a6bfc6df07af0fdc27b40a7814e0f5a369c6d30e1935e602a80ae9aef089c2ce4909877a24226bac1b10a9135b63188d6c9ae316ac32986169adf18d43198a16961f11d406f4a5594aa18fc31e8a3c94ab29543208b0e9adb18d43198a3a9ad71bdc050877503bd35a66c382e69acf36343904d658ff6133a6b1c46908ea1a5a375c6d50dd535861dd84710869357e37785a90c6235766d485c29ab7105c2684d598db61af26abc6df0be535564c1836714f1354e21b846908a1336604c8035027e33626a8c58f1a9f37143744d4d8d7e1b045664d4b86d2260a6a3c4bd0069350e0b08cba999f10442cd4803892a166a34ec2910ba514fe667869b0d3a186c401853e999f21242a187ff199d350636e835a9a7f1b642f94d3d8d6e1ac427b4d3b8c9220f269cc1ff039d34ce2d38637117120ce41988410d0d34c636686490dfd2c8e5918b2a9a5b1924695c5ff15a12c8e3248b229a530bec4944b258c8e194c5924d27897e1af2692c36514d9195625f81650ca932561fb8c949a4727741b28a649a430da44f54d1d8c8a2ca2375c5030dd5346615e81a89a271afc3618aaa9a2319245c74d0b87aa172a3e2c0630f89150e37785429a131bb440d88510e41341e31b86f69a0b18bc5a24d0386ca25b2680c20d074933fe369871087af12641eb845099f70e0c4238cf79d521c025a1cb4d0c6e2d0a67ac6c70d9629e2678c6f30dde2a1a677c36514e533b637686ef15b933ae2828507130133a66748ac90c5e2b2a674c6370c622b62021c207008502c60f680b099cf03bc72d472788c61c9a496c0ef125924a614c892899cb03d47674ba380ca2e8a5cdc459173504e6077813897a3145c5e8413583e604d20c8c2f70321338e1778ed699bf03bc71b492f860624ba485c1ef12152efe2328bbe970b0c145c240e38a3a038a043c109010d01ce0f8807285870bdc161486f81e621ba435c46110d521a622e88688e8f07d43a3486585f22192431c06710c5322602e8c8898d3080c6344cdb8406312210cc6db0431246e102891a8f4b04043d2488f8622223a625c5dd189502ae10180aa8ec70c243b14cd9876a135a669c5cf124d333e355853e999b12142c64cc78dda1f3a662c51309a133061c88910997b21043444cbb8a4213e265cc24f0c7e1da265bc303051101de03b8001001e03da498c237050d21ee14c817910f5220e1a18931110532861d4803f05320d0c650872d0faa38cc1f780bf04e532d67078ecc99631aec1af4cad854a37d2655c0fd015932a616a8ef4994711d418686210cf5249e0b68926994305e403d4c9d845e0a441374c9b88f608243858580920308cc4804c958db612ec2ba84f6992715d43ae4c8f80b2051a5c3c187170d32362c5848a991708bc17d826e99130acc2e4823904bd321e25a854898f7080c0a44c778d8e35fc37f47a3847e1e8a637c2fb067e390a634c4730a8a1602632c5b7085e189233cc9a9136a093c4e143bf813201ac1ab834f1bce1af41df80348cef19dc06e86788ecb169c43686490ec9312e35886b7055a379c181828480af015c0544b91972205e46254727811a019c0f7872705c1317e31e85c09247173c4914c4d895a1322446c88d0b2531262a28dec988f07940788838988707cc0a84c3f81a6008c0e34c3b8d6e135a61ac34710a930c635d86b50a0130961198e0298370bd47324195852606525e8c6e317a1305600983ee981f05dc0f2821a98171f6c72f8daf1cc2002c0a84c098b5218c42e14c018d6e1ac427e4bfd8b4e17025fac2fb1df52e865d08cc503aa306a5d0c1d703a2303a5cac757029d195e259865697171b1c37f4b89886218925bec1eb1c352dee36d894696e32dc45c58b7903a62e225b8cb7116fa07545d04b7183ae07445bd416d802a00140b6493f80d601a449f4111875204424a1c0d701a601bc03589430b01251e037806b096613f24a1c4bb09f924fe49d893f030225060ba8b86927f01ac49d8069127b2e540b88b8a927706240c18179188522ce13a8e1302ad1e5e3cb88109123224443f48a9915222ca49cc931126b22fc43f8363113d)) (q (ReplayFast.packedGroup 6 0x16cc33486268a9f153c06085009f73093c6044fb7861e243a7dac3bd0a8210da7d9c4b509a63ec62a68c7b0a8d1c5e38b8c549f5f014c0574fad8cd233027d5c3df09a13c3678680349e7311ec79c4fa98db615fc3884fa789763b9a7d2ca21150a0afc568431d9efe0a7418e4f679ece0e4448883a504460e2a7d1c4b31f431b8c0b084fc87cb12cc1f24f9f986614447cec05b09a13e6e1c1833106ed30be2d98c2e9f331a446514f978cb604ca7cac097061a3cf2669c1d703a2301a153c2a7046e0d44661c30f050531762328cd298b7079c079874c94bf19dc33d847b0e2120de18682ce8d371bbc3178c5b106e185c52f869b1cdd316e43a87cf0d321c0229fc6ef0a7d314e2cd81070b393066361881a981b30340ea81d11831303660681d71985074e0e98be8989f313c5ef41d398ba074c6294c4f989e074c62d4f9397ce2f7c5f48f9188ca08bc1d4892c9f1f093c5664f8d94de093c5094f8b81be00ac1414f7f807a3dfa7c4c03d1d991e5601787949f0f10342d14f85848a0b327c1c5e305093e061228794863b3b4418e4f7f853a01d2680c37d1a013df62d2862a9ef70cc41bc4f798406071a4a0c181041a24ec4a04c3988b6119461c4dfd85e637f467247cb84620b543e54f7797c62f743c48be09eeb00cc0188337076d3dce0f28f11029d37fe04782ed05aa37fa7b8ced9003a1f02701c23f06120a0a0e4c1c907de003c00a8e029edf312c5e985ca9edb10c42a64f6b8aca15227b1c31105113d7636f83f70be53cce0b081ac9de701747998262984711542444a518d82308c350869f1ab9290e779850092cb11cc219496394862594282896294932924528850712d5290e285850914850db619f8f451eba0db26b1c765067e3d8a32fcd630cbe18927b4c65f0c4d3d9e10f8f65871e0e927b1cd111cda21b27b0c6470dde1afc42286c70c8e16ac37786bf052a174c7afc81b1055374e07a84591bfd20ce419861698530174614453d9ba614f245bc6c1116d27fe31c89fe9c9707dc04a81071c953c6607a8f189db7018476d4f5b854e08dc14141c38686070a7acc46305c13d5e22b82e09e3f040c03482091e3d3d5604b830901bd3d4e22e8cdb875e0f9a123c2d1059a091c31249ab823e336a47bc1f302ad23562d88626919f197431348c981da01e236ac7331d990516232822f1259035e36a88ef028a1b6c36f86e301ad22fe2d3863d1b52317a06bc0d701a622fc47b88df119e145c4d585510b021cfc1b2889f07821de41ec88c911b2169c62f881d1afa34c430688e8919f22fc1b3887e828b1b5446a806b00d2008c00c8f5311de233c2828f5510fe05140b84f5580d63d46034802300323d427a9c6d511de1b8c45f83670a4221fa7a8c1470355251e28989469e9b14a47a6472b8e561ba27a6c3d90e7d3d261868245059d3d1e2f78b8e8ecb1b343b24ce585e633920c8c1ed0321338e1a18ce295fb1bb457e4f2d8de23cb2762c2ff1d8939060318e409817018c6054f45867e322a496c5cf1c3a248a07bc173125a36bc42d8013000603da705c6c11c15307e3608c1e9e873cd43884f418db219d43874f3f8ae2167a79ec1071d113cee1148f348ee3149c269438b8cca0e2a265c4ad025e132c3b88de09e730c1c5b64f35872a0e4c06f4f2b8a4e35da793c5650b3d3c9604281610a4206aa427c84f0e413c8e4b9836913c13c6e2aa883a9e27189c3b185f29e1b3af4693415982b20d7a785c6b30d6a04a2782c6e309f93bfe35c86b106b93bf62f686bc9de3057c0d644bd8dc612f26a4c25b046e378a582c50b16090b8e15f82e29a3f0f7c2284d1b8de62a3257ec6f10de62bf225bc3d1096e135a617c65b0c4d30a604c8ef0984330846a48c2f05b6347a610cc2105aa0b7c6144c2198420b5c68d48079d7a201a1e5ca8d15ae2b7451485ab057e0f2a403c4bb100d3be679d854a9deb0c041838626973b0c041664b91857e0dda0c1c36314ed05c65c8818302e22e72779c1ff023e05a20c9c02f03253bc61da80349dd70c2c1674ee99d82289a773c3bd08653b8635b85ca9daf190c3134ed582c2378c2d6830f05093b3e189867e9d970dcc4ab4ec78dc23af435e4ec195160afc56d4d278dc6349a75fc62b0cc20b3275ec333066a00d25c7c31105092cce37184bf066a1af2382c705171e2ccc2aa8b389d7705841ac44a989523ace37186bb06b501de03380769937326c7594eb98236047435e4eb594f20d944f84eb3840e0d62757c12109f93ab611980b087c318e410a40278032009c034806f07c2107a260c4c108693aae183870e9d5312b4729407d89fa01f427b4ea78dda1bbc5964ea38a5e3c72453c519114d394e72988489ce339c41744ea190e21c0274fc56f0e253a7624a8f249d3719146af449d893a123c06f4df99bf229ba74cc12b09a53a5e3f384268d5b1ab429e4d4b9a9627c274ac36712fd3a4628985349bc71b8c6f14e8f8c8e357a746c55516163a5c41d4e738afa1c326afc63f0d82206c4248d5f108220c434482d51ce52416482883e9d031d24405855c9cf320844364e75890a22323cbc7970b1d39ce2d486188fdb1bbc6d487ec9ce31e844134e6b849e255245bc7cf0b5222da734c57d07e613e2732c48d1de535b61f9867a94ab35b452a4e638d82357a72ec4fb09fa11dc2c04e5b861a) (ReplayFast.packedGroup 6 0x3da607c0e102022de40848bed020a2f6c8158bdf0482090c0b984dd17de3e242c587330efa303a816c45708b22fa42748bf0a057079417a89289adf05ac0b9816917ad245e17682d5063919560f981ef03d22f5c5ec8bdb01ce24bc5bc414b861e00bc092814b0d7a349c36f828a82970434017814b012a0c3c03685e9050a0a2c14683392056054c3b08daf0fbe1ccc8168be90caa27cc48b861d1add40b6100809508f2037c20580e11df540ae5eb817d02f22fbc20e8b788ecf1f543ab876706720d445eb817902a91d9e3b3875117d240a62e683eca04f13c45f84eb188b23ac2812c92917bd408e30982cea04302645f5841b17da407e205873b17d14076034810101bd3ffe19c83511ffe2f5a80dc5c91e6140660f3808f05ee1d243e38dcd202f071c5ec50158c420b3a809c08f05ee3982808c6131eed403e2018beca01b100c5f447d3810606ba1dbc3b70fa5402e0368f7f00ea2f7401b8237007e00d41db8be69fe3063c2718bee9f230d445ef473b882a2d4c0798455083a2fbc39d87f31e33397c7a94dbf85d60bb417782f317c22f7c5f9823f055e3e0a497cbe301ea0a7401e80790e5a1f544978bdf1fe636fa497cbe301ea0a7401e80790e6a1eac39687d5125e173460a8dbf97e611d46b7cf5317d530565f1829d01ea0bcc61c868317fe0c7c5fbc2d517c124be7768beb08ea400c5f9416f807a05ba3e0c4631fe22fc22c1c44317be107420a8bef17ce0bbc0be82950686106c5f68f570fb61f746d78e0702a60044137444384e62fcc07f806907c60c442f182af050a0a2420e801f00560ccc71887c109f227cc25342738c86160c5eb892f17c62fdc0b5827317be0abc321858317ae24bc5f18bf702d609cc5ef81a308ca03fc034841517ce0b843ed8e5f1b5e1fcc221833906822f940fd830f1f1639a41cd444380d2054c0aa810f03c207c40f9809517ca2fc41878f1f01be2fb423984431e3109ce17984651ff6173c1a182730f161e3c6d787df182a054a497c465082a2f9c17087db1b5e24bc0b58d6f06822fea6b7c15503e22fea497c41517ce119420e8bef05c21f6c6d78dbf17ba35bc497833907422f940be81f102a935be1f18bdf05223e4a5fbc0ff082a2f9c1d48d6f083638c45fb8bec9adf03fc20a8be708ca01a4010805117ba3e445ef841d17de106c1708bed0fae397c34180f51cce1fcc244848b087210fc2c28bf103fa11cc6b78f550c260b145f04f91851e3e422c1cce517e6065c20a8be7075211941f387db0fba202c703858317c60adc20e8dbf1ee22fbc5ee83390dc60e845f282ff193a2f7c1a78c4b0d7a13ac5f881f50dfa2e6a2c1cbf308ca03fc0cb841517ce0ea41f38e5f0fe607e434180f50916160c1155009883a2fba803c0ef00f12fee1d08be497ef2fdc5fd8b78a00b18843d1500388ca0fb2800c4731f693ffe0ba8dbc9ffb0ebc1d58be907fe2f9a612c08f18493fee14b8b791ff31e9c672c41b17d91e9e14a8ff70f4e33927fbc5cf08ca397c73d8ff587de00544914ff381ea0bf414b8c5c9fe3117422b8beb17da026478f4fc399c62f5a77dcedd16f13b7e5eb89ad1df526ae1cf8be503da07c45ec89ab17ad3876111816899330b14628c76317c130e65f18bfb85e603d41468c5d17be1a0c1548bdd007a3b7c03c4bf7851a0abc15a8bdf028a2f7258ec41517ce102c20d8be91872173c1d48e1d011e0bf42e7886508ca0a3419c8f7117b610545f383a900ca106c20e8bed17de0fbc0798e5f0fe6398439d81e903c610fc5f889ab17b1177e2e783a908ca0fba2ecc5df0bb1253606f838b008a11b434b494b9296253428289508e0b1c04363870494a712cc7e144ef8a12142c58e41c186620702272c52118a1137627284dd0d7913a627484ef1bcd17562d385d49497298c52985051495292652482db05aa2fea524cbf705ae32624b1c96314913fbe27a86bc9fdb3af42d64feb82ce3fa637184fa990725844da812f143132065a98c80887f110c641843f17d9110e221843b17d52486077892118453f9e0b981549fcb07940aa4c8d88ae3232029c053028d1fc63f887e3084d3f8e02d8146984710ec6114ee581de122c7728ecc9fc3119c7004db99072302c00983e6970336e44e649418b022e0406f493d8d82206a49dc93b128224f2708c4b31c213f7e11383a49df312142c94c038372300a60bc5251e392e861ec8cc497070f046624b8181a2033404c80951df1247e16d82d718c506de04c8097123d06d60da81b71c5507560ea8c1683a72e840e94b7f97023f7c5bf82d517053f7e16b82db17612f1604c80970c552ebe72f83ee97032e045d782df17893f760198031066d3de609d815b0a2e06aa61dc3df187612ba70ac6d91c29151e2a68f790a8d3f6e04b809904a93f662ba8e829faf0d945354fd58c6e1a227e9c58903d2086a7e6cfcd15553f462a88c769f9f14642b1859a9da33b446724501880e14027e6c3c915353f2e534836513c13f261f984fc9f8f279455d824f14391ece31e84450f661712704ce090b813c5678a807a9173169c45c4fc581de3b223f6c6310fd92c7e2be804491ff15a447f4995963e142c4ca499d8a0a14244ce499f8a0a14244cf4dfd81ea37f27e1c51309f53f0615f837a9f7f1b3c37683830ff139b63aa8e6d18113ef62d986269f77))) (q (q (ReplayFast.packedGroup 6 0x58c1db417b81562f5c4068bf30cb209e40bd465997ae039c5ed905303360ce432c8bd68bcb179c142417b97ae02ac0f08b7920922da407585e517de05ec7abcdaf0e663b72765c91d17b920364068f829d8b05e45bc480d97ae031c00f8ec5101a066a762cbd716f23b145bc8bd7041a05cc2f281a71d953b160bc8b6897ab116476d4b6997b607ec5f281fd17e207dc5ec80d916d20a0c7c1833917e636f43af87c91d892da65ed81fb17ca07dc5ec80ab047e2f841b9821f12ad17965bc80ab01d605cc2f28bf31f0608dc11f8bdd17c200f403a872d0e6a1d5c3d58b691fc22f925b4c1e104021f1608781508bcb2de40b980eb0156078481982790bca0004001803d1c822f7417982f917c62da45f045e582e602ac13c80eb03c2179403a800b17a9179682480610156078407582791b8e38ec5ec82ff04022f920cdc0c701b20a0c00f8e3102be039c65740ab83c2031c06c828d0f8a2f5c102820703f22f945f88bdb1eae179405582890506007c718819b17de41442c38bf308ce1bf420a85e717ce3d645f440ab851a3d5c2f287c517ae031c0ae8e3100a22f7414d80ab17c53d5e3e28bd703f22f6c7ab8b7920ab06348044f57a08a1f161468f570f8a2de40bc85e49eaf0a3406380d90506007c7ab816b1c6241245bc4f57851a1794205828d01b20a242f18be9051a17947018be1011e07845f9846505f2039c5ed841b17da03cc6dc47c59eae17340738bdb051a178c2f38bf317d21f14829c17720111f1620a8be70672039c5ed8ce508ca0ea407987c507de2f943ed8201041236bc08788f717e13d5e14680c701b20a14144801f101b0ce4718816b0cb3039c5ed84150816106c5f38be917da3f946d88f568bcb03645bc85e5179e40f22f2cb7900c2078406380d90b9a178c2f385e517e62fa4232905317ae08140ff820703f22f945ec8bf117b60bfc37e808d01d604443a28e9317ce399c40686590d0241541418e03045a2f841618319065e2f8a82ac0d3019a09fc14f834f02c60edc5ee50538bc62fcc2f38be908ca414c5bc80d9050608dc81e505397d217340f0833920a53e0e06c8f829d972de40f0823717ba00f482a8ecb17ca07ec102820117b62f5c08780eb00ea383c0a84ecb96f208dc82a823f17c2415c5ed81f71d962f6282bc23f17c22de411b905517ba00f407580750e6a1eac7f0cca91fc141565ee829d1fc33f845f1505382aa1d843ef83eca0a30364828815d0bc60a22828c0c701b238c400f8f82a09f07e40c68bda9eb33d642af904d90161f6a825cbef135a062c0fc8bdaa09306245ed81f9208f05e45eb504597ae07e40c48bdaa067119422d840117d10fd6396875700e509e63218339018e03641418e03051208dc5f08bdd011e0be481983f504f22de2819c34117c93f860638cfc8f8b078417f846518161f14047800f17c20fbc2e68bfe9a331f0c5ec44db841a32b41d243f583f608245ed8fe117e109e613c830f0056007c0738e3109b62fa420483f51a31136e00f827901ce2f6c718823f17c22fcc17c808f08ca179420d8de717da136c0798bf103d240ca7dac6271f69410e17c8bf305da2f8c2f18c0e8157339420a8be706ae0d3c62586bd01ce2f6c1a88be520560ce407980ab01ce2f6c0798357069e312c35e812306a22f9419c810105560c0c5ff828517c2007c205902d1c622fa40ae8067203102ae2e685e70bc62fa45f9806708ae0ea417f83ef0fb6397c3e38e610712023437e8bd901562fc2820cbd3207b0a7c5ee4fd3820a1d2a7c9c0ef1f25326614682af055a0aa42f18b7917c62f7401e842717d2401c3968e7f125e32627c9c1891fa532665f183110cf6184c64c4427807a178c23e83fd1f262f9c30990070e5a39fc3e682c517c2328c5f5843f08aa0eac213503b855a2f8a7c9c3111ad932360738bdb01e60f8c20e841517de2f9c7c98f71191a1a0434187a517c53dc622b87f31cbe0b8264ec5e3171d160e1d783ee88871cec5f542b585560e92139c34117ad08be2048be881cf03fc2058be904e6039c5f98be5045e2f8c15b8cfc845f36fc2218bdf045e0ad422b8ce4856b10545f3844317be36fc17085830fba2f5c7038f70845f0ad45ee841b082a0cfc64e8bed17ce1e3c22b83a90091039e81e903b056e0ad45ef8bdd045e039c5f182ef193a1e3c3ef827317e60c4c3e082e1207f10545f3503d84e62fcc18987c120762f7c20a8be705c21f7470383a117c60bbc2c18bd71ee33dc40cb833916ce32745ee503b8816110c5f4440188022fb281cc78517b93b662048bee81cf2f7419c8bdf00ca0d0c5eb80e71db22f6408684150816106c0468be717d22fb402584570752012400b503786e6071281ac1f100c60d1c4598e611c8a39ec00882749167002c00688b2a05f0c3c3d38bde81eb40bc07a808f05d640ce2e683f717d2019c771503185d60c0c1828bdf17ca08cc1a382751c26044a817cbf308ca0fdc5f4502b83ca079c149cbd706a22f92118c23105ea0a4c1384fe782122fb422b8459204e2fa2607c10116f200f40828bdb02122fb407080c903ca05cc8158bdf181e40b4142828b051a0ce403a8f899c1e3f9a607c0e102022de40828bdb20562f7c0b981e5007a03247c48be9181e0a14145828d067201d4396875702a93e260828bdb02022de40848bed01c2) (ReplayFast.packedGroup 6 0x17bc1f48be885570aac2f18bfe96d307c40b988c91f122d660778ecc919307c403180ef0002001c001803d029e2f743b08e4717a61f7c2e683e917d217bc5f9886f88b60bfc73047fd80ca023c0778299067e370c73d8ba320262fc40f88bd70fb33fc476e47c597c22f943968e3305321d6a043c301010d1d0614b88c88e4f0ab45ff41cf8b1207a45f48457039e3d647b8864910dd073e2c481e90aa22fa41d4845701de00441f787db1cbe202c3f9886f083a3d642ae86510a661c9c5ec81cf09f1017e5f38be90752115c033809901de0044239874117e61f145ed805f00d2040480e8f011e120c145ef8be117ca173c0f38baf2025017e04c84730e822fcc3e28bdb17d22f9c0088b790fb217342e78bdf17a60c0c7808c4b055a2f7402f8bff196e0a145f0802f181e3ed41df8bd68fb3115c077818902211f165f4845701de0044073810516f23c045ef85cf05fa157a3a0c47317d22f9c23e8011060e40745bc841f0d221d045ed81051fa63c040b18bd719422f7a3a0c691002211cc183901d16f2115c07787c50b9a1d0408847c588ae019c0778ca30f022f845f2808f03ce0bdc7308e771d921d060b984e317ad1966077847d17d610fc22a84868a1f0c1c744450d81d6062c76641f788ca019c17c808f03ee07d4117c1e117c907de077846500ce0be404787e10e5a07dc11785cf17be2f4c5ee803d208201e2117c08f05f2119403380ef1dc507de03380ef0e9a1f7c81441e181de0e845ed81e91c3e3e4a0b1c16317be05ee18182ad065d058e0b18b790b9a115c07780670022173c5f9847b060e19ec3c0861317ca05ec78480df17c2025411980b117b105ee17d806b17ae07c449441638022039c5ed90210e762fac2398f01203a2f7c18385cf17e502ae60583e6809b381c480401182f62fb407781f717d202ac5ef801108b22fc41038209040607f45eb8be517b22f6c1a3804d16f205cc3e180f39b5e1ccc13640b99d922f9a026c1f717d23b640558bdf02f62fb4008845917e208245f2820717ae0d1c0fe8bdb0406043c077858b02ee3dca008c17b17da03bc0558bdf03c22d640b180f317b602e40088be5040a08041048bd7021e2fc42c48175009a2fbc41c815105fa1d843fa87fd101e21bc243850f0a1a2e6c31c8c190d8e3a82026c04d16f207dc117401182f62fb40778163009a2de405c80f317b607dc5f480ab17be01940f082fb0e921df40088bd7040e2fc42c4821b0812413c5f7401181562f7c032817b17da03bc05c81e105f6398473d81f717d20d1c13a8011081239040ffc17717dd02e60bd8bed01de02ac5ef808d01722f640ff820117ae40d45f2404d81e62f6c0bd8bed01de02ac5ef8659011a00040058bd903fe08045eb8be502e632d402646939dba1cb43ab8f4a8cb303cc5ed817b17da03bc0fb8be901562f7c32c8bf30bc20ff45f3869305f60bd41778be517c22f8c1048b691f322fc4764843f0b121d02349c17b17da03bc0b180ab17be07843ec465982f62fb407781f717d202ac5ef806503c2412417e8e611cee09b6764880c81e705ec5f680ef01562f7c0f080e703f207ec5bc8bd71a522f92077c0ef01e61a4a0b1c1f717d2058c134c40b16f1058e32c80ab17be0bec136826917ca2da47ab81628cb307dc5f486590f8a20361fe8be68f8b412c0558bdf00ca078401f8ec9101a1cb413587570fc202340058bd9029e07fc5eb465983ee101c5f4455f8532249a0fbc0ab17be07dc5eb820517ca0bec0f081ff17b202340bd8bed03f22f6c079820717e20194758868108ae1d244058e611cbe162406d80d90abe0fb45df86f90b9a19f45f941f782f62fb40fb8bdb08ae03cc07b8b790cb240220fbc17b17da115c05581f717bd19660bd8bed08ae02ac5ef865917b607de07381f703f62de45ec8be501de219a32cc17b17da0784079858b02ee3c440bb80ab17be3f9432c87c482f705ec20d8b7882f705ec5f2820917e22da41028bd70402043c0fd8bdb01d610345f3803f196a310a0bdc0ab17be078417d817b17ae07fc10381f917b22fc45ed808d01d62fd46548777191532a60558bdf00ca07843f084632019322e10d8587082e2fba5fad04502f741240558bdf068e0bec0f08bf502f62f6c075892897eb02ac5ef875f1c0e0a640558bdf068e078406c8bf5191603b45ee808717c52da60fd820517b605cc5eb480da09602ac5ef806503c238ec0468bd903fe080476f8be48f8b0d1c5f2419ba02a2faa055c19b01562f6c07381f9208e2de2055c19b015608343e28b79055605d45eb820507491f160c4819b8156066c81d40f181e203b4349cbdb01ce2de213cc2af16f1066e13c819b0eae02ac32c8be505522de40ae8bdc8cb3078410282010f8a2f5a0cdc72d03362de413cc2af0155066e05582ad05522f8c5ee80ed1efd05ee0fc81f717ae36f45ec416383f608141008bdb1a322f5a0aec0ed05e20c7416a8c50815702ac063817b040a081c0fc8be517e22f6c0b18b7903360574718801f20aa3e0c3f58bf30dfa257a0b1c17b03f22f6c0c4816302f607e45ed80eb00c2081c5f8820517ca02ac0f080c701b201d439a8e770f5609e41418e03046e2f845ee8ca920262f8c2338459065e2fcc3498bec84f3059c0bd416382f6036406980cd007a00fc5ee8be7046e0a1414186e1069e)) (q (ReplayFast.packedGroup 6 0x2d423b847108f22fc45f58bf303de14dc3a687e710d63ff4161c29916f107860b78bdf01da06445f0845300ca047c5ec808d016a07845f4847708e211e45f88beb17e607bc29b86150e9a1f9c16141e182de2f7c076819117c2114c032811f17b2023405a81e106932fcc23d847517e22fac0f78f191cc107861198453023e2f6405a89230b9e1e3c61287df03de0d245f883af08e62faa076c0b117ca07845bc80ed01d62f8c1a2c3a117b507860778ce48323114c0b78bdf023e2f6405a819103de078c5f88bdb08f611dc0738bf317d22de42e7855e8323114c0588be502de2f7c032811f17b2023405a8e931cc21d347038e5f0fce06445f9834508e211cc2348be917e22fb42e78349002a0ea44918be71ff62f8c20a81e116f10d2622983ee868b047c5ec808d016a114c0b78bdf00ca1d343f38191005e0b3c5f58bf308a6023405a80650e9a1f9c7308e5f0c260b0c29b8bf108ee2f1c5f442c388a610a41d783ab101a2fa20c8c453005e11e423d847517d22fc45f58537075e17a2058c16f17be019408f8bd9011a02d4086802f03da1d1c3c6878b1c7202c4229847908f611d43a68be917e22fac3f3853712160ebc1b9888f085102c63a381230242176401480230022037c3c58e390e8e1e3408f8bd903da05bc5ef812302420434018802f093e302c0588beb17360b3c6d28be10a6640da058c0310e8e302c3c6811f17b2023405a81ed02de2f7c0328121024600a4011801101be127c7498eb70f161f1c71c810d005e2d5c30f82cf0cfe2f8437c870704660dcc0c882c30d7a02c40e28349068a169431a8f2c8c3f019430984f30d7a187c45d4c0b8e8e1e3408f8bd9011a02d40f6816f17be01940188121024600a4011801101be127c3a687e70f1638e4086802f17e2302c5f5853712160dcc5f082cf0c3e184c35e8429075e13d45f44c0b97b22e6c2a4c549086d2e6e03286130c4222ee7568be0893f127c5f8846308be2fa45f5880f901e3fba24fc4f117d2115c5f6849f08ba2faa24fcb9b093e22ec27986bc8f171d1c3c6811f17b207b40b78bdf00ca023405a874916da2fc43c584570f5313c45f4478b8242048c3a3811f17b207b404680b502de2f7c032878d0e9200a4011801108a6037c5b68bf10f521e2c0178bed1e42040c5f18b79052e0c84340900f17d211745f58b9b0b9a306c5dad01517c12e6e33d867d0c3a1c1c35e4b6d88b2118c48dd00f17d11e3601180290022038407780df08de2fb23a3c11f17b205bc5ef8023005200445f9878d01c203bc06f8bed08d611b42348be917e22fac29b8746911f184c1678be08e8f2f2c82687468f1b2fcc08f8bd903da05bc5ef8065011a02d43938e930e923984703880b1cbe1e345f485cf07de0054783478d823e2f640f680230052004427884e717e22fbc37e8747173614cc29b8bed17d6399427f42758f1a09d2393c121023e119c2328bf11b822fa22f8ce930f9237322f5c2af16f20aae1568c3882df05940918121005e0a2c0b78be904f317ac2f886bc82df048c090802f05162fd45f98283023e2f6405a83e304f20abc5bc8727055607bc5f8847308da2fac5f6816f18711c9e076903a8bd3408c21442ab97ea0abc5bc8bf308ca0a342e6808d0e3909e6017828304f200a4011801101be03840918121005e0a2c5fa8bf308ca0a0c14685cd023e2f6404680b505561c7217bc2a917b90aae01480230022037c0f781e317e22f6c44c8b6d187102d617582ab17e600bc5da80b50bc60a2a05ac2ab17e62ed419a80b50bd2349a05ac339176a02ec05a82eb021a00bc142828d055a2f8c1788be506a22f5c13c81790e4d0aae1558bb505d600bc32182f317c60bdc09982b7855a0a120b7cbe905160a0c65685cd051a0adc5ee816f16f10bde1798be3176a0bac01782f7055a0a0a1abc02f111e187459942f785560be45f0862316650aae5da82ab17e60be43d18be085572ed4175810d005e302c23c847b08ea2fa45f88beb05ee0a2c19c82ab17ae23dc6d88f52855700bc5da82eb05ee0a2c091835706a22f947a482aa85ef302c33985cd08ea2fac23d8bf108f22fa45da82eb021a00bc00882cf17c20bdc5f2839b12360ce409a8bd698172ed41758023005200bc00880df059e2f841768be30bc60cae33d832b05092fd62f48efc976b2f7c17d8be505ea1e545f0480f88ea18745da455d8b0a116407787f5101e121c21c84ff07fa14cc5f3855b0ab920265bc858508b203bc1fe8be71d92156c396873710121fd42ae8dcf0a6610e427f465999462f822adc06f0b0a03bc0f781e903ea2f645ed8be5012a063c76487370fea19642388b8517c60fdc238803f0b0a11640778ec91dca1cb439b86810d0620243fa8bf31b9e3bbc21c86f909fe14cc2ad484d80c2161422c80ef0fc21fbc6e78659087213fc2998e8089bb13a45f88241048613745f7858517e608fc5f082f9011e116c07783fd08162f9c5bc80610fe2213425d8de709ea2f5c4d681f31bf63b223f8c45b08fa2fac21f86590c2a0eac3f84baf80c601947c88bd69747116c232846117da2fa45f5809910b90fa65ed80e117c605cc0f2833900220a841f487279eae053a1f4c10d038e043a155c2f717c1004e0f88e7700c603bc8098be10e5a1f5400580130fc20bec1788bdf17c60aac5bc87270b9a) (q (ReplayFast.packedGroup 6 0x2fa40328bd7021a008c014801101c203bc06f8bed08da11a45f8813517d504a6017812906aa03c45f18303056d0d56094835500ca2f5c1ab8309061e2f845f2834101e50d5e046806517ae07ac05a812906aa0434017828b067239121aac0b917d201945eb8023005200bc008845308ca118c22b8bf317e22fb41888f3d1e420a2c06f810307d22de2094c1b100ca00bc1aa830f06ae0a0c19a84bf02510d5e1c38be306aa0c3c1ab806517ae07ac04680b917d2018c05a85e317e60abc23282a916f21f845ee872d02f23dfa1c3c02f070e0ab46bd4387811a01945eb81eb016a0d54187835700c602e45f4838717da115c3a48daf1ffe0d121c3c355061e0d5c046806517ae02d401180290022042406f845316fa106c1d0893a86af173405c8be900ca2f5c0868023005200bc00880e101de03c406f8bed17c611b423482ad1af62fc45f5833902690d5603281b11e1600bc1aa80f117c60ab46bd833506b90d560328bd717ca178c5f9811f01722fa423282f783d602d4046810d1c8903ce0328bd7011a07ac05a80630be102e607980b90bce2f7a13cc46b17d909b6032834317ad09a6182830b17c62f840788297184902e60328bd7068602e20c8c29917bd05be0328bd7004600a4008816e81e703cc807416f979204245f28f01068e2f7a079c19100ca2f5c011802908fa03bc0b78bf109c2102c5bc89ad01e602f40f281f103d62f6c5f28bd9170a2f8c1fe8be71d921cdc3fa81ff091210e4481843e83ff1a04341878117e5054601f80ef124212245f58439120503ce0b78bf109c201942058b79135a03bc5eb810d01e605420b7c0ef00ca2f5c0f9845904d201945eb80b5021a07fc0a8816f107107fe0329046832302e419c806517ae00bc06e828b06862f7a05cc06517ae02d408680b908a611dc238846b17e22fac5f681f3012203bc7224113880e2fba05cc065032236bc399840b16f202e45ef811317c607fc091c0f104d9044e014802f0022044c1818f0110ba2e8c0918bec8173102c5bc81911b5e1ccc3af8e07016a09cc05c8be3016e044a05cc065080e0ff44d680b8800b001403c4273852e1d04002c00504dd06460328bd7032207cc0f28bf117b6039c5bc806517ae043427089ad02a506460328bd7021a053c0c88ec483ff101c4d6419181ce10240ff8bda822701945eb8063016a04340c8830506022f945f081f1011e044c17b8e60847b384c480419180ca2f5c05a810d004600a400880df203a03840828b7917b605cc0f2814f1c8205be6d780010da9048e22a8bf317d617bc1ab832a823f019413941139c8e055a076c28b0672044a058c76b0f9208f2032c0b5021a00c408f812102462f6404680b101da05bc5f9830706260c341888be317ca2f845ef80f106e601940c88be909e22fc44078beb1216117c7164191816205bc5f9830717c60c445ef829506262f941868be10eb602c40b78bf306222f7c032811f17b20c4c5f2830d17c20dcc119830717c603c407680dd011a02d408680310f0e39ec7338e2f1cc20b240e2845d0c2606420b7c2790f0e02c40b78be306062f7c1828be506022f841aa8be9067e21921aac0b102de2f8c1818bdf00ca03b408f8bd9011a02d413c87270e8a0bde077900e84f3047c5ec80b102de2f8c1828be506022f841b9830317be08cc07680dd016a04340188e671c5e0b240e286130c2a0646299843717d505be0918121005e05bc5ef835517d2064413c8165050d06460b78bdf03222de4150811f17b202c41878be506122f841b980f10f960bda1aac10d023e2f64058816f17be0c3c5f2830917c20dcc07680f1011a02d40c88b7900c211943a48e39038a14cc3e382a1062a0e1c6fe86f90dfa2fb41d28d9717e10646058816f17be0c3c0738e1a82df05bc14b8ffb06922de20b7c0f102de2fc4233819116f23fe41a4c40b17d106460768065023e2f6404680b51cc2397c7498e0703222fa42e78ff4832303b408f8bd9011a02d476d803f101905be0b7845b08ca246a0b7c06501e203b4058811f17b2023405a8e931c0e05bc5f280ed023e2f6404684f117d2173c637416f86162f8411989230f5103b605880dd0192047c5ec80b5004600a405981ef03c607b45f88bdb17ca27cc0738b85061e2fcc5bc8be317be0a5c2788c5d17d102c608f8bd901622fa407681ef204d03b60588be9023e2f640468121016a139c6e083fd0806102c5f78bf117ce2fb44268b78816302c45f981910052008c00880ed01be03840b78bdf023e2f6405a85cf08ca0d245ed81e303910d2607081e181ce31745bc40b1802202c45f281e102ca0e6a0f0c0290046004407680df01c202c45f2816f17be019408f8bd9011a048c09080b500621be4384870b0d7a2fc40f7835517d6117c29b8749101615820c8c16f17be06445f4840b05850646014801101da05bc5ef819117e63fec5f1901d05850646018811f0242048c07680290046004406f816f17be176424f80e101622f940328bd9011a02d40f086bd06921c2c5f881ef0e921d3440587e703222fac1aac61d0a910d2633e8691052a2f8a0f0c70906aa0e6a0c8c1ef075e14dc21486131d9e1be42b040ed82de2f7c032811f17b2023405a845301da06440f083ab17d20d245f08b1d05850eae0f0816f17be03b40c88be108a6019408f8bd9011a) (ReplayFast.packedGroup 6 0x17bc2528eee81670044385806302e602dc026810f10b60e6c6d7834b06a61ccc150900a816300446c04065816e02f405f892880c70c441898bdf186a2f92026c03101722fa40588bd9024a049c026845308ca118c22e845717e62fc45f58bed0a8a10dc219861d0d7a1c1c24a8c68809b02c45ec806517ae02d40868023005200440798bf1009a02cc5f9819b08f6037c0318bed11323cdc0818bdb17c62de40b98c4680c701340798bf101662fcc0cd811f00ca2f5c05a810d00c62f6c0f2826880c704d402680b317e6066c0798bf1023e04a45ef80b917d201945eb8063016a008c01480e71e722de45f18f0f02961f743ef8e070e6e09cc0a68edc829702e45f480b317e603cc5f8813501ce2de40328bd7016a018c026811f03363c3c7a989ab17d504d60598bf302522f7c0798bf1004600a409a8bdb01ce3ce45bc829717c504d602680b317e6066c0798bf1023e02e45f4806517ae02d408681e501ee20e48298b78816703cc5f8804d023e02c45ec80b917d201945eb80b5021a00740118029002202cc5f18f3717da04d4146814b17b6079407b8b79203a04042398e3117d605ac0488838829701340798bf101662f8c0328bd702522f7c08f80b501722fa42e7903517f504d602680f317e202e45f4812917be173c08f806517ae02d40e481e503c22f6a059c0b917d204a45ef85cf01e62fc4026811f00ca2f5c05a802300523fec0e481e517b6039c09b8b791fe62fb2026c12917be02e45f4806517ae02d409a804d02962fcc2e7903517ca0c141858be317c23fec8178c1b17da1e3c3ef8bcb0bbe2fac2238be6809b03740948bdf01e62fc405c8be900ca2f5c08680b301de03c45f68be302de0c1c180815717e62f843af85cf0099052e0948bdf00ca2f5c05a810d06260c345f28be103e20d1c78b413582522f7c0798bf101622f640328bd7016a04342a28beb012204d40a58bf306262f940f88ef6829704d40588bd901e62fc42a28beb0a6604a45ef80b917d201945eb80b50b9e40d45e68be50c2a0c2c5f0413581ba03cc5f8806517ae043405980ef01e22fb45f1816f060e0c040ab8bf317c21d643f1814a825304a41848be1011e02d41818be301e201945eb830f17ca07c4086813504d22f6a0a5c0b117b202e45f485330a8a21a45f5413581ce2de4094830317c603c40328bd7061e2f940f8830917c2023c06480f317e202d4086883902d63d3c4d6412981e62fc40588bd9024e04940328bd7016a0434017811f02522fcc5fa819b05160ce472281f102962f92094c12901e62fc408f80b917d201945eb810d005e04d45bc81750b9a0fb43ed87df1b5e1cdc11e8283067205e40a9423d80ca2f5c146820f82f23b720bac13516f202e45f4802f05560a1209ac0b117b2049c018801d004600a401782af05060a142ee8ec6825303cc5f8811f00ca2f5c011802900222fb409b846d17b6037c0f2810316f205cc05c8be9016a01da08fc0230052004407080ef01be11b45f640f3805e03cc5ef811f061e04a419c8283026a03c481d413581622f642a8811f02520ce401780f317be0c3c1458127024a2fd409a8be1011e2fcc2e6828300ca2f5c0f980b917d2018c05a810d004620e43a685eb0fbe2fb44318beb02ea392c5ed4135912e083a094c0f317be047c187806517ae07cc05c8be901622f640938125016a043401788f70ec21f7c0948e45011e02440078be117d60fbc2e687a30516188c1a986bc825300bc0788135047a2f8a08fc0f317be00bc5f2811f025203c45f18303026a08f62e682b682532f9405c8be9021a01945eb811f11ee1d843ef8e4701e62f7c0f980b117b2049403180b5005e3914809800f17c20fbc18485cd0b5a0a2a079c26d01e62f8c05c8be902522fcc2e7823d00ca2f5c0f980b5021a04d44598e44847b01945eb810d06020c145f08be5068e08f447b412981e62f8c0328bd703e602d408683070f1a066c7228129068e07165fd8bda833700bc047809103362f82094c0f317c60c1c3c6806517ae07cc05a810d04d103ce0328bd703e602d408680f101e62de40738bdb02522fcc0e2826982ea20e20e2c02f011e02445f08beb0c4220da094c0f100ca2f5c0f980b917d202d42e78ffb039103ce078806517ae02d40f98928816302c41348bf302522f7c0328bd703d602d40148011060e1e34079901d12522de2079c26917e601945eb81eb011a02e45f48063016a114c23a874d17d61f7c66d40b180ca2f5c0948bdf06862f8c058812917be02e45f4806517ae008c014801101e62f940e2845308ae1f0406f889916f221545ed41c597c603c403282f717ad03ce05880f102522f7c0328bd710ce02e45f4806517ae008c014801108a6115c06f8bed020622645bc8c3517b502c6078826917e604a45ef806503623c2c5eb81eb01722fa4086803100220374189830d17ca2f841a38373016203cc0e2846308ba115c2998bf117d62fb421b86711d0e12fc2ca426982522f7c0328bd703d602e45f480b50b9e11941aa835717c603c47fc827516f20d1c1348be486af0d5405c8be902522f7c2e7806517ae0c048188be086ab02e45f4812917be173c0328bd706aa0d0c09a435580ca2f5c0948bdf068609d605c8be908ca01945eb81eb016a0234031874d0fbe3a4c703812917be173c13a41358172)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70c5eb84f102de2fc20a8c0f517be05540a88bed0652003c5bc82b317ba00f41468163200e2fc439687331c661df47a28f930389066e6b78bda82eb16140d0900682ab03d45ef801102ea1a4434a832517e62fb417e85cf17d201bc20383fd17de2f9c0bb8f0901be2f840aa80990fe20e842c58bda82ef11dc2388bf117d602440b7417581ea2f7c67e832f17e60c1418085cf17d205565f08be5001e2de42018bed08b605520b7c3fd17ce101c5f7800f16f2156c42641558f8a1ff20a8c07b17e6173c80640f5855a0c0c07a8ec317d903d62e682ad17fe2f84008815117e60c0c45280f517d2003c5bc8c4b03ee2fc4239862b17d618540078b7917a62f74156829f13d505461568cfc81eb0c0c0078b79017209e2073cde7050902ae8138bd680bf00d41d983bb00be2f9a033c2d5063d017e6118bea801f0d2402f8be31b7e019c5eb841b17da039c5ed80ef2012115c0f281770156003c6dc40ab82ee02aa02fc0e717b6408407a805f17e503d620d8bed01ce2f6c008840b01ea110c5f4405f882a2f9c20d8bed01ce2f6c2058be9039e1cec5f8805f17d5019e0338ce4822303c410d406781ce2f6c026801100ce07a40f18bf117b213c45f4873b18922faa033c06717c610540a8811117e213c402f415181ce2f6c80f8bea8223019c5f180e717b6408400880f517e6102c20a8be701ce073c5ed40f588ea0c1c80e4067869240fc20e80e717b61cec5f5845700ce36fc0778bef0b16063407a821b17be1dec3bf8777052a3fdc3d587e103920c845f9808f0b9a1a0432c40f59b7e039c5ed8bef055e1cec5f583a908ae019c077818d01562f5c07a8bdd053632345f985e31ec62ffc8158dff17c102ae0f280aa81eb0134034809900a208dc01a83bd055e039c5ed82a7077e2f944988f5b1c06079c2f180f517c100165f48bdf05de019c07784530f4e2fcc23a847b17d62fc404883af02a2013400881e903e62f6c5eb80e716f23d4c3ee87df1c0e1cdc76e800502d60442091c31517e611d45f5847b17e20ebc048806701de114c11b823f17ba2f84176812302a3398472f83e682471954076c1f303ea0a4a05cc0b908f20ab426e85e4817304d400880b881d7004423b80eb060604d405c40eb880e01845f184f109d22f5c4d681230e5a1cdc73b87570fea03ac146816f051603b419c8bd902aa02f40f88be503fe0544406416f81de0c3c184831117ca2f845f981f1011e21ba075c287050a0ce4187815503e22f92058c189205603ac19c8061009a00440a98be3060640645d180b117e62fb40ab8ce708ae11645f78be909c22fc20abc29f17ba178c5e940b18212004422980b11e01054e18a8d00829b2f3c5ee4135820a2f6c0c48135055a32da0a5c04317e104d65e98bdd007a04145ed810917da018407080c920560a7c03a82ad1cee0a145ff902d17c2404c60782928253245c5f04127a056086a092c03d01c2143403c8bdb053a04145f1411f852e0bbc078804d002239dc73d8edd04e605ac4d68111867205a2087cbe7007e0a5c0ff892117d6043639b87f50a060a5c17780f107fa2f9c2ae8bf109e22f5c0818be503fe338c05e81eb02a22f62081cbd703e23b7a079c5b10b9503a601e82f301e2317403c8bdf0e5a01b473f801105e60b1462e8be11eaa2f7a051c3110bc6229203dc07b17c603c4347846f0022106c2018417081a2de45f48bef17ce0a840c78edd075203cc3968e7f0faa38cc051810702062f7c0868be11f2a03a405e82e0821b041c23781c317ae1d2c05883e68207004403685e31eaa2f3c33d8be117ba184c16240a388362de403d868f08de04345ef81030145043620b841b035e2f6c03d8be316f20a840788bef031e3b743968e3301e60134008810d17ae05a419c8dc317c20bbc0c480f10672065481c410d86862152081cbe305422f6c0c480c901e2178c5e7867b17ba184c7bb875107d2057414940f381e20c4c186831117ca2f845ef833f052a370c719872d08362de40c78edc81d301a40358fc316f1028e5f180f1002201b418885e3114a3d54154867b051a404203dc0a30bc22fa42f18bdf08362de42e68417081a2fbc5f3803f075200440c78299194201ec5eb872d00d61f5403280b107dd028e20b80a281730ab445240a388de1a3c6cd80a300d201ac0368b7917ae06ac4d6888317bd028e237868f1b36367c0748613021200440328f09012a3f6c5f08bd90c22106c1568b7917be028c5f2870b0fd6002205ac30305060d445eb8179016a2fa414285cd0022178c5f98ba3022203ac1a240b586061792059ce7f0c86004418780b517c218540598be90bce24745ee82c517c60ab4142802b09ba21745f640b588c202e45f182ad016a2ffa05cc091009a03c405a875106a22ebc5eb87e103d602de1dc8bd8816b1f542e685e70b062fa2059c30f075e1f5473f84610c2a02cc1628bdd016a2f3a059c4610f9a0ebc43485330faa2f8c05980b58b9a0fba059c2ad0eae01340088cb71bda0e845ec8fff17b50196084850e80c72de405b80bd017e0194058801100c60c1c79040b181322fac22e900c80cb01b4812406397b62de45f1806308a6004406f806517be02c41f48b7902e602dc05f84db17ba178c18e875117ed02c65ed8b7900ca2f7c229801100c6037c38580b1016631a45f5845d17d2) (ReplayFast.packedGroup 6 0x2fbc5f8818f0b0a202408f8beb0fe6121c1fe8b52814700340028be903e207d4055400d812a2fb403d800517d201bc043805f17be0bbc0078b79052e03c400880a317c202cc5f3803f012e3b6c3968091001a38cc5f5826f08e221f419f8be4816700141fe8be8814701ec043805f17be0bbc0078b7901e201840478e61001e2de4043805f17be0a5c04a8bed1cee025c5f3800517d20fec08f4097807e401a04ac005201901ee0028be9201e025c5f8808700be2f7c17780f1001e2de414b807b012a040c5f2800517d201bc22d845517e62fac04c89f2812f021c02f8bdf05de03c40078b79052e01ec04a810317ca00145f4806f00221164233845f17da2fcc5f583131c9902560028be9012a2fc422c8400812b00142708be880f700145f484f116da2fc203cc5cf00cd00160028bed010e017c5ef82ef001e2de414b80f118ba019e03d8bf2800b0f8c043805f17be0bbc0078b79052e03c40088ff3000a115c5f989270b9a019c5f08097061a037c0358bd7012a01e4048887917d61834651409583e202cc5f2406780be2f7c0078b79010e0a5c177845701e2249c2e68ff317e60f8c002823300ce2f9418980a301662f5c15e809501322f645f581ef075e2fc438584e31d9e047c30987990fca0b240de842881670c4c00881eb17b2025461f80de8147017c5ef808f08ae003c5bc808705de0a5c078807980c23c3a033c05f17be08cc22b800f16f2021c02f8bdf05de0a5c033826f0f1e38cc3968741000e0122033c05f067e2f7a02fc06706222fcc043807917da1a0c22d830917c2023c1878be505d6033c03680f1001e2de40518bdd046e02cc05c8be900be2fc41fb80ea80bf003c5bc8061009a07d45ea87e1006e1fbc02f40b9862a003c5bc8c3901723b4480340b9846e01b40078b79009a00dc01f803517ce0f3c79840b3801e2de4150808680f3019c043800f16f20a841888bf301e2003c5bc8403081a2fa45f38465075200fc03c872d0faa0f9a051c03d053a0b54163406780da021c0078b790022019c5f68e4d17d602cc5f482a1014502ce033900e8147019c5f6806d010e003c5bc801101462fc42368f5501be2f8403d8bf30c2a03a45ee82a9179e06dc45740a388ba02440338bed010e03c40078b7900f62fcc17980a30e3a3b6c2e6803d0299028e0078b79009a004407681f503e62f945eb80b302d21cb473e4067810e0c540078b7901462fa403385cd0bc62fcc61c80b90542003c5bc9007006e00fc01e816317cd02e639687d52005019e0518be9010e0c540078b7900222f3c5ee803d053a401c39a87ab182a019c14281231149019e0518be9010e0c545e78bdd001e2de414e803d200e1cd43d58c1517e603c464c868100ce02e45f0406785da019a05cc06d010e0c540078b79002224bc7aa40a3810e03c40078b790bce24740758bdd17e200f414e845901462fcc34181750225028e043800f16f224745ee829d0bce004423c84270c1a2292043c00f16f22f8c04380a317da03bc5ef83030bce02e2077c00f16f20a640518bed17c6021c03780f5001e2de400880ef17ba05445f08c1b1c661cb40b6814517d6026406f8307060a2fcc5f2845b0ff905160778bdd02a22f845f180f5183638cc396816d028a028c5f6808700de003c5bc8011084211543fe8be5060a037c45685db0bc218b45f98615115d05b617a808f01462fb45f18087001e2de4030845308ee1ff41178bf082a305140518bed17c6021c037800f16f20044784816f191211c43408be717d600fc49040ef81462fb45f1808700de03d40078b79002203ba0a2c0a317da2f8c043806f01ea003c5bc8011051a0acc1568bdd17be03be077872d1c6608c44928be117e611e478440ef801e2de401e900681472f8c201808797d2028c03d8bf301de2f7c2068be70752021a077c0a300f62fcc0a8800f002201b41568303114a3e2c7808f09036e025404c8be117b22fac30a890d06e62f941a883a1034a24ec444408782aa1194496814504662f740438be0814705445f480f500222fb40b68beb01462f8404b8f091e022f7c0358bd7001e2de477687df0e6e03bc0bb8cdf05f62f941d0893f037505de0f281f10389028e5f480f5001e2de45f6816d17d63bb43ee8e07014605dc5ef40a385762fa407a800f16f22fb40b68beb1dda1f5c3f1815100220ab462580a31e0218b45f9809505f218544348bd919be06f448641778532306a0b6cbed02a2004404c8f0117be2fa407a816d17e60c1c06f8025176a115c0078b7901de0bd42af416f86020cba0b6c00f16f20bf414c800f16f203bc62e4155801e0b0a0a8c0f517d2054406e800f16f20554197829f05322f745ef825d0bea2f4a0aac0f517d2054467e845317d2003c5bc80f502aa2fb4077872302da2fcc4918bdf02de2fac2398bf103ee31420b7c45317d203d40078b7902aa2fb4077816d0e462fcc4918bdf02a23bb472f87df02f61fcc39b8681200e122401b803d16a6058e80d8bdc82ab03d40a880dd1d8505460078b79051a0acc1568bdd17be00f40a88bf3124a1e3c71987df0e5a401c5f6846917962faa0a8c00f16f200f403d813917d903d607a815117d103d680780f517be055423c8bf305fa05da0aac06f001e2de40aa82b317ba00f407a8bdf051a00447848be1011e0bd4803872d1c66)) (q (ReplayFast.packedGroup 6 0x14070800f16f2000405e800b002a2262005c001001e010c002810b00164032021c001017a001c5eb800501c2003c5bc810917da0056812800b17d2003c5bc845908b62fc45f985ef01d5002e0038bd7000a003c22b846508c62fb444c8bf300c62fc2001c005019208dc14682850dc20314061800f16f201341a583b705422f9c05a8be28003001406280c3001e2de4026800100162f7c001828d001a0d2c1a982a1053e2f8c5ee82370023012405a8be6801b0a340038bd7000a0384064800f16f20a246fb8bdd053a2f8c08481050bce2fb45ed80f717d1000e0038bd7001e2de40bc8003000e2f5c0f58bd9000201341dc40038002002c5ef800d000e2f5c00280e1001e2de40308e3b000600f47208bdd0672010a006c04d011a02da005c00f16f2001c5eb81790002002c006872c80170554005400d8eae001c5eb804d1e9602da005c00501c2003c77d4001800e2f5c00280e1001e2de40308be503e200045f1810517b605cc0058bdf068e065400a8bdc8017001c5eb800f16f200140008be3020a2f6c0b9800d17ca03846568bdd007a0044700807500160fd2008c00f16f232b45ee803d000a001c5eb810517b605cc0848bed03e20384030828d1c062f848098e7716b10006006800f16f2000414e829700be2f7411b8bde80030014070800f16f201840038bd717ca07c40008e611cf61f84396801117be0d1c1394011801a003c5bc8011007a2f74021c237000a032415482828023001c5eb8be503e2003c5bc8061000a038472b8001801a2f940038bd7000a03140078b79009a023c048800100162f845f5804317ba08e46148be700be0044396875702f201ca02fc0050192003c5bc828d052e0a0c5ef4011800a03840078b79009a004404b80751132066a021cbe5001e2de40038bd702f2003c5bc800b000e2f5c0f8800501c20d0402f400d97ca00340218bde80bf053c7078f7e8087010c0468bd9009a00440e340438672001c5eb81f1000a03840078b7900c239847238043000e2f5c002800f16f20134008889917b61f0c80b4043800e2f5c0f8800f16f20ce40218e5517c5012611b83b6808700140078b79000e2f5c19c810516d22f6a00ac0150fc2390439680031d990056002800717ae03840078b79011e002c5f0814f191236bc5f387331d910036003826706b1001e002800f16f2001c0828bdb0312010c5ef800f16f20a640218bdf001a38cc00a83391b862f843718005000e04145ed810917da03240078b79173a3e1411684df04de2fbc05d8ce68087003c5bc8005000e04145ed801506a22f940588be1026a09fc5ce4015800e00140078b79002a2f7c09a86df00850056008804d02d200140038105001e005400687d5000a001c0828bdb02122fb4070800f16f2013422b8bbf1ea60fb45f98beb0b9a3e645f082f500ee07a40a54043802201340b4800d0faa001400380c9001e2de409a8cad0b9a2f7401e8043121e13b45f48fe707d9010e002800f16f2001c09a85cd02122fb4082828d027200560d784e717d100360028007020a2f6c070800f16f20134008872d001a2f7c09a86df002a2fbc26f8de7008635ec6b7805e80870014003810917da04145ed801517de138c5f88589001a2f7c3bb80e1001e2de40c48126802b00140078b79000e00345ef81350dbe1cb40828bdb01c20314061804d031604947648bdd17ce32b411b834f076d0036396800f16f20a640028007020a2f6c070800f16f2062476e4007800e2fa42788bf109ce2fbc0078b7917c600345ef8297000a038408f877b0fe600545f684590b0a121c24583fd16a61a0c5f38beb17e6025c2f0810c802b001c5f484f117e2139c5f78be3001e2de4002810717b6062c0f485870221001e5f1800d17be0bbc0078b79052e001c39687d51c66010c03c8271002a0faa021c0070e5a1f545f1800d17be0bbc0078b79000a0a5c719804d00222fb4085845707ce005413783391c39001e0078b7917c600345ef8297000a03840268011000e39f40b44007801e2de45f1800d17be0a5c00280e10672001c3ec8bf0800f0bbc0078b79052e0014231804303d22f6c44c900704e6001c024878e80870014070800f16f201840e48079010e2fb2006cbe3000a0384061800f16f201840268011001a05a43718351069e2f9417882a100f62fa4021872d20163fc40c48bf117b6118c0768899010f3c3c0009006808701ec5f48be3001a00440268169069e1b8c04385cd0bba010c35e84eb17e1021e6da800f16f20044026816905420d445f282f10672001407080c900c22f3c5ee808717de138c5f8846301da37fc5d5838917c22fac37e900517e5021e0078b79031e057203dc00f16f22f8c008804d001a05a41a88be5000a03242738bef031e0574765400d800a03240b0800d17d213b427a8de70bce0a2a006c16102d62f8c00280e10192003c5bc800d0e5a3dfc5ee82370506017e1468edc801b1f540b0816b001a2fc40078b7917c6001407080c9008617345e7875102522f72021c4630faa0fb2006c0050192003c02684eb09e6010c6f388990516115c8144005800a2fa41fb80a317ca003404a8bed000a2fa40078b79010e017c5ef829701e201ec5eb81f317e213845f789ad1dba0ff4087407b812a2fb403d800517d2017c5ef808701e2003c5bc84e709e2) (ReplayFast.packedGroup 6 0x1ba4353889c807b154456e86c70079062e31c84c2831304f41ed84d4807b00f40a9c5fb02a6182456d41538c1a180c56489eb15a200b455f81530a0a142c553897d17a233ba0a9c88b10a2207c0c5403d95ba2b640a98ac90c0a2b6c01e85f715a100f60168abf1a62192443a8c770e52140c2828aa7007a2a5c051c6390145054e56c818915a2073c0a98aa683c730744be41538c6e00b455f8add0ef22a5c24281e31026210443885910d1a054c6ec41e38d8233b440d41cf95b218dc67681cf0bfe085456d41cf805a2afc28281c98bfe2b6a0c4c6370d822b746768e6f1a6100b60168188838b2b24674893c832b1b0c23f417d8b4a1702016c17d032a271c10681cf19da1afc01685510ac62ad40e284ad154e2a1c619812b017505f60e4897d03c6079c0be8509154e168c2068cc483cf00b40ca81cf19da1afc2a881e70ac607164e381c51569079e01681c912fa078c1b38a730956158c0b28ab5095a2a9c2698f9f027d078e016850309c605f60e4897d06d227ac1b38a73039e2b74016855102fa079c56c41c983c62a9c0168563156a12b40e78ced0391078e11381e283cf213c63b837d0c920d6413e8ad083cb0f3426841e3805a149c0f181cf15ba15440ca8a871e66217c1c18a7283c7149c20d85a283c309ec13e867a839f15ac01641c98d7e15440ca89c7038b2a1c0cdc1b91ca500b60be8ad91c4600b40cd8add0a06071456d872110a61afc6768724838b14b401640738d8601ca016c02d03130dfc56d402d833607140e4897d02fa2b6456e81cf032a2b444d7850903122a9c5648b830059073e0e4819b038a2b74676817d039e33a40f083f70dbe12cc27b41e18d8e25f455385090429073e0be8ad9144618ec35f873d063217e44f541c9844e1e720e2c47d038714642cd41bd95ba2b6456886770c9232120ddc6c319da06de51181b38c761c920d0c47d0b3d066e0cd81a10a5a2b6a0d0c1a10fd629ca0d0c19b06ce14bc4be419b91c6239c629859d0b36089c3f5897d14e6068400286d30335068667f819b86ce2b6a0cac17d1c462b62002c46f000906461be8a87066230f20abc15709a1062e65c8a2282fb182456d817d0a5e25f43068d2082fb12840be859a831314245d08aa682fb12842b4856d02fa1a5c47188e71ba105f63048adb0aa2190c0be85030ad631dc56e417d8c86182456d85510b4615ac0c48add154e31dc284817c8313239c47185a30c122b6c2a885630ad615a46198add03121a5c3218b8b10e21dbc0958ab5041a271c6f08a86831307f46e8417d844e25f20bdc2290b4505e631d8e3c82ef05dc5a48653169905de3238649168d05d65a58b510c8a2d3a01cc0390a9505ce0508d8705d105c6334813282df048419b416d8c82206a0b1c62b0c4a0c3433e415d920a1a1a016c6490059043e0878a4917f1055e2cd8d990b3901f627e811700f9039e1ae835f061e039a0aac2b9061e0a2a0a8c1b91ef5053e24286390e79053602180b8829733e42c58d44828b05846f880771d7a352209cc4c51b2504d63798331109504a62ba84bb0831049e2c28d30824b12d42188fb109ad003e2d8801101e61ee411c8055001d048e79a8fa90715047e2f18f6282271b642b786730e19044643887b710021ab41bc410f8136292464b82df194d043607c80ac820b1bcc40d41038cba330207bc19706b103d636c871081e3301c66882db1995005615f801481df1c9435385c081db04746a340eb856a0d62040c223010103a613d838d1d7502fe30c890706ed02f61f886e309660f6c1ff8ebd1ef2378c6f38034817710146f040b98a423cba05bc5550f2d02d601982cd05a60c3463240b38862085a058c505042902ae73885c28147121434340978c6222da04acab113c6286c65c8ab28123197438740878cc206ca03dc3c918bd01e6351869f08fd01de02c8051035501d6228844d076a10da039c12f08fd019e0188021027d018e09789c080c302640368311161d017e4ce8994809b02642398b6a8093125422840438d661aec1ae402d8c6e169c343802d0b8100f62598faa806f19040508d68802b18bc7134013857e3e6a008c4310c55003e05480c901fa3724167400d8de21b0c754400b8d721ac41ad400782e205f40c78b86800b0c4c5b940038cee19f423a862a8003000c19c800d17be001c5eb8001000a002c6568bdd20862f841938e028017003c005800100220012001c00f00160004002800300232f8c08582f300cd000e0068bdf0002001c5eb8005018a030c0078b79009a04d40098be500062f8482182f917ba2fcc6568237054a17b41a580108007004c5f2800d17be000c0038bd7001e2de40058bdb02e60014070804d047e0ee45ec8dc7006e00f45ee82a504b5004e002810917da00345ef8003000e2f5c0078b7900162f6c0b98001017e02ec07082ff11922fcc03a872d00262e52006c001009a0bec5f280b7000e2f5c0028003001e2de40058bdb02e603843494003801e2de40c88001001e2de40018be505e20bfc5f1815717e5000e00080bf001e2de400680032079002e00080bf000a003c5bc810517c60bbc1788bdf17ca002c006829d00062f72005c001000a04145f182f117ca0bb45f082f317e60bbc5ef80bf0176003c5bc800b000a003c5bc800717ae0384107400b8ece1cb2000c00717ae))) (q (q (ReplayFast.packedGroup 6 0x209a0a0c6b31dce0de419e4041815e010402a80f2802310c400886290b661e0206bc43106c2152a06ac6f50d4e227444540d38d7a01be00c82b0804b19a444b40238de2365200cc06f0032147c36b860f1269006600c802300de04fc012806f10fd009601283a3127d01b62b2870c80d71a7c354872a80d336342e2402591de009444f806d00d601a40118019057218343038601049623a446c88df10da1b2441188570dd2140c037887f027e001a037c3e100de0f6c06a4027838a3332012c025004e035c4a340c5853e0a6468b4027804a096c1de80230032050406280d30456009a1dec06d00d607c41eb425b804a0a3412d806f1269096e146893901ab01ac2908f50804f24fc43f402581aa0ef400c8027004604fc012828d04b601b403580690c060fac1f68891188a2e3443d8c6087db0e8c60b43eb851a22a21f4c40d0e7d0c86284812f0641035614680d5018a0cbc1dec3bd051a0064012825a877b0ef414c893287cf14b436b43e18a5e01ac03482270359009e113802687b7144c5bd4027982e3a74013406f81ae01bc0358521128632ea013c52f0942009a0c8c63d0321009e301802687af01bc03585211e090ef6034893305220eee14a8bb0877318bc3228686876f16cc3348d3e87672e2435b8418875f1b0469943ab866229b2091c1231e6a02921d4c505143108fe3d0823e8713028400043878e1a0e6a1bcc54108e63b9a1b9c6470d350d5e37184fd18021aec1ab435f8a4a13621abc4bd1e190d5613684d4823b047464743538b4607f42cd42af8b620abc0b140058e221674002859a86a3323c7f185ca869f1bb43798b028697110421d8616869337245228418868f27c41278a28868b12ec27d42d7800231cc16b8c7885c331b463a868318e105de48f800082eb05dc0ba403f85c200fc78a43218792359403d4057889a015c225431f863e2c4c3208a58863f18fc31e8a40863b14a43a943098e521a2a182c6370a710c06108850709950bfe37886f314fd0bee360863702090be636087ec85ef080c0e542f5895a06e4379800d08fe161c05d42f383361a8c10a42b3890a1a3208dc52102c206a479982b3010a00bc25f811b01723b52178c505174909866d3826085df058427242ed83f63ea2171caaf0a0a2a7a169cebd006a16e444342cf965618cc58442c993a614144e842c78ada3faa162c3f7046d0b0e2078f32856f18bc01642b597022ab2159c16103523ccc027c04f028d0abe3368132855706346f042a9837212b4153c53d1ef50a96021830f03e10a760678ebd0dc638147f6429789661342149c981139604bc555428b8c6e2a62141cb070c5e2c2213ec509160909e659f8507165d003e1ea800e84eb12ec2ba8c930db622c2139c1b1108d09c6060875c84df15f44d3426d827604f401a42698c7a37ca002c107000902e636f80b8847f18d4171423d8d9217520c4c5290311024e0498f02846f145c7d142338db62c7a118c4b31f3d08be36483e0843712ec71b42178dde357a107c6ed1d1d07fe3778e9a83ef0e4c72d41f580b2377202dc13f0286016c39f41f3843e0e920f8c6b31961078e24a8e4e83770c3c14441918792141438b41538e52028a0a8ccf1042900f61e0871e805b00b455f815315b205445538779152e18e424281bb15b600f467886430d7e244c56c40b78db61c446bf84f7072635b201ec0b7005a2afc0dd8adb0a1625f40a88aa70966140c0c88a73198200f46c7419182a22a9c05b8503096600b455f81bb15b61afc0a98ad90ef22a5c2428639032233b456e803d1afe2b440e4c649122506460a88aa703762b6c4e386bf0ef22a5c0a98ad90c7233c47ec80a503222ad20ddc6eb016d054605b802d157e141428381e2829b0e0c69d40b7938e00b455f815315b202dc56e86db19e206ec55386c3029a2a5c31c848518322124446881310a21ed4108858d12fa154460e815115b62ad44458ad10a4232520a6c1bb154e02dc56e86db005a2afc0a981c910a205342a887eb0e1a1c445398a8707262d5456d8c1d12fa08442658ab501ca17fc33d414d8392214440980b715ba1b6c0168abf1bca25f460e8adb0dd2222c3658ad114e60e440b0814c839306ec5538cf102a62b647118c1882a31fac3888a73150e0df40a841bb8ef202dc56e8cf10db600b455f815315b22a5c24281bb102621042c681c58aa21c340dec643014506ee56c8a970c72206c0e286bf0c0a2b6a05bc15315b202dc3248ad10dbe07d455a84bb039207cc56d81bd03e206ea0e4c15315b202dc32481c915a107d60a98ad9016e1924568802d157e15540e4815315b202dc3248ad10c9e19440168abf11c223940f98adb037a06ec2c6858f109e316c29083f70fbe0fb46b941f382a62b6469680b683931be401e81c8836f1afc68440b782a602dc60e81b715b507c629083d6836f1b1c35f86ed15b21ba442981b6816f00b455f815315b225f40dd8813102e20443948d7d037a2b6c0518a97016e1b3469540b78ede00b455f82110dda02dc37f8ab50aa21d740d881c503b204ac0978657154d06f640a88530e4106ee0168abf12fa084437c815315b2164c2428a970ef22a9c0a1812f037a2b6c36386e910a606ea0dec1530bfe147c0de41ef8cc633020f5c6c90c7e0852022c5790089078e0f18ada83cf19240ae41cf842a) (ReplayFast.packedGroup 6 0x9d206bc56506c2035c2bf469186621b3c36086f70e0614e43df8551095635d47bd468f8c7a18fc51c468b8dda1bc459a43b38aa2190c1d946358c6a298431b8a588d0f18fc31b8a4e8d071a0c5928b22885f0cfc3b240b58b6e02d42174683966234745964225844a06b233fc6ed1c9119d631b863d162d19ce31580990c4919b603580788cd7169c3314667978a021c03746638d823572330cebf0c49196636d866f1ce5195e37886f315f5195637886f315f1170e37685c28ca70b340014651864618720f3c6cd03cd10be217862a8a0f26845938507167109e613c89a48827104c228464f8c9e18ec31c86371475193e3278a570c822c42327c63d0c7e28fa31ac63b0c7e2d12280c50109f518ce50289fb141a257c5048301136518b636580b08c47188c14f82991a2918a65b8829903a9188e5db82911781188606e80cb065d058e48a8162887f10fc6408c7e88bb16cc708425b88ba096a30fcf690865047e701811f11a9187622783a4861b0a445e14099861a0b32037c6270c520264037438b84520e2a25bc4b706860cfc65944b78f0634d2227c0c901b208aa1e9c2a1053e0a6468642f58d860bd219ec64702b908fe183867a836718dc361824f036608fc03940fd98760f7c25b844f00aa02a406580fd086e372a036c50d0dba1594036803908ea10d419e8031038d08d61e982348c331b2436385be80f301e410a41398d7e04e410a461795e22bb2077c85110a6207c07741358fee04d22fac5511be90a5e28b82968be30f8c20f45ef92e614144bb45bb85763e6a0dac1b506f515fe35987108adb16ec6ac44418afe110211ac4950962112c800823489831b6c26041918a0a0642271c62f1ec10b1e163856c84df1b6c13741b5811a06d20cdc6f303350b6637782d881df1b0407740bb8de602ea055c63f015501e634c807886570c4419544738c5e20ca10dc6b70435025e377809685fb0bf462e436d85220db20a4c4e3086a036c0a4847287df0fbc2cf45e58db20fdc25d85e48bdb0d9453a457d814a15f420245eb8a5e1c6a2f4c2271d39179e4f2850513c117162e285050a16261a2f2c57514861d722acc52f0ab11786536850514d1177e37986ef15cd11b631789fe870f11b4237838686e306141b8825289a72b042828aa884db06bc08b81ac83cb14a4269852903ca09b22eecabb0a0a2a8a2edc6cb0d922bca2ecc123094a088c1968083021507566278cd303aa32fa2eacfa9071602922e7c6f30dde27e2176c52105da3bc22e6c6cb1b4517164c4850915d5170e3778ea70a0a2cf22dfcb290a0a2cea27acda1154913be27784f48b2b11d402b45938412081427c4511844214422c7c58f146218c4519458f8c6a18fc57a458d8a12273a2c3c5290e7d160e2b181568b0306e41bd457b9d2a29d22b6c56d02ad15e64ed836712a9159e0fe80de8ac3050c000455f830a15ac475840489931aa426442cf91aa0954337843285070a0c31c82ce8abb1ae40734397872e199c488455b933e2c8428589968aab096412b80348a830de42a0454b844e06ba2a4c0d9018e0cba2a2c6c914b5150613687708a23159c2cf42c789661444163453d8412160229bcbff171e189a296c5211f91143e5268505146d143636e83990ae21c4227ec50309563a6227ac99b0a0a264a279c2271d45121e379848689d31afc28d447388e6321a273c4dd027d091e123862889cb149c38d44e3896a3ec2239c473096a31ec2a6420b82ce082a270c97906d2279a249c493094a037a26fcdb7005913767ce84d2893b12d424e44db8ae205ee1de817b01bd046608c81cc89af1fac23d8cc0899718fc51244c58de6382a261c519010a089c79944c18ad6001225ec5631b3905ce320817289730c9c1d24159866a056224fc6750ce6037a24ece0d1ca1122e31c8e7489131bb43fc44878dde2bfa23fcb331fc511c61c780de8007000c313411187063c6c2aa81b90221055e259815688d70f04233c511052d055e619851102ad04d6256813488c70e0c6be87b5107615447bd81b1190d11860dc88490f6a211a22ec66b0cda037a048c09107260e5432e845b073a109a22dc32d1ba9011636e87eb008a15ec1eb840880d30f0403444598db615d43884457864e0c8c06f44558722330403283a488a70e94338866f0446037a223ca5f0e1d0016002870c8887121448944418afa037a21dc391001210121abc5710cf61c4a0b8c43102e108ce1968356824708cc091435787ae0e2c74f401980320d5a002c01900090d5600c835485a7006416941f5803207d2136c01904d90a7600c829c828b00640a240bd803202f2026c019009903b600c80ec810f006404341238032048a032c01900c910a600c8fec884f00644a6441d80322502204c0191ecd101e00c8f42880b006479a440180323cea1e1c01907850e2e00c838a87f7006479c43f58032201a1f7c01909390fb600c8ebc87d7006473243e1803233620cfc019033d0f6e00c8f08837f00640df4137803204da1ebc0191ba1037e00c80de877b00646c04035803200d21bcc01909710d862b28418867b15947b584c10a9502ce32e843101662e2412386b106160242158c0190db2044c7a141918792064435086a30d5e317a134c26918a9096e2d98f12838b0714604423f90421aac2e14135826a16fc62641c5847e)) (q (ReplayFast.packedGroup 6 0x47c0ac83910c06000c67686bf04ca058a0acc15907b20bf42818ee109a105662fb806d0006047c0e9815907390cd6223823f0c39074e30381d284e31a0c32486450a01074e03682fd03a6000c30186e50ab6170c35f850f12c621241388f2310620c64284874485fb17dc19a806d0006047c17e839d9982135c301823f0c3a19ea17ec607066a000c17e419f882a172a0acccc10dba180c52f80cf0622002c1ad81590b960ccc0cf43358bee074e30381d2851f051c0d741d383a6047a132c851147a206a0e9cebb02c237ac2538eff050a0cd42e580cf033d01b65d0811f000601b40e98391076a180c1be8607147a33b435f86e71e46352c40d850910e225fc3aa802c83a712c42fb8003023e180c132839d03a50a0e141850912fe18bc31c898e83a7047c001806d0c06140c13281d3062a181c6768a3d04e33c8c6a5850912fe11140164265823e230c303806d1fbe000c3018a3d0d7e33b47918d4b10921424418897f0e8a1d1c0168319088901b625885190006047c036839119da180c51e81b7042a1b242fb8ad680db01b4001811f03a6180c51e86070bee188411f8cc10bd9074e11385f70e3609c4207876b0a9501b6036811f03a60e443f585970749074e301800300da14bc303853680db000c08f81d30c0617dc1c88fdf028601b466086dd0df20ce422386af0402032418880ad1842320c6398c7918ce31f462b8c6b051e376a0e9c0030a8a33b41328603147a17dc3958c2103a515163018fdf0c0e000c29bca3d0bd90ed6113811a82933ecc397873f076a0522222c6470e050fd611b81d51ac23eca1a8ceb906a10e7636e8cc1060e111a17ecd530bd909c62e58f6f0015075625985170dc6058472e40f781ee0ae20e9c1b70a8a08520e6c5750fd505fe3d18eeb06b5000e07983d9000503de07b83a48007181c00141638e42222c56b40419e4614242f740038b6203cc7ed811f00063bd430185f707ba0f3c1f6839d0dc616b41ad87eb04e1000e3a6811f088a0fd430180f30bee0ff4206841507ba0f3c7ed85b107da010437186bd00060e4416787631d65000e59981cd1fc61b8c37286bf0c322bf40b180dd00061d8c1ad8de306fa0e7c2a7855b12c618a45b881d303aa18ec319817f05fa1fe21fac0f307ba3f6c08f83cf07da17dc30185b10a6e18841fa8163073a1b0a1facfdb07e914de07983dd1fb6047c1e783ed0b621cec1cf85370d8716b43f54537823e03cc2d886030bee0f747ed83cf07da1cec1cf874d0a6e11140b18deb1b6514de29b8d410d851d3607983dd1fb6047c1e783f58b620fd239dc0f30c06047c3b783a50722352c18981b68bdb06dc6a54445823e03cc2d88fdb07ba0f3c222841107da0e7c2d6c6e3186e16b2208c4111f0d138e4f280b113c111b637886f315c90b460fb82d0888b103466743138e9a28943208a98823f0c4c2368a6908da181c4ed8603023e11b430381d706d200b44b684450a0a1d9c0718a7909c617dc538444586d225b42228cf10ea2038c3a942e78e760b9a236c3130c0e0d944f08603023e075c016846d19e227541b2836712aa1b2c35f80b10dee1d9c3df80e313e2004c4ee44cf81422872222c62f0c722ba208fc607023e075e2f689ec823f181c18980f303ae047c4ed8a6706d225b43b88a6d090a103420a862283af0f04365836513c215e44d489df0c721dc43b38505090a1ba442888590fd21fdc40c8445099e075c77c4771844e1dbe20a8411035e1dae1368fe28eaf041453e44738eae0bfa189c60709620f6430180f30bee1d9c23989db06260da42c3896c88e70d944ef89ed005a27a42bc84850c8a16ac2c38473084a278a189ca6d14ea299c538802d062629aa3b3cd2513c91d861b28a128ebf0d94533438b84420e2a3aec6970b460d4c043c229010d12c61ec8ee109611d6e0168aa9158229d4377862c8eb3154423e859a800b1b6c2b5800900091d5e281889b09811d4e35f821510361b143658a67004e29b23a8cced19ea08523a6c6390c76285a0cec3a5033a24aa122c2451f022e741d2472d843e1cb23a5c43b07491cb6111872c8e9312fc36d8eaf1ab111be23780568993132440d474792ce138c4b445018a12268a138cbff0005024e138850080eb024c03a474592b6254c4ac895d002a255a3a0c63d0c7e275a39dc29b05c91cde4ec864113f91cd67428ddf1e651cb67ed87228e57043465585a28e4f1c2c35645738a2e15ca391c6710cde037a38ec3311f81009e4098841004d0c4e2d583128e2f0d94515458d87263d022a7c94b0a161632189c645084a1214239426f8db612ec2ba8fd90e220c4c33d826f08ea153a30ac1b906f61854109470990b2206477c47038d7e211237fc3bd0b451bee1e488be81fb1bec07e46fd8de627da37acde103be02844c5435781b2036c1ca835689f713ec520863914c11bae0fb87848dab1bc4379898c87332d0c3188d048417037c220839904151b4e73c87248c3f187c33046c38ca603740b1462b8c56189433887848adb12fc2b646bb8de61bbc58046af9b22099438746ad8b3e105c2ce420183960804101871089f7190431d8b1681db00d4076811709f51aa63218fd485970b2c06f45818662160234dc0870c4d1a662d286728d2b169c2e946938c9e206a343c63f146915fe31b86870c7e141452343618a26) (q (ReplayFast.packedGroup 6 0x1834300822f8a6e1afc11783e90fd633042a88643081e054c28d818b042225c20a9c6bf0de61a7c54481530dd1062e35f821503161b24569440f8d7e27244e2815311150fa635f85cd0dd2085442888590de6206423f89bb12de084477c8a88845f2a445608abd045e1bcc5404321937e06444de427d952227045508abd12ee169c190416392f2142c55d403f807e058c0018ace82c7000c01f8a930c0218343768005000600fc35f864f1036210455d80ef95962b1c2428e18807f180401f8a9d01de133413e860d007e103c28181630d7e2b8456b84b303120bf62428a29015e0bf430e86f116be0fa455c44cd807e0014562427d807e00140778ac50a16260a01fc60d01de058c001864f0d8e1bb435f88491052165c285803f153225c413e83150e0619243008a9484fb021430082b904fa2a5201fc5970a16000c32786bf0dda206c42084cd007e28942428e190c02288201fc0030c9e1afc376881b10821c944108849105200fc18a82b30c52180456946298dda1afc30ec72510422e0c5fe403f8006193c30e80850c020ae413387630d8e1bb435f803f08cb12145c1871e807f0214001864f051a2b4c2d38bfd047a174c2598465007e06240578b7e8c3b27242428e190bdb18044e244cd8a1625fc2428e190999165e00286bf0006193c37688610ee6212441486c71522270450e8ac10142122c4bb8597062a1c0c32485a18c022af22cbc0850c020ae413e8abc891706340c381de81df058c0028597158a2a744e6863d0b422b84245820d0422260c2f686f10d3e2ae437480ef0c330f042c345ed8c7a08541778cf489171afc2458ef90d3e353a2d0cd1b042a1b242fe8ad68b2f14dc0db41638006165c0b180050bb9165e0b1860d0006193c2b5c1b7159d09a61e4806c82c71834002816302da09a437683d900061afc349882b10820ba418a8fd50abb1924258c60109e90ba604286c70c020ae427a827d84ce169c32485d284d3000c32781b682db2b1455681911539058e002800302c605b455d85dd159e2b2c4bc8a9313860844384872082db000c2ae8163800a000c35f85fd04d2177456781630dda05b442842698bfa001429b81a902c618642f7827d0a1609a20d4c6bf10a212c43ab40058352089c00282e90587139429382c308cd0ba60d483b5000906a60028003035215ac461864f09c203b46a586ed0d7e165c4bf896112aa25c44a486f70632093c05087a105d1165e79185090bd915ae00288c30352000c327800501da15ac5518979159e14240db456b800a000c07681a90abb193c19d8aad13062a741e4850900d90cee35f86ed036e21843b9833b12e225cc37d84cd8c0225ea19dc509031a061c50c8a8f1b7626fa0d4c00511860014001860d01da06a2163ca930c82287a0d4c4e10a6e352c37686bf1e4617b42848725104217ec0bdc95512f632e44b040ed8a4a1b8c23382c7046214d41e6813f005e00a408b80ed053a15a40bd40058ad611e400280031b8a1574002856b0006038c0eb8fcb0b063ad41e486370a3a089c35f86ed036e2184392833b0ff6208462f8dab0d5619e4266812b035206bc69c8e850ee230322c1c75f13bd15ae002855a8983140c26040058c0200142ae80030dca18421d7c6ed1a350cee28182270433158c2ce40058aba000c002833b08f2055e10c85030c9e3554376856b02ae25fa0bec72f0e7e016c1e0817d1d71055e3768df90d7e3a44233858302ae0b1c118856902560f042a8813f10be00a41be817b06460e9410686f7075e1dd44a789670dea26622b5c6bf06ce06340c389b9142635ac533433b800a1574001833b08f3089c20884668677193c0db815584323552002c55d0006193c23c850302aa37e4002854b12e61b9c35f8d550dda206c3928871104225fc4bd8d110b4e2ff437d8139067626122a5c3670a1229a223cc55d0006055428c864f0b2e18742d08221045215ac0c28253087611e42a545a18ad6168230ec491094610ec0c24155844e021429781548b2f06dc6aa454b9cd234f43a48168873f0e7c38941558a9609b40d681471fc6007c00d8d77040e13c420f83bd064605547ef4579864e0c8c00480de87c300cc018802107c10e9e11383a687170ca4004838b074f0e9c1d2455d8c1a13cc2adc57906d2340a2a7c713074a166434b43a78cca1c2c004843b08020e9a2a2c6f308c10e063608e08817b02f411b409187020242157c0dd055d0cae065832a8a6f18f431f8a168a1f088c1d245018db639ca0a9c85110ae054c23f44c9966e2d040518b0c89631afc428847f03222a441e480ee87b30f6454c447f820a29ea145c63d0515112650e8a1703222862221c6f30885111e18c8172888b06e438e440f8c7a18dc58c4269954209a44bb43d99582064455442698a1209a2073c4b30dc6058411b818901ce0fc41f643a987461d721cec319056505b650f816d15250bf64e680a115390b7665c871685073f1c12783a884e31d0439b41d39fba24220d5c4a11f9d05663718165097e397208fc4b30a2e0b72036c6bf00da2144374869f089101b63fb84c880bf149437f40038bee2e84303800303a6047c0ac8391035601b402f86030ab609c430c8ced06fa1afc14187f91a9506ae30381ab023e1b8c0b085cb04cb1adc2ae41ab823e074c2818161082a171c23f81aa83a7) (ReplayFast.packedGroup 6 0xc5498abb1596121432784e10d7e1bcc08289131082190c6608acf036e03bc16285dc808b001400180a3009a00fc0228a931386287c050864109c21afc54186f30dee1e8417382bb057e00b40818c2f159e06dc28180e70bb901160268003007e028c2708005141627f4022864f141e121437e86bf122602ac3218cc11421011601f8003009a22ac05184e1000a09c405e86ed0de228440228a06817b22ac0558a1107223304204810303de175475d8deb065502ae50586f90d8e02c450182c50179028e026803f00063712026c0050d7e01340bd853701460da409381e1103621040558a9112e22a640c581b714a22a7414d86a91981062e28282c5151d02ae01f800502f614dc0518127009a07841b480030d7e062c05541e18dda1bcc377802d1f5a2a320cec6f312dd062e35f881b1082062c16283d9073a11220c5c961073a25fa055c9c115823f1c50e8319014202ac3538172814700fc4ef8005007e01340bd8537024e279435f818b13e2330432186690b9e206c42080a313d9062e0c881b70a16255416289e082f700fc002804d0006049c0eb85830c7a1d9c0bd83651f1a1d8460f8841073905ee0bd86f313b905ee0eb818b1d6a1b643b38191090a18f435f881b1226009c321850302f60be41e08cc51f95062e3b384850c7a1afc37681b71226140c321864702f706442ad8fcb005a12cc1fb8c4108ba16cc6ab815b04820cda093c5fb009902be4388841024e386204ac5a7104220b434e8768809b00fc0028003012a02bc66086430dca1afc29b804d0316142c3088cc1072219741cb8cf10e4a208407b817a831714dc66086430722062c081867101ee08ba0c5c02d19e2025c10a86c91f49013629b8fc7009a279455e8a1d1522270440e86c90b4e02844148def015502be3728095000a00fc3b3855b0006160c0c88fcb0966062405786110012176204ac03f00061b9404a8610817b05841f2823709660fc41f98189053a03dc662853d128a02f207bcebb1bd60a1206ac1b7068e294204ac0d5007e001404a80f70dce0ebc07b85030a6e1afc39288210316039e11b84b302c2039c1f8818907ea03341c7842881cf1b8c0b080e704ca2f120c5c53709ea112465c84e281ef14dc07b81b71c69025601f80950dda3ad20a9c9e906ca29c204ac03f0012001429b87670d7e1c944108af701ee141428180d50006160c7e58095096606240578153065a0c9465b8eb5033a3e140c5869b0c4e057c3218a53038f154433f419d80121ac435a84b310921ed466281e50782092445c82bb15ae29c47cd8a8482a706742598153031716942db85b90b820f041aa4095909220c43928821029200b404a85a9084a0f2c2a18d711f49054e0c58152833b088c04184a50215062e32f818b01be0af410f8593035a0ffc662418b81b20c2c34d41538cbe06240f9819d074a3de411181e50596199a07bc1b71a36085206ac03f000a000c35f8d4b0a6e1bb40db872510420134285817a809b3f1c3b48abc807f1804002800301aa00fc0a9818b0c1a01340e68654809b000c3278cc10c86135c3f583910d7e1c9440d882d10821324364804d062a0c9c1918689126e1102026c64301ee0e94133827b0ec6078411185d3009a3df20c5c00301aa00140a9803f03161834327828d0d7e2aec2ee8a931386287c5638a6f15960284242808509660bb47bc8189038e2a0c1b080af0de60cc4558884912261cf40dc87b50c8a0c6c602878906f5062e00180d50bb6183432782150de62a0a0a9c005000603540b1803f04fa330432187eb0aa2001400180d505f6193c55d8a9302a6062a17dc03f0fd615441c88005000603541948103074a2954243820d09d22aea13ec0d5000637e20f5c5510049035630081eb000600fc06a827d0a0a1834327850307560e443f58cc10c860bec46580e902c2020422042fb8d7e0ec440d86f305f50ec6415884101462b4c36485a70ba6099c75d43ab800a07ac001803f01aa09f404285050c1a193c0da8a17152a232c54c8a8f03fe1b6c7bc82ed096600b40c4865901a615e419b8241057106d635f81b5142611244da8a15144a1bcc36d8361090a212450d89130f6a06e432183b11ef506d628286bf05f61bcc0da84f5138a119456941b58d7e1bcc45c8b830d7e1bcc39288210ed2093445c83c5009621243da84c5108214141ec83210bc2233405182b30662192c32682d5063606d217dca8514fa0d8417f861c84fb07ac001860d01aa00fc00282698c9e140c35f8ac1143a2af454889c10d92169c05082691982190c54086f305f622e4489882b010a0f0423e85f10ba109a636489c10a061afc54086f307561bec43088b90a722a843b983c10956161c26a8aaf025606e40ee41eb8006183432780d5007e001435f81eb1982190c134850b12fe25c4221896e84d3000c002803f01aa18340f586dd072219443f58977143a09f446b844109660c9c25c8f85031e043407f8b7e83d7193c0d4ce290a16141435f897f12da25c44b98961090a25ec2d3894912de0d84379833112ea212439e866303721ed416a837a81ab180406a83e9007e0014001860d0c9e1afc0d4869f0d8a1b2440d8a95004e2b4a0d4c64f0dd208540e783c10c9e06a42c382fe81ab001434783e91522168450e826903d62a8437880d50c322aba1f4c03f000a))))) (q (q (q (ReplayFast.packedGroup 6 0x18dc11983310de61b2c36081290cb200240ab85790dee1efc0598505153e06e47bd837d08a60292059c6c104661bcc37b87bf008a04a4550817b155e0aec2568fbb0a7213d2055c0d70c1a039a048cd55155a14142f48ac480e7011c365804500e602440c586e910a2207c081812502a1024602386cb0b7a024467884df0429024602280ab0012011c1b280910166197435882ff08b61894467842d03ee101406f8ea503fa0e940f583290c7e2752055c0470d96015c68d80ab042901ce0238073005a18c467886cb0429035e0f282490ab501ce02386cb01ae01cc37488591032214402286c10316040c0e7810508620f045408dc902da1ee2039c04700e61b2c02280b305fe085436586c10c7e1ba450c8a15143604d442840d7808a01cc47e8127008e035c17f86cb03a101ce0238057151a1bcc55686cb00e62b1405880ab8c7e28a2039c04500ae17a46aa4047808a1de402385e100e603bc055819108da1b0410a87cf0d42208c2e083c1052d07ae04886c5042903be023819108da02ac07781eb14a2085435086a30d4a11b43608861100a1bdc3df802d1372230445e8a6514d229ac53a8a6d0c2a066c16c821712261c0c2ab82c10536374a0f5c191015611b410a85fb0b9903be0778191015611b436082150d4626e453285cd14d607ac0cd419181de01cc290827482ab1bcc53240ef80ae29e2039c047008a01cc3bc85c480e702ac022877900e611b4107407380ae355407785df14e618c410a86a30d9201cc2f2897a81df015c6aa81290089011e022805701de011c2f482350a9622140c8404780ae011402385e902a9011e0778a730c62011c23680450bd2083a124c2270936304c6c18f3f0ade0f5c1d383c2841f0854351896d00e726e40398a6883cb126c1c58d8a83c323f42f4819189823552077c0450bd2011447e805703223552023c057008e011407785e9008903be6aa8565113623ac158812304dd02f63bc804480af01143bc8056815718fc5094057815602f402b80e79f9614143b3405780ae02ac05e872110a21bb407383651c162752073c8591032214440087f70dda382c07340ab815602f60f0854b01de18342f085ef017a134a077c1e10a960794022860d005a03bc10785e912c102f637686c10c6e206c438882b04920c54174824b017a12c2124c6ed0aba1c0a0f2c1e50c1a078402b86c10afe17840ab82330a8a0b8a119ca810a0a29f20f0c60d03c108be0dc8b0a83cb002402b80450d82021c0f0854b03ca062c2f4896f129215144ba41e583c2152c02285e912d9078636386ed03a3062c10a40878652126c34b875d0c86021c2818e21107906a614a876481df17a42bd40ab808a17a42ad405780ae01140e880ab031603bc0d481e5036d06a6016818b0d821d6c323820f1f7e2852077c0570316011421881a9008a10c402b818b0d8e1bb436081b70dee206c3df84d303c202c40578a7d09ea03bc7df41e1950209cc76940ab808a078405581e58a061d3a055c057015606da0f0c057015617840db41d180ae01140c581b70a06054e2b18802808f011c02240ab8c6e1a1a02bc0450c1a156c05586c100ae054c1b28d2313aa10f401641538b7a163c37687670d8e02c402282150a061d3c53440578936015c113871b0c86167c2818fd08157011437684311f2e183405583651a46054c4ea83830c7e1a42055c0450c1a10c47cb80ab0ece1b1c37686c1142618fc0588da9008a049457782dd13e906d641e83b3109d06a67d981250a06359a0c8c6590abd062e31b84ca824b12d421881250a8e0f0401786990b810626012858d0226136a0bdc9c114da2a042c08aae82db0d2474586b7003e19ca0abc9b5137626e44df89c10c7e1bcc31641278936049c6138221074208ca093cd83093619746138f3f0ade116c19280de82071b0417f881a80af126c2888c1308b61a5c02b842b07ad03be321813281cf26dc5178a2b145a14141788b0b03a21cc2055c49b086211346e4805701f21042022c5bd0089021e1108086814716343c28fba808b011405180ab14ce0d9c4b88583152a2a4446580050496039c3b48823103e215c306888b153214140578a8f153a1b6c2598da703c9039e306828a8147028c02280ab8c02160a051c537008a299c002824b152a1da440e8d7d01462a641b380bd12e2038c54e40a38c1a160a022c0a3008a02ac00280e70ab61d9c75a81911f961b6c259818904c1039e05580e70c7a0014125860d14a2040c300863d01dd040e30081a881df06d413440e78c7a001412586bf158a05b46aa8a510a0612cc0c4863d1ca21b7c56b860d05fa2b82055c00504ba18f430680e7015600141258a510c02038c0ab40ab800a03bc125863d14a211cc6d583c9015503be31e80050496169c52884730cc5039e306800504962b846aa8d791452028407384e508fa11ac3d940e784962ab477983c916ba36b205ec42f1a21028e05e86ed0c7a00141258a511b56198c1e485a71706028c27a40bd8dda18f4002824b1b56198c1e083c90b4e119c055caa5014718047e54045800a092c0268045139a26e41b3894901460d944d48005112a02147bc86db096606246d3833701a5028e19080e313810136731802c808b26e41b289a90c7a17b43768005049619aa01fc2771bc500160268003007e028c00280451506) (ReplayFast.packedGroup 6 0x3e4083860f0526195c04e80a78dc602d4053844d08520fb40b284eb077e0d6a069c02b007e006c30780d2813b19d404e40d38d160a4c05ec5bd0c6a027655586c1158621843fd8ab719d62e92021c0cb085a11bc123402b8c1e1834015803f00361de435d80430c020274059c6dd19820e4426b8334813b16f41cc86c102ea206c424884110e220c404e837d0e0a2d3c5a88b4b163616a417c834b0771027628984b30166059c7f5809d06b102ce28984b302b2139c74840438a260522019ca63169e2d440ff8b4a80571de401f802b01660e3c01983291eca07e402183591dfe09dc3b1866107c2187a019c601006633043f58c9b013b07f404e403381b6036433e8247086600cc2db8652816700ac044839109661b8c28981591cba0d3426e80d2813b0ab47b2402b81121b8c1c8801b069e00fc2de802b0d821c94410851302f9022628984b3198a13741e6842902ca0b4a01fc60f007e006c479403f898600fa043c42106e500fe04f803f010302140748f2505de148410f8223024a056406f8fe307e6350c09b841e80e71b0454d8a8b0de61bea036c6ed0391018e2428a9a807f018c09e813b007d018e306831d00c6006c294872f0cae180433a84d900cf0f0401440638a561b5a01fc03f046e0fc401a405b8d821f3c411876915a900ae327860b063d00a636088b915a9006e02d80290b7a006c015826311fa0012014c05b005222d431f806700e606dc47d81cd1102234446b8895118e0c04469402980b6006c01585bd0052097c04085bd00b600a445a863f1856018c036810f0a062942036c8b50c7e23ec04481b680c700a402d80cd128a145c08781d48053019c02d801b0052018a033c05b0b7a006c01580bc80c7051c792405b80da018c31f806900c618fc02d85bd118628a40c58537010e137a031c05b00da1b042de806300ce140c373809d04ba01a479180050a12230c24a88a71cd6352c2cd835304521bb42a8856901be198c33f85a50b4e190c05582811eb9027603380630d820274059818d030e14244df8a9f017629f2059c05b00ce140c031806d013a230c14686c106720dac4a48975130625cc3d684ad067636d424a88a70b360d4c11485510ad2037c42f800d03360bac0f68384813b019c02d850300f3158c25e84030b35019e031805b00da230c033406380b601b42de80d680b701b402d863f013a01a202dc06d00b601cc02d806d016603ac0728aa11502018c379807881d725dc072c1cd01c902ce02d806d00e6016c0368067836e0ad43368aac80b701b4059839100b6140c259853509ba019c09f81170851016e05987eb0aa2016c36082ff01ca270455782f31501039636e82ff04021fac2a884d70722330436084810a36294410a872508fa083412586a110420e9400285c1060e0f0422880fb041502ce03686c10166039456289c112ee1bb443087730ef2122c2678a9081cb1b042de850b033a1c943bc8821000a092c12e86010ed225ea059ca51049602ca03ac97706d22792034c96106d2275202dc4b500d2140c26e872f00da16f402d802f04c61d3c00240698ef201b42de80050496127470686c504c600bc09f80690e2901b62de807500da0974040c5e9000901b603a85bd00da17a4279864e80db01d40368503044e167438d816101d23ccc78f80ea80eb16f4040825d000a03bc03a818b01aa1b8c0b0811b092e087c11180f707e603942968d4300863a1c1d0869681ef0f5c06f8697071a0c4475d40d5872207bc1cb80f680eb020407785bd0d8201d428186e301aa043c57e87cf1046179c08d8283043e088c7318769005a13d41fb825a821f058466083911bd63aec0218f471f4103560b086e30a0616f412e80050d8212ec1a28fa10aa20f8c06a86ed10be1f3c1be882f1d76099c11e80b909e9035628184bb1f420f8c0b086e3068a15dc07281cd0d82046c05c82230b7e10741c684a71d7608741338f6d047a170c7af4075810216f412e800501aa33041c884d7039a37ac75d8fa9171e127c334822308aa01d41d2410380b2098a04fc0e902050206040809d8c1a062a040c0ef00da140c04e86f9024e1b8c0b080e901023c941778085043e39740ac80df023a3f8c1f9800507d6107a04ec1270a061b040b080e90102027422087ea813b03a401f82cd02c21b8c281828d02d61b9419c82ef14962bf416480851e4a083410f886102561cd472e877303be010c08e81d9013e02741d08b7f1b8e043a093c503024b058407484bb1f423fa404082ef08ee159a036c1b701de0a340b5833901d201b4081c3910fd6110411184b880db294455688f911ea28a41b589cd151a01b4128824d0f5e1bcc1e38719025a01e2077c5bd00ed039e24a844b0092108404d80230bea077a06bc231186604fc01780bd84c602ca01fc333007d01de3bc84b30a2e0584371800500ee3942059c779000902ae4f4836912f5006628e816101720fdc02181f1054a350c2c9827f0ad2006406f807f044902464bf836913d9002e00585f28113022446b40738bde14242858aa080af0e541c98405084e1ac432f4047881a356a022c0bd00e6140c0238057008a024405581e10466134c0598275005a16a431b83310de61b2c360815705f21bdc09c87bf153e111450c40b380e6011c1b3804500ae02440f085ef01ce021417680ab09a6)) (q (ReplayFast.packedGroup 6 0x3b455140018066230c00085f700e5000603980330002047c1da400180e6180c01980ed00ea03145718007114e146404481430526344c3768a270e56168c000847d003e2b7c18c873c803f26c40508a00800f031403a8033144e03b40398049045201ac08682210452007c1c683a3000d007e47f80de800f1464114822101da050c1498007077a12442cc841b0806050c14986e309ee12a47d38bff06220abc03c8175031e2e4a003c5190dc6166c2b1800716ce38c40cf8177003e00841ee86b90b62259421f817f0cee0b8458b4007800e13c420f83dd079e171c1f685ac8093146424a81e307aa01240a9859b1e5215a4010805501e610da03ac3e700650136113804c80e700cc00583e7159901ae03d896a80833ba45ba403380660204005806b00e614140208521021e02b456781b70166026c163404180d6010401980810016180c270407380e600cc040800b1e4602b4551406b806602040058abb015a01d2020c0730066020404f80ad00d201040488f23014e18ec3f581cd0aa217dc05586c9042a354403581810da902b629080d5028a000a053c069008202440538d4a813f002c2708acb154614840878505013d01ce0198081174201ca053c63b036d027e0058a1f0c7615aa049c5f7015500ce04f803280f726440a18293015a0e244a8403380222b0c0088081014e27bc5138adf01120c640198a9b090a024c03d834f0e7a047c689409395be2a6c2428a2713de0c6404489811742344c5558093069e1cf2019c011144e02044f787790bee03546898aab15aa26040498ae3069e00ca06ac3d50bee1b8c0b0852104ca05142e540679d0a043403340a780162b3204fc0110016180c566408995be18ec513407b99820e4403d40818c0e02040058aba810318343038081018a002c66083910fd6135c04f81cd1f52154432a8457074a0834227822b037e04dc300867b0112029c277864f09d102be35f80ae8103181c04040af836e206c05740818c1a03140058081159e002c50f86c70dda2b2c0b18e3e81a7180456340c58022002c05ec6071599020629082ef0102087c09281d481671b1c376800b00e6137c04ec0b11545026e390885110021b8c0058a83138608bc55884bb036a0df406940958b560b6203dcebb1bd6327203cc29302860b5a03bc4b51c1a2c52039c00b00ee138201fc63b0067192401940378c7600ce6168e58803700fc148829f1751006601980c50619004628f86d68017375c00d88f3001600dc00c801080cf3ebc0d740198a1a089c22a85ea8023002c01b852f044e3c746eb801b006e002c571801113de2b7c031801915a9013616183b4806f01340058dd70022006c4f780d5144e2b8c12786ed144e18fc56186c11396398c4308663005a20142d286ab0b4e2b547cb8c2f0cb6108415d8483006e019a026cdd700362b7c2de86351bae006c513801113de0c64026405b8f9e1ca43cf817906320aec76b8688809b002c0b586c1067201cc1b78ae30f5a1ec437680631c661ccc513824f06321b0440d8dab0e7a36243c88fc512020a8a005c04d0016016c6eb801b1516004451385bd04ba26044e58143052617ec4f7824f15aa32e441287730a3206ac63382ab156d016e6eb801b13960134513863f002227bc005805b005a3b042d48fb9103a209c41887a10c360b9c210809b0142304454d405b80f201366eb801b009a00444f78a27049e18fc2de825d0016050c1498b610bf6016a026c00b0036375c00889ef144e093c0268dd700362a2c379801113de289c127863f0cc6169c56a86e1185e12cc122844f1f0901e600584a10a4a0ea460b400b9bae006c03d898100f2050c149801b1bae00444f78adf0b7a0974513824f0632319c6318611031e06343708b8d18b203fc3d2840b074233f4005407980f2375c00d807b002227bc56f85bd144e093c18c809515c62a2c0e2802d0312184204ac01b1bae2b7c00889ef144e1bb4127846b1b5901e600d8dd715be00444f78ac30c6e26043608a27063201cc57180950dda2aac675807880e7330432180731515025600d8dd715be004457186ed13de289c18c824f0d82272c0b98779153501ee28c80111bae006c28989ef15862b7c4c08aab012601ec5714093839a2adc5458301139501ee00d8dd7144e2aac4c085030dda01e60d989ca80e7041465e406795362e2455b40638c6e1b34324809510861a2414d81a8806703145dc402b805600ca01fccf305322e9a019c3d307762eb2015c29b05220a7c5dd40118036004430788f280231834008402983722ada008c60f003600fc00888c300521804149812b0b7a18d41a7806706bd00a6300801b0022183c01585bd0c6a230c555851900f21b041a788610ee600a455b83c115aa12b403980e7139500ae01f80ed00231834008802b0c0200fc059803f0036183c14985bd0732050c36086771c8605d4019872510362084416887100c6321413c850710da34442d386cd06da174a031c01b007e183c01981751c8616f414983990d82140c3718aab017a065425d86a3038e024a008c60d0056006c04e860f039a12ec37180630862106406985470f2a0042031c6010b7a18d4360834f0e4a2b0c4108aab15aa2b7c2d3806300f601b458d40d39eda10640608203043a0d7204ec02b007e006c0698cc107221fac7d487230972) (ReplayFast.packedGroup 6 0x3a600080e90ef229a2074c001002a015c14685e9006201ac2fb85cd0dca037c05e85050dd22144074863b142503a600086bf020a299206fc28d01bd03162958738814b01ec1b289cb051a00641be80a5151502ee00c837d151600a47bd40a9841203a2052c029054d01ee03d836300ae01ec1b28c1d156d01ee0008a6a80f3375c55b807900662ac203cc607156e278c0008fd680cb1ca405440198032154400dc6db0e21006607580ed006e02f400081851586116402580091516006c07a87131ec627bc03c85490c4208fc18380650e46407407d801904ba37c43c285c908a20b3a03cc1f3074a072c1068078803703ac01b8a8b08b203b405e818515860bdc00d820d074627bc03ccab70cae289c4e5802901120c640068b651556066c05d84fd0a35006e075845900960bdc01b8001001203b40c28ac3074a152431080a50e0e0c1c032807b203a03ec4f78ab714ee289c4e58029011200345558517096614d47bc8f8500f213447ba81f5003603c4311858b067e338201bc18508b200dc07680910db61c442a880c501df00e4035850517422782062c6bf13c626a44ee82ff13aa18ec179403780020d94509845900020d9453586f101da024435f80c5006d03b600080eb00960024091832d0a1d03ae04685231b3d03a62a481f2801f05c4007861081cf344c7a68d4c81bb1b3c67d40a19536272c0508a26811703740458001008a181c46d40dd811603741b288a081cb183406fc60300d5023e3608d06811b005402b408b81160dfc478408b806223c439c853111260234045808f00ae08440ed876d0f6a23141bd833101bb000446040db871a11c200ac0db06ce375c00a40db81b600044ed860f01b600044ed816b002a181c05640db851a05ac6eb804a80c71b3c031402980522a2a06cc2b70179035e51389ef006e02f202ec05d00a2107a061c0c70192030c1968493184d01b632c86db080e01cc3388440807f1bb401f404d8dda013403640d581aa0a5414c8b9881ab2e5c1508c9e81a3329414c8b9e819f017472840cd896a37a40a440bf80023ad204fc0db013d02f60408ade816f02dc74140a98c720e7204fc0dd070d018e317833c80c3169c1e483808077121439e4031806200ec561860f13c900c601880611582027c55e803b15860d8c4bb85310c0a367c55d80631589027e01d85ff1585018601d8609158500ee0198abb0002181c3b3403980021d9a018c00114d900be071839a803b226c2b2809f017a089c1108401045200e406f8cff0e221c4c0308671060e1acc7b5803b005e007401880a9086a02fc2cd80cd07aa1142066c26308260ae402540bf813e159405e82210072226c20087130452037c33887110d663dac01d8031092a10d205ec09f0aca3c9c05e8713094610ea05ecf27094602f404f874a817b3c9c04f889b0212019421d8fa8813f159406d809f1e4e11a401c409f81b6159401c8475073d021e2568fd9156d015e02b8979010e375c4c0409b8dca17e402540938dca012a02bc60500ae2602043c5bd0159015e37286070097012c049401582d6005404f404b82d6027a021c64915a9005600a80bc8043021c016401580422b7c04d85fd15aa000453b801515c62a2c1c18a270c7e1b0437684610d222ada010c68115160004513801515c629dc56f8043070618fc3248d631a220134438883f0f6e1a2416a8f9a802b181c010802d159a0004513863f14ee18043068ad5002a2b7a010c0210087180456a402180ae008412980010cde010c2bc85710d59010e39383a48043015c5458001144e181c6a68acd14ee2b0c01086430cba2b7c021804b0749010e545863f062a1a2426288408043015c3068adf15862a2c0008a270c0e35345668a7701360844010837d06820cfc1d280430e260ab41038c9080af05ac51388f3017e2b7c1948c270cba041c02b854f0e2607f411540bf95161bcc0008a770da2181c5668d4d017e2b0c0108e0b06fa0cfc4158695018b190c05240bf91e60884114872304a5005654582bf06621b442d58645002a20d405f404b86fa008619886f30c6e1b441b388f111da026c1088105060a01b445c86f7004221043da83ad0eea012c12683771ef60b6c16a811503be0acc09787d080872a2c379863700020e9418a83230af207fc39e802d090a010c54d40b387062a2a056c001008a37e2055c5f715a9029e1498560813f00042ad81830002156c4f7409b81360d9c4e5409b800226e2049c0010ab62602040c0810c0e024600081d6810300cc565407d82d204842b6407b8c420cbc2028eaa80f30a2436c890e80eb01ac03440738afa3a0a036c6c10c6e2122035c001008a3712009c6cf002501a64f78f8f144d013632486cf1afa20a4688833f0d29004e009838319ed012611d816e8067000402240218c6e1b4a008c3f70dbe01f2005c02f003a098a000c00b0bee0044010800101a2033c06680c3114a05840268ebb03e20e4420e83f8802300040108011114623cc1b488808043181c005c00b11ba000200fccaf0349001e293854106f20f4426840018002013401940018066230c0058001000e13843018007000201a4048863b1a96002c270803301261bb436382150a061afc40d887100da1d6469840078c1a181c003800100162b2c0058acf143e18ec0db850912f1001e30380330016))) (q (q (ReplayFast.packedGroup 6 0x9e37285210095008600485b10db61af419b86070325000e36d80090082000c00080210b6218ac0a081d309fe1af44b280491861008601380010db600bc2b78021013e0dd2017c009004e180c1b88045072a0e4c0048027000200bc04d4045830a009e01f8026807309b414740278012180c020800900061bac6f882cf1c4a1b6c51e80010d7e003c01c8583012203bc40d8026807f181c00440218e2211ec38740098002008402080790de2011402f8009000a097405185db0c1a193c01f850300c61b6c027400980420024056852100da1de40418223093201ac19381af04da014c085405f81c602b2010c0ad0db6019c0328001008a010402f85db00f21bc42908ce900420852032c06500cf183403540658002017c1ab83710a3239a4071807c8043018c3bc84b300420012031c6170d960274018405f8c0201aa027c4b30041010e0e98436808309d4290808c807f01e437882148077003c30389e88057062c50f863b010100866d380cf0206135200fc08b1c55005e045801680333ef456a400f80560064015828d003e003c0008d7b0b6a0904708401981be0d9400c8dd715c61bb403980bd051a0084018801f001e00044e58a2701122a2c18c8383022201ec25a84630dbe3edc5bb88488057037c1b280191bae2b8c3768073017a0a34000800f1c063d8c1438ad504861924313804101ad008600f80df06c6015c2938739003e037c1b18057001e01cc1b2828d11e6089c2728f2b007602a41de401f81be0d941b18057183a01cc05e8021051a0004007803f005616cc7018ed7003d00fe31b85f71599007e06f836500320d8c02b8c1d003e2b8a01dc30f06060e92015c07301be0d8c02b8c1d017a0d9400c8ae3005a191c06c801f9a26007a010c0df06ca00641b18057183a2b8c0398d13017a0a34000800f1c063d8c1438ad50486192431380d9003f3efc5454019851a00040078e03003206ec7dd802d06fa037c1b1805706ca007c2ff80e7009d007e1468019001e00040dd85e3001e0a340008019198609040dd8e15112e154425580df06c6015c60e80a4801f01cc06f8363051a015c0078021003e14a47a68587019a00fc1fe83b6803f037c1b18057001e03141b2801f00422a2c3798393072a23cc03980bd0a5200ac01887790db6289c04480a100ce272c1008a9b063200ec0148b5a8057089c02f4021801e037c1b1805708f2037c1b18057001e008403d8365018a2b8c03980bd003e0df40188f1b0ef221d451380651535008603980df06c6015c00780c506ca022406f836300ae003c062836515162b8c23186ed01ce2122007c0690062037c1b283631bae2aac4798057003e01cc1468521005600841c986db00860fac007807b095a272c10080a5005215440378e830c86018a037c01f0b0a162466b8cc9052a0e8466e400f8976003c2ba80b680c70a3406f836500e602f44e58201005202ec66a87bb052a0c22021c0df1bae0d9454586f300e601a40188d13017a2a6c24286390086190c489404381be375c1b2802115563f6474180870aa20292010c069006201cc06f8dd7017a007c1be836515c61b3c0108a9b090a18e403181e702ba00b456a86430b663d72010c06f0976037c1b283631bae2b8c03980bd00ae007c1be8a8b004206c406080dd0172010a010c54d1eda0082037c069006201ec06f83651bae2aac571801f06fa3a3401489ca80d3037c1b18dd71a260d9403980bd00ae038c113851d13962b8c10c807b0bd22a6c31c85451515013e51381c1151500fe60e86108057148410281fb0b26102c0d6401f81be0d941b18dd700ae00ac146801900e600fc034806f0a42310400f81ad096612fc027406f95aa09ac29081ad096e106c205871b09f21e6c05e8ae3006219240a5406980e6037c1b28dd706c6015c111821f007e0a3400c806907c60fdc1f9861115aa0f6c6cd826b0da223541a7817514ba2dbc7af85d680d3037c1b180570a4201a401f802b180213e46eb802b051a006403980df06ca02f457188f307f6355c56a826b0c9203441a08d3680d3037c1b28dd706c6015c113820d007e00ac146807103461d0c20a857311e600c4689840b180213e42a883fb1aae01a201fc0df06c6375c02b802b051a00640f983a5007e0834113807103461d0c20a892b0062344c2058c0109f21544034821b017101a606f8365051a00645718073017a184456a85cb04d634c4125887110e621dc3c9881915160a8c2c88685020900fe01580df01aa0d0c1a08bbd054234ba015c0df06ca01cc146801906c6015c60e802b0c4200fc0af828d00e6188406f836500322b8c36780bd06c6015c06185f704ba01a456680ab05320cfc5d98e6d020201fc0168cfd07b601ba055c0df06ca0a3400c8ae30166343a01fcc1d15c602f456a8d9b04d619240598d368057037c1b2828d00320d8c02b8c1d15c601cc05e8a2700020e940cb8e17033200ac29a825d1a2600fc05540c381be0d8c0ad805680e7182406f8365144e17ec30180df06ca2b3414680e900322a2c198800100120df456a826b0da232e440e87b510522e4434a802d0c86030c03940e98bf6037c1b2860915aa180c5668a271972208c31f8ae31a9a331a06fc001002a015c06f8c1d14ed037e00089b9051a1afc372806b01be02f407480030b06092c5098155088d) (ReplayFast.packedGroup 5 0x143248045002e04ca014c5330395005e2188078800f010400a863f0c060142001c0430006005c003812900f1005e3bc8d12800f01140018041017a00cc379801700a216c468586070496016c00340178ef2009c01980410de61c944108003017a00c44368bfd04a209341e38017098e0bd400540178ef2009c25680330de621843fd88490ffe14cc3098439006e2e940058029033604b410985531d2e005a021c003008202f401986f30b6617dc3008d4d000e01d402d4003808202f401986f3005a010c3218645000a011436c8cc10e1e00ac1be833117221ed442486d9008202f46a68d130b5e17e402a80028087010c0168041012e01443bc8d13012a17dc0224013805a00cc010801300a5015e242803480ab01dc2574053800200aa007c6090c1a003c003402f8aea01e2001c003005d01460018acc8033000c00c404f80060282014c0030051012e00180a68093000c561404580062b52021c0031dd101060018088807f000c7e6403d800613ea01dc0030c6900e600188f2806f000c476403580062a6a019c003151500ae0018a76804f000c555402180062b8a00ac003144d002e00189ca800f000c4f7400580062b8c01380bc800700dc015800500061b9407280bd002a015c01986bf0626001c0358acf1526287c00586ed004200c401a80d28043089c0108c8f0ab1001e01e80e500560c4c01b80050496005402b8001001e1afc01d8031044e14bc00386ed0072160c4ea817310360c5443883a506fa24642ce40398a5e089c0428259174200e2003c02b000a005402b8003017e23ec042825704b2001a01dc03f0bee00ea01fc6e501ca02f40158313000600d430380be805700fc303803d002a015c2f480310ef2000c07286cb006600ac5678aa30dda02c201fc03d002a015c2f4877900061b9407280bd001e01ac05f85e70bee27a40a689dc807b000401e803314dd00f6303800f0002276a003c2270a5e001c01c40378066270c0078607135100d637680ae805f272c5458a271d8233c4016807905a200a438e853f0f7e109404786f715362b346898b63023203f200ec01d00f1009e323802c8033190c324801880431394233847d0079002621081e2800700040048003007e1264246843b006d002600480030082008436d80270086393a013c003019616542804021800200242d880031a1600247ed80210db6009c03685b106a208e446a825701261cb429087d2804f008436d84b31b4d008600180091fb6008401383df06f2016402a84d9082e347a013c0090b62000c36d8351004202d47ed806d097e03240638555006a01441f5802700ba13b40498223034d)) (q (ReplayFast.packedGroup 4 0x144360803b00661bcc00180350a76053c16f8daa8007000c37980070d82206c4388021001600040158383002d000e2de80150072000c00f81130abd004e0dc800a8013005400180090aa21de468986db0e220df40094009802a000c3bc801d004a344c004801d000e008a014c03100ae02f2012c4ad004d007e05e8001008a0144015801b009a008200dc0e30119004e0e184950386007c005804f1956004c00e808d044e006c1ca80330052300a009c1c31956013c01a801f094202f423e80410016001c01086f7109214ec3ba8d7d03be34440958045002630cc02540139e5600b2002c0050025007e106859f0942009401a801f0042083402080150016001c05e88491afa344402281a10e3e0f04233802d807e17dc0284025803e0834020800b000e00e44758d830b3e11f424787cf10921ca46be80170056036c70d80bd000e1a3200bc021000e1b3c38080170a8a00ca00fc08d0fd600ac00780bd003a083402080150016001c01c80371e56006c01386db07260e54256870d006606e419882a91ef607a43dd87bd0f3e1dcc402821308be0fbc01a804f1b0a108c01281dd005a0aec04c8131025a1c8c172822d01c20c5c00f40258426108425680071b0a00b40128255008a0144368806080831bb4378801d0041005e01080bd0c86) (q (ReplayFast.packedGroup 2 0x212424487b50b760062007c00f017900360058d13002e00cc3798011001e02f401a87cf0e5200340de8e82801b002c01380330022154401780130019005e00d80488023003c01e400b801e14540058ba1003e002c7488513000212cc00880470e35002e5d08513096613441e085150ef200a405e8031002a) (ReplayFast.packedGroup 1 0x375c005800f0d02000400680330012000c0284001806600540078681000a00843768d13000e000401586cf0706)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32430 : (runProg 6 (evenMask 217) (s32430,get4 s32430 0) p32430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 23] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h26 h28 h46 h64 h94 h96 h100 h107 h116
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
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
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s32430 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z745 71),Z5146,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1849 100),Z6912,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u116 (R u100 Z2702 100) 116)⟩,⟨⟨Z184,(R (R Z3988 u26 26) u90 90),Z184,Z184⟩,⟨Z961,(R (R (R Z5333 u26 26) u90 90) u93 93),Z961,Z961⟩,⟨Z2033,Z7147,Z2033,Z2033⟩,Z2878⟩,⟨⟨(R u71 Z366 71),Z4340,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),(R Z5582 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2241 107),Z7462,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u28 Z558 28),(R (R Z4797 u26 26) u90 90),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1565,Z6719,Z1565,Z1565⟩,Z2451,Z3489⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3778,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z794 96),(R (R (R Z5203 u26 26) u86 86) u90 90),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1871,Z6955,Z1871,Z1871⟩,Z2761⟩,⟨⟨Z267,(R (R Z4127 u26 26) u90 90),Z267,Z267⟩,⟨(R u28 Z987 28),(R (R Z5375 u26 26) u90 90),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u100 Z2073 100),Z7221,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z427 65),Z4584,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1207 u32 32),Z5771,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u107 (R u100 Z2277 100) 107),Z7533,(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,Z3325⟩,⟨⟨Z587,Z4896,Z587,Z587⟩,⟨(R u96 Z1640 96),Z6764,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R Z2505 u128 128),Z3534⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3827,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R Z5266 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1936,Z7026,Z1936,Z1936⟩,(R u62 Z2792 62)⟩,⟨⟨(R u7 Z317 7),(R (R Z4255 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1038,(R (R Z5400 u26 26) u90 90),Z1038,Z1038⟩,⟨(R u121 Z2126 121),Z7298,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R Z488 u78 78),Z4720,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u28 Z1347 28),Z5854,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2332,Z7620,Z2332,Z2332⟩,Z3378⟩,⟨⟨Z621,(R (R (R Z4945 u26 26) u78 78) u90 90),Z621,Z621⟩,⟨Z1712,Z6813,Z1712,Z1712⟩,(R Z2581 u52 52),Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3874,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z914 u90 90),(R Z5310 u86 86),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u7 Z1993 7),Z7082,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2855⟩,⟨⟨Z334,(R (R Z4297 u26 26) u90 90),Z334,Z334⟩,⟨Z1092,(R (R Z5416 u26 26) u90 90),Z1092,Z1092⟩,⟨(R u107 Z2220 107),Z7366,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u107 Z529 107),(R (R (R Z4768 u26 26) u86 86) u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1392 u92 92),Z6115,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2427 u43 43),Z7719,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3430⟩,⟨⟨Z705,(R (R Z5078 u26 26) u90 90),Z705,Z705⟩,⟨Z1763,Z6889,Z1763,Z1763⟩,(R u116 Z2645 116),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3750,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u71 Z751 71),Z5171,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1853 100),Z6920,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u116 (R u100 Z2709 100) 116)⟩,⟨⟨Z194,Z4036,Z194,Z194⟩,⟨Z968,(R (R (R Z5337 u26 26) u90 90) u93 93),Z968,Z968⟩,⟨(R Z2053 u36 36),Z7174,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R (R Z2900 u52 52) u64 64)⟩,⟨⟨(R u71 Z370 71),Z4360,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),Z5714,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2258,Z7476,Z2258,Z2258⟩,Z3255⟩,⟨⟨(R u28 Z563 28),Z4806,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1578 u32 32),Z6732,(R Z1578 u32 32),(R Z1578 u32 32)⟩,Z2463,Z3501⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z804 96),(R (R (R Z5207 u26 26) u86 86) u90 90),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1897,Z6978,Z1897,Z1897⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4164,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u116 Z1000 116),(R (R Z5379 u26 26) u90 90),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2080,Z7232,Z2080,Z2080⟩,(R u57 Z2943 57)⟩,⟨⟨Z436,Z4632,Z436,Z436⟩,⟨(R u96 Z1226 96),Z5782,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u100 Z2283 100),Z7554,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3335⟩,⟨⟨(R Z595 u92 92),(R (R (R Z4905 u26 26) u78 78) u90 90),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u1 Z1663 1),Z6780,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2512 57),Z3548⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z859,(R Z5275 u86 86),Z859,Z859⟩,⟨Z1963,Z7047,Z1963,Z1963⟩,Z2830⟩,⟨⟨(R u71 Z321 71),(R (R Z4270 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1049,(R (R Z5404 u26 26) u90 90),Z1049,Z1049⟩,⟨(R Z2157 u46 46),Z7303,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z3020 57)⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R (R Z4735 u26 26) u78 78) u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1359,Z5866,Z1359,Z1359⟩,⟨(R (R Z2344 u110 110) u125 125),Z7639,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3386⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4949 u26 26) u78 78) u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1729,Z6833,Z1729,Z1729⟩,(R u116 Z2602 116),Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3878,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z924,(R (R Z5317 u26 26) u90 90),Z924,Z924⟩,⟨(R u71 Z2007 71),Z7101,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2862⟩,⟨⟨(R u7 Z338 7),(R (R Z4302 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1102 u30 30),Z5460,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u107 Z2226 107),Z7383,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z540,(R Z4780 u86 86),Z540,Z540⟩,⟨(R u28 Z1414 28),Z6271,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u107 Z2432 107),Z7776,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3446⟩,⟨⟨(R u7 Z714 7),(R (R Z5083 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1788 u36 36),Z6894,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2652,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z771,Z5182,Z771,Z771⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6926,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u116 Z2714 116)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4058 u26 26) u78 78) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z972 28),(R (R Z5366 u26 26) u90 90),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u100 Z2061 100),Z7189,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u116 Z2911 116)⟩,⟨⟨(R u1 Z392 1),Z4524,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),Z5740,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2269 107),Z7493,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z573,Z4857,Z573,Z573⟩,⟨(R u96 Z1586 96),Z6744,(R u96 Z1586 96),(R u96 Z1586 96)⟩,(R (R Z2478 u46 46) u64 64),Z3509⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R Z5216 u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1905,Z7001,Z1905,Z1905⟩,(R u62 Z2777 62)⟩,⟨⟨(R u7 Z302 7),Z4184,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1008,(R (R Z5391 u26 26) u90 90),Z1008,Z1008⟩,⟨(R u57 Z2100 57),Z7259,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2955 121)⟩,⟨⟨Z458,Z4668,Z458,Z458⟩,⟨(R u57 Z1248 57),Z5787,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2288 100),Z7582,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3353⟩,⟨⟨Z599,(R Z4919 u78 78),Z599,Z599⟩,⟨Z1680,Z6795,Z1680,Z1680⟩,(R u121 Z2538 121),Z3585⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z883,(R Z5296 u86 86),Z883,Z883⟩,⟨(R (R Z1976 u110 110) u118 118),Z7059,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2834⟩,⟨⟨(R u71 Z326 71),(R (R Z4276 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5408 u26 26) u90 90),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7320,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z515 u43 43),(R Z4749 u78 78),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1384,Z5872,Z1384,Z1384⟩,⟨Z2401,Z7673,Z2401,Z2401⟩,Z3413⟩,⟨⟨Z653,(R Z5020 u78 78),Z653,Z653⟩,⟨Z1746,Z6870,Z1746,Z1746⟩,(R Z2634 u52 52),Z3632⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨Z940,(R (R Z5322 u26 26) u90 90),Z940,Z940⟩,⟨(R u71 Z2016 71),Z7113,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2866⟩,⟨⟨(R u7 Z342 7),(R (R Z4307 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),Z5488,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2233 107),Z7394,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u28 Z549 28),(R (R Z4788 u26 26) u90 90),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1459,Z6469,Z1459,Z1459⟩,⟨Z2437,Z7786,Z2437,Z2437⟩,Z3454⟩,⟨⟨(R u7 Z722 7),(R (R Z5087 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 (R u100 Z1793 100) 107),Z6898,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,Z2659,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z782 u32 32),(R (R (R Z5198 u26 26) u86 86) u90 90),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u100 Z1862 100),Z6938,(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2741⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4105 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z978 28),(R (R Z5370 u26 26) u90 90),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u100 Z2069 100),Z7204,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u65 Z418 65),Z4552,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1195,Z5751,Z1195,Z1195⟩,⟨(R u107 (R u100 Z2273 100) 107),Z7506,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3319⟩,⟨⟨Z579,Z4878,Z579,Z579⟩,⟨Z1598,Z6753,Z1598,Z1598⟩,Z2489,Z3521⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),(R Z5261 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,Z7017,Z1924,Z1924⟩,(R u62 Z2786 62)⟩,⟨⟨(R u7 Z309 7),(R Z4244 u86 86),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1017 u92 92),(R (R Z5396 u26 26) u90 90),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u121 Z2119 121),Z7272,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z465 u26 26),Z4688,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1341,Z5845,Z1341,Z1341⟩,⟨Z2313,Z7607,Z2313,Z2313⟩,Z3372⟩,⟨⟨Z609,(R (R (R Z4937 u26 26) u78 78) u90 90),Z609,Z609⟩,⟨(R u65 Z1695 65),Z6803,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2551 121),Z3593⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z906,(R Z5301 u86 86),Z906,Z906⟩,⟨(R u7 Z1986 7),Z7068,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2850⟩,⟨⟨(R u71 Z330 71),(R (R Z4290 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1080,(R (R Z5412 u26 26) u90 90),Z1080,Z1080⟩,⟨(R (R Z2188 u110 110) u122 122),Z7337,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u121 Z3055 121)⟩,⟨⟨Z522,Z4763,Z522,Z522⟩,⟨(R Z1388 u92 92),Z6031,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2415,Z7699,Z2415,Z2415⟩,Z3424⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5067 u86 86),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u100 Z1752 100),Z6885,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u116 Z2640 116),Z3645⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3903,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z947,(R (R Z5326 u26 26) u90 90),Z947,Z947⟩,⟨(R u71 Z2022 71),Z7124,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2873⟩,⟨⟨(R u71 Z362 71),(R (R Z4311 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),(R Z5560 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2237 107),Z7422,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3211⟩,⟨⟨(R u28 Z554 28),(R (R Z4793 u26 26) u90 90),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1470 u30 30),Z6713,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2441,Z7836,Z2441,Z2441⟩,Z3470⟩,⟨⟨(R u71 Z736 71),(R Z5111 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1845 100),Z6905,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u116 Z2696 116),Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z746 71),Z5151,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6917,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R u116 (R u100 Z2704 100) 116)⟩,⟨⟨(R u100 Z185 100),Z3990,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z964,(R (R (R Z5334 u26 26) u90 90) u93 93),Z964,Z964⟩,⟨Z2038,Z7158,Z2038,Z2038⟩,Z2888⟩,⟨⟨(R u71 Z367 71),Z4344,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1161 71),(R Z5586 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,Z7468,Z2242,Z2242⟩,(R Z3234 u64 64)⟩,⟨⟨(R u28 Z560 28),(R (R Z4798 u26 26) u90 90),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1566,Z6720,Z1566,Z1566⟩,Z2454,Z3491⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z801 96),(R (R (R Z5204 u26 26) u86 86) u90 90),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1876,Z6965,Z1876,Z1876⟩,Z2764⟩,⟨⟨Z268,(R (R Z4128 u26 26) u90 90),Z268,Z268⟩,⟨(R Z993 u52 52),(R (R Z5376 u26 26) u90 90),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R u100 Z2074 100),Z7223,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z428 65),Z4588,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1213 96),Z5779,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u107 Z2278 107),Z7540,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3326⟩,⟨⟨Z590,Z4900,Z590,Z590⟩,⟨(R u96 (R u94 Z1646 94) 96),Z6773,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,(R (R Z2506 u110 110) u128 128),Z3545⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3828,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),(R Z5270 u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1937,Z7038,Z1937,Z1937⟩,Z2825⟩,⟨⟨(R u71 Z318 71),(R (R Z4256 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1044,(R (R Z5401 u26 26) u90 90),Z1044,Z1044⟩,⟨Z2136,Z7299,Z2136,Z2136⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4724,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u28 Z1349 28),Z5858,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2334,Z7622,Z2334,Z2334⟩,Z3382⟩,⟨⟨Z623,(R (R (R Z4946 u26 26) u78 78) u90 90),Z623,Z623⟩,⟨Z1717,Z6815,Z1717,Z1717⟩,(R Z2582 u52 52),Z3608⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5312 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u7 Z1995 7),Z7084,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2856⟩,⟨⟨(R u7 Z335 7),(R (R Z4298 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1098 u30 30),(R (R Z5417 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u107 Z2222 107),Z7371,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z531,(R Z4774 u86 86),Z531,Z531⟩,⟨(R u28 Z1402 28),Z6245,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u107 Z2428 107),Z7720,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3441⟩,⟨⟨(R u7 Z707 7),(R (R Z5080 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,Z6890,Z1765,Z1765⟩,(R u116 Z2646 116),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3754,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z754,Z5172,Z754,Z754⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6923,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u116 Z2710 116)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4048,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,(R (R (R Z5338 u26 26) u90 90) u93 93),Z969,Z969⟩,⟨(R Z2055 u36 36),Z7175,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R (R Z2903 u52 52) u64 64)⟩,⟨⟨Z386,Z4364,Z386,Z386⟩,⟨(R u71 Z1169 71),Z5734,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2261,Z7478,Z2261,Z2261⟩,Z3257⟩,⟨⟨Z564,(R Z4815 u93 93),Z564,Z564⟩,⟨Z1579,Z6733,Z1579,Z1579⟩,Z2472,Z3503⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z806 u78 78),(R Z5212 u86 86),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1899,Z6986,Z1899,Z1899⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R Z295 u78 78),Z4168,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1002,(R (R Z5380 u26 26) u90 90),Z1002,Z1002⟩,⟨Z2083,Z7233,Z2083,Z2083⟩,(R u57 Z2945 57)⟩,⟨⟨Z440,Z4636,Z440,Z440⟩,⟨Z1227,Z5783,Z1227,Z1227⟩,⟨Z2284,Z7556,Z2284,Z2284⟩,Z3337⟩,⟨⟨(R Z596 u92 92),(R Z4906 u78 78),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u1 Z1666 1),Z6787,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2518 57),Z3550⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3835,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z864,(R Z5276 u86 86),Z864,Z864⟩,⟨(R (R Z1971 u110 110) u118 118),Z7049,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2831⟩,⟨⟨(R u71 Z322 71),(R (R Z4272 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1062,(R (R Z5405 u26 26) u90 90),Z1062,Z1062⟩,⟨(R Z2159 u46 46),Z7307,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u57 Z3022 57)⟩,⟨⟨Z493,(R Z4741 u78 78),Z493,Z493⟩,⟨Z1378,Z5868,Z1378,Z1378⟩,⟨(R (R Z2345 u110 110) u125 125),Z7654,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3388⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z4950 u26 26) u78 78) u90 90),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1734 u36 36),Z6850,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R Z2611 u118 118) u122 122),Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3879,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z926,(R (R Z5319 u26 26) u90 90),Z926,Z926⟩,⟨(R u71 Z2010 71),Z7103,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2863⟩,⟨⟨(R u7 Z339 7),(R (R Z4304 u26 26) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,Z5466,Z1129,Z1129⟩,⟨(R u107 Z2228 107),Z7384,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z546,(R Z4782 u86 86),Z546,Z546⟩,⟨(R (R u28 (R Z1415 u26 26) 28) u32 32),Z6325,(R (R u28 (R Z1415 u26 26) 28) u32 32),(R (R u28 (R Z1415 u26 26) 28) u32 32)⟩,⟨(R u107 Z2433 107),Z7782,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3447⟩,⟨⟨(R u7 Z716 7),(R (R Z5084 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1789 u36 36) u43 43),Z6895,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,Z2655,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z776,(R (R (R Z5193 u26 26) u86 86) u90 90),Z776,Z776⟩,⟨(R u100 Z1859 100),Z6927,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2719⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4059 u26 26) u78 78) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z973,(R (R Z5367 u26 26) u90 90),Z973,Z973⟩,⟨(R u100 Z2062 100),Z7190,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z2914⟩,⟨⟨(R u1 Z398 1),Z4532,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),Z5741,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 (R u100 Z2270 100) 107),Z7495,(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z574,Z4862,Z574,Z574⟩,⟨(R u96 Z1588 96),Z6747,(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R (R Z2480 u46 46) u64 64),Z3510⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R Z5218 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1919,Z7003,Z1919,Z1919⟩,(R u62 Z2780 62)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4190 u26 26) u86 86) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u116 Z1009 116),(R (R Z5392 u26 26) u90 90),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7261,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z461 u26 26),Z4672,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u121 Z1276 121),Z5830,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,Z7599,Z2295,Z2295⟩,Z3355⟩,⟨⟨Z600,(R Z4920 u78 78),Z600,Z600⟩,⟨(R u65 Z1689 65),Z6797,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2544 121),Z3586⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z885 u26 26),(R Z5297 u86 86),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1977,Z7061,Z1977,Z1977⟩,Z2836⟩,⟨⟨(R u71 Z327 71),(R (R Z4284 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5409 u26 26) u90 90),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7326,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u121 Z3045 121)⟩,⟨⟨(R Z517 u43 43),(R Z4751 u86 86),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1385,Z6005,Z1385,Z1385⟩,⟨Z2403,Z7674,Z2403,Z2403⟩,Z3415⟩,⟨⟨Z654,(R Z5041 u78 78),Z654,Z654⟩,⟨(R u100 Z1749 100),Z6871,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R Z2635 u52 52),Z3635⟩⟩,⟨⟨⟨Z158,Z3883,Z158,Z158⟩,⟨Z942,(R (R Z5323 u26 26) u90 90),Z942,Z942⟩,⟨(R u71 Z2018 71),Z7114,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2868⟩,⟨⟨(R u7 Z343 7),(R (R Z4308 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),Z5494,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2234 107),Z7398,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z551,(R (R Z4789 u26 26) u90 90),Z551,Z551⟩,⟨Z1461,Z6471,Z1461,Z1461⟩,⟨(R u107 Z2438 107),Z7827,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3456⟩,⟨⟨(R u7 Z723 7),(R Z5088 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 (R u100 Z1796 100) 107),Z6900,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,Z2665,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z783 u32 32),(R (R (R Z5200 u26 26) u86 86) u90 90),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6939,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,Z2744⟩,⟨⟨Z247,(R Z4108 u78 78),Z247,Z247⟩,⟨(R u28 Z981 28),(R (R Z5371 u26 26) u90 90),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2070,Z7207,Z2070,Z2070⟩,(R u57 Z2935 57)⟩,⟨⟨(R u65 Z421 65),Z4560,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1198,Z5752,Z1198,Z1198⟩,⟨(R u107 Z2274 107),Z7508,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3321⟩,⟨⟨Z581,Z4883,Z581,Z581⟩,⟨(R Z1605 u93 93),Z6758,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R (R Z2501 u110 110) u128 128),Z3522⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),(R Z5262 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1925,Z7022,Z1925,Z1925⟩,(R u62 Z2787 62)⟩,⟨⟨(R u7 Z314 7),(R Z4248 u86 86),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1023,(R (R Z5397 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7278,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u121 Z2963 121)⟩,⟨⟨Z470,Z4704,Z470,Z470⟩,⟨(R u28 Z1342 28),Z5846,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R Z2316 u46 46),Z7612,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3373⟩,⟨⟨Z611,(R (R (R (R Z4938 u26 26) u78 78) u90 90) u93 93),Z611,Z611⟩,⟨(R u65 Z1698 65),Z6807,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2556,Z3594⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z5306 u86 86),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u7 Z1987 7),Z7069,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2852⟩,⟨⟨(R u71 Z331 71),(R (R Z4291 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1082,(R (R Z5413 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u107 Z2216 107),Z7347,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u107 Z523 107),Z4764,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1389 u92 92),Z6037,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2422 u43 43),Z7706,(R Z2422 u43 43),(R Z2422 u43 43)⟩,Z3425⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5073 u26 26) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u100 Z1753 100),Z6886,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u116 Z2642 116),Z3647⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3978,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z948,(R (R (R Z5329 u26 26) u90 90) u93 93),Z948,Z948⟩,⟨(R u71 Z2023 71),Z7139,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2874⟩,⟨⟨(R u71 Z363 71),(R (R Z4312 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),(R Z5564 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2238 107),Z7428,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3228⟩,⟨⟨Z555,(R (R Z4794 u26 26) u90 90),Z555,Z555⟩,⟨(R Z1472 u30 30),Z6715,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2443,Z3471⟩,⟨⟨(R u71 Z739 71),(R Z5114 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1846 100),Z6906,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u116 (R u100 Z2698 100) 116),Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z748 71),Z5156,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1851 100),Z6918,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u116 (R u100 Z2706 100) 116)⟩,⟨⟨(R u100 Z187 100),Z3992,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z966,(R (R (R Z5335 u26 26) u90 90) u93 93),Z966,Z966⟩,⟨Z2044,Z7169,Z2044,Z2044⟩,Z2894⟩,⟨⟨(R u71 Z368 71),Z4348,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),Z5710,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2254,Z7474,Z2254,Z2254⟩,(R Z3235 u64 64)⟩,⟨⟨Z561,Z4802,Z561,Z561⟩,⟨(R Z1574 u32 32),Z6725,(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2459,Z3498⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3782,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z802,(R (R (R Z5205 u26 26) u86 86) u90 90),Z802,Z802⟩,⟨Z1879,Z6973,Z1879,Z1879⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z269,Z4152,Z269,Z269⟩,⟨Z997,(R (R Z5377 u26 26) u90 90),Z997,Z997⟩,⟨(R u100 Z2075 100),Z7226,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z430 65),Z4624,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1217 96),Z5780,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u100 Z2279 100),Z7552,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3327⟩,⟨⟨(R Z593 u92 92),Z4901,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z6775,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,Z2507,Z3546⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z854 65),(R Z5273 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1950 u46 46),Z7039,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z2826⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4259 u26 26) u90 90) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1046,(R (R Z5402 u26 26) u90 90),Z1046,Z1046⟩,⟨Z2138,Z7300,Z2138,Z2138⟩,Z3018⟩,⟨⟨(R Z490 u90 90),Z4728,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1352,Z5860,Z1352,Z1352⟩,⟨Z2336,Z7626,Z2336,Z2336⟩,Z3384⟩,⟨⟨Z625,(R (R (R Z4947 u26 26) u78 78) u90 90),Z625,Z625⟩,⟨Z1718,Z6818,Z1718,Z1718⟩,(R Z2586 u52 52),Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3876,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z916 u86 86) u90 90),(R (R (R Z5313 u26 26) u90 90) u93 93),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u7 Z1996 7),Z7089,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2859⟩,⟨⟨(R u7 Z336 7),(R (R Z4299 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1100 u30 30),(R Z5423 u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u107 Z2223 107),Z7377,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3071⟩,⟨⟨(R u107 Z535 107),(R Z4777 u86 86),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u28 Z1403 28),Z6249,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2430,Z7722,Z2430,Z2430⟩,Z3443⟩,⟨⟨(R u7 Z710 7),(R (R Z5081 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1777,Z6892,Z1777,Z1777⟩,(R u116 Z2648 116),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z758,Z5177,Z758,Z758⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6924,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u116 (R u100 Z2711 100) 116)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4049 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z970,(R (R (R Z5339 u26 26) u90 90) u93 93),Z970,Z970⟩,⟨(R u100 Z2057 100),Z7177,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R (R Z2904 u52 52) u64 64)⟩,⟨⟨Z387,(R Z4408 u93 93),Z387,Z387⟩,⟨(R u71 Z1171 71),Z5738,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2264 u36 36) u43 43),Z7490,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u28 Z565 28),(R Z4818 u93 93),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u96 Z1584 96),Z6734,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R (R Z2475 u46 46) u64 64),Z3505⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,(R Z5214 u86 86),Z811,Z811⟩,⟨Z1900,Z6987,Z1900,Z1900⟩,(R Z2771 u125 125)⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4172,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u116 Z1003 116),(R (R Z5381 u26 26) u90 90),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R u57 Z2089 57),Z7234,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2947 57)⟩,⟨⟨Z447,Z4644,Z447,Z447⟩,⟨(R u96 Z1228 96),Z5785,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u100 Z2285 100),Z7572,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3351⟩,⟨⟨(R Z597 u92 92),(R (R Z4907 u78 78) u93 93),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u1 Z1668 1),Z6793,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u57 Z2521 57),Z3581⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z871,(R Z5294 u86 86),Z871,Z871⟩,⟨(R (R Z1974 u110 110) u118 118),Z7053,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2832⟩,⟨⟨(R u71 Z324 71),(R (R Z4273 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5406 u26 26) u90 90),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R Z2161 u46 46),Z7311,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u57 Z3029 57)⟩,⟨⟨Z499,(R Z4744 u78 78),Z499,Z499⟩,⟨Z1379,Z5869,Z1379,Z1379⟩,⟨(R (R Z2346 u110 110) u125 125),Z7661,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3390⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z4951 u26 26) u78 78) u90 90),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u100 Z1740 100),Z6863,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2613,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3880,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,(R (R Z5320 u26 26) u90 90),Z935,Z935⟩,⟨(R u71 Z2012 71),Z7107,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2864⟩,⟨⟨(R u7 Z340 7),(R (R Z4305 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),Z5467,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2230 107),Z7385,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z547,(R (R Z4784 u26 26) u90 90),Z547,Z547⟩,⟨(R (R u28 (R Z1416 u26 26) 28) u32 32),Z6327,(R (R u28 (R Z1416 u26 26) 28) u32 32),(R (R u28 (R Z1416 u26 26) 28) u32 32)⟩,⟨(R u107 Z2434 107),Z7783,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3451⟩,⟨⟨(R u7 Z719 7),(R (R Z5085 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1790 u36 36) u43 43),Z6896,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,Z2657,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3760,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z779 u32 32),(R (R (R (R Z5194 u26 26) u86 86) u90 90) u93 93),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6928,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,Z2735⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4060 u26 26) u78 78) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z975 28),(R (R Z5368 u26 26) u90 90),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u100 Z2067 100),Z7196,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u116 Z2923 116)⟩,⟨⟨(R u1 Z405 1),Z4540,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1182,Z5747,Z1182,Z1182⟩,⟨(R u107 Z2271 107),Z7496,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3317⟩,⟨⟨Z576,Z4863,Z576,Z576⟩,⟨(R u96 Z1589 96),Z6749,(R u96 Z1589 96),(R u96 Z1589 96)⟩,Z2485,Z3517⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3805,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z827 1),(R Z5219 u86 86),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1920,Z7010,Z1920,Z1920⟩,(R u62 Z2781 62)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4192 u26 26) u86 86) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u116 Z1012 116),(R (R Z5393 u26 26) u90 90),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u121 Z2115 121),Z7266,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2957 121)⟩,⟨⟨Z462,Z4680,Z462,Z462⟩,⟨(R u121 Z1277 121),Z5837,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2308,Z7601,Z2308,Z2308⟩,Z3357⟩,⟨⟨Z602,(R (R (R (R Z4921 u26 26) u78 78) u86 86) u90 90),Z602,Z602⟩,⟨(R u65 Z1692 65),Z6800,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2548 121),Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z888 u26 26),(R Z5299 u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u7 Z1981 7),Z7062,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2842⟩,⟨⟨(R u71 Z328 71),(R (R Z4286 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1077,(R (R Z5410 u26 26) u90 90),Z1077,Z1077⟩,⟨(R Z2186 u122 122),Z7327,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R Z518 u43 43),(R (R Z4752 u26 26) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1386,Z6007,Z1386,Z1386⟩,⟨Z2404,Z7675,Z2404,Z2404⟩,Z3417⟩,⟨⟨Z657,(R (R (R Z5057 u26 26) u86 86) u90 90),Z657,Z657⟩,⟨(R u100 Z1750 100),Z6873,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R Z2637 u52 52),Z3642⟩⟩,⟨⟨⟨Z162,Z3884,Z162,Z162⟩,⟨Z943,(R (R Z5324 u26 26) u90 90),Z943,Z943⟩,⟨(R u71 Z2019 71),Z7117,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2869⟩,⟨⟨(R u7 Z344 7),(R (R Z4309 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),Z5495,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2235 107),Z7405,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u28 Z552 28),(R (R Z4791 u26 26) u90 90),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1464,Z6489,Z1464,Z1464⟩,⟨(R u107 Z2439 107),Z7833,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3458⟩,⟨⟨(R u7 Z725 7),Z5092,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1797 100),Z6901,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u116 Z2693 116),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z784 u32 32),(R (R (R Z5201 u26 26) u86 86) u90 90),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6940,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,Z2757⟩,⟨⟨Z261,(R Z4116 u78 78),Z261,Z261⟩,⟨Z982,(R (R Z5372 u26 26) u90 90),Z982,Z982⟩,⟨Z2071,Z7209,Z2071,Z2071⟩,(R u57 Z2936 57)⟩,⟨⟨(R u65 Z422 65),Z4568,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u32 32),Z5768,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u107 Z2275 107),Z7516,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3322⟩,⟨⟨Z583,Z4884,Z583,Z583⟩,⟨(R u96 (R u94 Z1634 94) 96),Z6760,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,(R (R Z2503 u110 110) u128 128),Z3524⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R Z5264 u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1928,Z7023,Z1928,Z1928⟩,(R u62 Z2789 62)⟩,⟨⟨(R u7 Z315 7),(R (R Z4253 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1025,(R (R Z5398 u26 26) u90 90),Z1025,Z1025⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7280,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z481,Z4712,Z481,Z481⟩,⟨(R u28 Z1343 28),Z5849,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R Z2318 u46 46),Z7618,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3375⟩,⟨⟨Z615,(R (R (R Z4941 u26 26) u78 78) u90 90),Z615,Z615⟩,⟨(R u65 Z1703 65),Z6809,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2560,Z3595⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z912 u86 86) u90 90),(R Z5307 u86 86),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u7 Z1990 7),Z7075,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2853⟩,⟨⟨(R u71 Z332 71),(R (R Z4292 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1086,(R (R Z5414 u26 26) u90 90),Z1086,Z1086⟩,⟨(R u107 Z2217 107),Z7349,(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u121 Z3057 121)⟩,⟨⟨Z525,Z4765,Z525,Z525⟩,⟨(R Z1390 u92 92),Z6071,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2423 u43 43),Z7712,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3427⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5074 u26 26) u90 90) u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u100 Z1754 100),Z6887,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u116 Z2643 116),Z3649⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z3984 u86 86),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z952,(R (R (R Z5330 u26 26) u90 90) u93 93),Z952,Z952⟩,⟨Z2030,Z7141,Z2030,Z2030⟩,Z2876⟩,⟨⟨(R u71 Z364 71),Z4328,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),(R Z5565 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2239 107),Z7438,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3231⟩,⟨⟨(R u28 Z556 28),(R (R Z4795 u26 26) u90 90),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1553,Z6716,Z1553,Z1553⟩,(R u107 Z2444 107),Z3472⟩,⟨⟨(R u71 Z740 71),Z5142,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6909,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u116 Z2699 116),Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3741,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z749 71),Z5166,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6919,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R u116 (R u100 Z2708 100) 116)⟩,⟨⟨Z188,Z4020,Z188,Z188⟩,⟨Z967,(R (R (R Z5336 u26 26) u90 90) u93 93),Z967,Z967⟩,⟨(R Z2052 u36 36),Z7173,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R Z2899 u52 52) u64 64)⟩,⟨⟨(R u71 Z369 71),Z4356,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),Z5713,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2255,Z7475,Z2255,Z2255⟩,Z3254⟩,⟨⟨(R u28 Z562 28),Z4803,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1577 u32 32),Z6731,(R Z1577 u32 32),(R Z1577 u32 32)⟩,Z2461,Z3500⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3783,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z803 96),(R (R (R Z5206 u26 26) u86 86) u90 90),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1894,Z6976,Z1894,Z1894⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z286,Z4160,Z286,Z286⟩,⟨Z999,(R (R Z5378 u26 26) u90 90),Z999,Z999⟩,⟨Z2076,Z7227,Z2076,Z2076⟩,(R u57 Z2942 57)⟩,⟨⟨(R u65 Z431 65),Z4628,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1225 96),Z5781,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2281,Z7553,Z2281,Z2281⟩,Z3328⟩,⟨⟨Z594,(R (R Z4904 u78 78) u86 86),Z594,Z594⟩,⟨Z1659,Z6779,Z1659,Z1659⟩,(R u57 Z2509 57),Z3547⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z856 65),(R Z5274 u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1951,Z7041,Z1951,Z1951⟩,Z2827⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4260 u26 26) u90 90) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1047,(R (R Z5403 u26 26) u90 90),Z1047,Z1047⟩,⟨Z2151,Z7301,Z2151,Z2151⟩,(R u57 Z3019 57)⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4732,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1358,Z5864,Z1358,Z1358⟩,⟨(R (R Z2342 u110 110) u125 125),Z7637,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3385⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z4948 u26 26) u78 78) u90 90),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1720,Z6823,Z1720,Z1720⟩,(R u116 Z2589 116),Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3877,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,(R (R Z5316 u26 26) u90 90),Z917,Z917⟩,⟨(R u7 Z1997 7),Z7091,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2860⟩,⟨⟨(R u7 Z337 7),(R (R Z4300 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1101 u30 30),(R Z5427 u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u107 Z2224 107),Z7379,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u28 Z3081 28)⟩,⟨⟨(R u107 Z538 107),(R Z4779 u86 86),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u28 Z1404 28),Z6269,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2431,Z7770,Z2431,Z2431⟩,Z3445⟩,⟨⟨(R u7 Z713 7),(R (R Z5082 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1787 u36 36) u43 43),Z6893,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,(R u116 Z2649 116),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3757,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z762,Z5180,Z762,Z762⟩,⟨(R u100 Z1857 100),Z6925,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u116 (R u100 Z2712 100) 116)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4052 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z971,(R (R Z5363 u26 26) u90 90),Z971,Z971⟩,⟨Z2058,Z7182,Z2058,Z2058⟩,(R u116 Z2910 116)⟩,⟨⟨(R u1 Z389 1),Z4516,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),Z5739,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2267 u36 36) u43 43),Z7492,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u28 Z566 28),Z4855,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u96 Z1585 96),Z6742,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R (R Z2477 u46 46) u64 64),Z3506⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R Z5215 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1903,Z6988,Z1903,Z1903⟩,(R u62 Z2774 62)⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4176,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u116 Z1006 116),(R (R Z5390 u26 26) u90 90),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u57 Z2091 57),Z7242,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z2948 57)⟩,⟨⟨Z453,Z4648,Z453,Z453⟩,⟨(R Z1231 u86 86),Z5786,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u100 Z2286 100),Z7579,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3352⟩,⟨⟨(R Z598 u92 92),(R Z4917 u78 78),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u1 Z1672 1),Z6794,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2535 121),Z3582⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z877,(R Z5295 u86 86),Z877,Z877⟩,⟨(R (R Z1975 u110 110) u118 118),Z7055,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2833⟩,⟨⟨(R u71 Z325 71),(R (R Z4274 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1072 u86 86),(R (R Z5407 u26 26) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2162 u46 46),Z7314,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u57 Z3031 57)⟩,⟨⟨Z514,(R Z4746 u78 78),Z514,Z514⟩,⟨Z1381,Z5871,Z1381,Z1381⟩,⟨(R Z2347 u125 125),Z7667,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3412⟩,⟨⟨(R Z651 u93 93),(R Z5014 u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u100 Z1741 100),Z6869,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2632,Z3627⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3881,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z938,(R (R Z5321 u26 26) u90 90),Z938,Z938⟩,⟨(R u71 Z2013 71),Z7112,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2865⟩,⟨⟨(R u7 Z341 7),(R (R Z4306 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),Z5468,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2232 107),Z7387,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z548,(R (R (R Z4785 u26 26) u90 90) u93 93),Z548,Z548⟩,⟨(R (R u28 (R Z1417 u26 26) 28) u32 32),Z6445,(R (R u28 (R Z1417 u26 26) 28) u32 32),(R (R u28 (R Z1417 u26 26) 28) u32 32)⟩,⟨Z2435,Z7784,Z2435,Z2435⟩,Z3452⟩,⟨⟨(R u7 Z720 7),(R (R Z5086 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1791 u43 43),Z6897,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2658,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z780,(R (R (R Z5197 u26 26) u86 86) u90 90),Z780,Z780⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6933,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,Z2740⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4064 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z976,(R (R Z5369 u26 26) u90 90),Z976,Z976⟩,⟨(R u100 Z2068 100),Z7203,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u65 Z415 65),Z4548,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1186,Z5750,Z1186,Z1186⟩,⟨(R u107 Z2272 107),Z7498,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3318⟩,⟨⟨Z577,Z4865,Z577,Z577⟩,⟨Z1597,Z6751,Z1597,Z1597⟩,Z2487,Z3519⟩⟩,⟨⟨⟨Z35,Z3806,Z35,Z35⟩,⟨(R u65 Z840 65),(R Z5258 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1923,Z7016,Z1923,Z1923⟩,(R u62 Z2783 62)⟩,⟨⟨(R u7 Z306 7),(R Z4240 u86 86),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u116 Z1015 116),(R (R Z5395 u26 26) u90 90),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u121 Z2117 121),Z7267,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z464 u26 26),Z4684,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5838,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2310,Z7604,Z2310,Z2310⟩,Z3359⟩,⟨⟨Z605,(R (R Z4922 u78 78) u86 86),Z605,Z605⟩,⟨(R u65 Z1694 65),Z6801,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2550 121),Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z894,(R Z5300 u86 86),Z894,Z894⟩,⟨(R u7 Z1984 7),Z7064,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2848⟩,⟨⟨(R u71 Z329 71),(R (R Z4288 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1079,(R (R Z5411 u26 26) u90 90),Z1079,Z1079⟩,⟨(R (R Z2187 u110 110) u122 122),Z7328,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z519 u43 43),(R Z4754 u93 93),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1387,Z6029,Z1387,Z1387⟩,⟨Z2405,Z7677,Z2405,Z2405⟩,Z3422⟩,⟨⟨Z663,(R Z5062 u86 86),Z663,Z663⟩,⟨(R u100 Z1751 100),Z6884,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R Z2638 u52 52),Z3644⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3885,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z945,(R (R Z5325 u26 26) u90 90),Z945,Z945⟩,⟨(R u71 Z2021 71),Z7122,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2872⟩,⟨⟨(R u71 Z361 71),(R (R Z4310 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),Z5502,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2236 107),Z7417,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨Z553,(R (R Z4792 u26 26) u90 90),Z553,Z553⟩,⟨(R Z1469 u30 30),Z6497,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2440 107),Z7834,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3469⟩,⟨⟨(R u71 Z733 71),(R Z5109 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u107 (R u100 Z1799 100) 107),Z6903,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,(R u116 (R u100 Z2695 100) 116),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z790 96),(R (R (R Z5202 u26 26) u86 86) u90 90),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u100 Z1866 100),Z6953,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2758⟩,⟨⟨Z264,(R (R Z4126 u26 26) u90 90),Z264,Z264⟩,⟨(R u28 Z984 28),(R (R Z5374 u26 26) u90 90),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2072,Z7216,Z2072,Z2072⟩,(R u57 Z2938 57)⟩,⟨⟨(R u65 Z424 65),Z4576,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1205,Z5769,Z1205,Z1205⟩,⟨(R u107 (R u100 Z2276 100) 107),Z7518,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,Z3323⟩,⟨⟨Z585,Z4886,Z585,Z585⟩,⟨(R u96 (R u94 Z1635 94) 96),Z6763,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,(R (R Z2504 u110 110) u128 128),Z3531⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),(R Z5265 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,Z7024,Z1931,Z1931⟩,(R u62 Z2790 62)⟩,⟨⟨(R u7 Z316 7),(R (R Z4254 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1032,(R (R Z5399 u26 26) u90 90),Z1032,Z1032⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7294,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4716,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u28 Z1346 28),Z5850,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2320 u46 46),Z7619,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3376⟩,⟨⟨Z620,(R (R (R Z4942 u26 26) u78 78) u90 90),Z620,Z620⟩,⟨(R u65 Z1704 65),Z6812,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2566,Z3596⟩⟩,⟨⟨⟨Z87,Z3873,Z87,Z87⟩,⟨(R Z913 u86 86),(R Z5308 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u7 Z1992 7),Z7076,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2854⟩,⟨⟨(R u71 Z333 71),(R (R Z4294 u26 26) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1088,(R (R Z5415 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u107 Z2219 107),Z7364,(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u107 Z526 107),Z4767,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1391 u92 92),Z6083,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2426 u43 43),Z7718,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3428⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5077 u26 26) u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1755,Z6888,Z1755,Z1755⟩,(R u116 Z2644 116),Z3651⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z3986 u26 26) u90 90),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z958,(R (R (R Z5332 u26 26) u90 90) u93 93),Z958,Z958⟩,⟨Z2032,Z7146,Z2032,Z2032⟩,Z2877⟩,⟨⟨(R u71 Z365 71),Z4332,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),(R Z5573 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2240 107),Z7455,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3232 u64 64)⟩,⟨⟨Z557,(R (R Z4796 u26 26) u90 90),Z557,Z557⟩,⟨Z1564,Z6717,Z1564,Z1564⟩,(R u107 Z2446 107),Z3473⟩,⟨⟨(R u71 Z742 71),Z5144,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1848 100),Z6911,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u116 (R u100 Z2700 100) 116),Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32430 ok32430)
