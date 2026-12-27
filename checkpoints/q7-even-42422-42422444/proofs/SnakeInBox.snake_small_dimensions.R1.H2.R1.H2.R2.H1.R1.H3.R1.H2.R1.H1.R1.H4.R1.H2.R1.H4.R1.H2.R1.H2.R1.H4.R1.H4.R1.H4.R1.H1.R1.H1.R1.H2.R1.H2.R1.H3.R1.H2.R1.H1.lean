import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s43709 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 140754200477880) (lf 7674728322658879438870) (lf 90117)) (node (lf 2214846491) (lf 864785695515344940) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 123157785346106) (lf 14161584323) (lf 14161584323)) (node (lf 66526426882073) (lf 8265105225299742343240) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 900803498022609030) (lf 3227925) (lf 909834889216999492) (lf 900803498022609030)) (node (lf 11611185315) (lf 125353386180708) (lf 11611185315) (lf 11611185315)) (node (lf 8486466157489704943750) (lf 128658296356966) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15101321435) (lf 8486484176279750525014) (lf 15101321435) (lf 15101321435))) (node (node (lf 1812111379) (lf 3342661) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 8265105198911463276568) (lf 3288719403) (lf 3288719403)) (node (lf 100344827939109294114947084) (lf 8633913996089433210934) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927719) (lf 12348989528) (lf 7449927719) (lf 7449927719))) (node (node (lf 10330573011789929414664) (lf 3457393) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16577388711) (lf 9150485866255372320796) (lf 16577388711) (lf 16577388711)) (node (lf 1008921229322190992) (lf 8412670162993851039802) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 15906676909) (lf 8191020978444014092300) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1335431) (lf 1941725) (lf 101165405241370) (lf 1335431)) (node (lf 1318945) (lf 100064618741814) (lf 1318945) (lf 1318945)) (node (lf 55531042021381) (lf 136352327729216) (lf 55531042021381) (lf 55531042021381)) (node (lf 104576584816600607743361050) (lf 8043735291414593568844) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 918820095555379332) (lf 3490077) (lf 936856480538820676) (lf 918820095555379332)) (node (lf 127005875364007) (lf 109961363914776) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 837764096207568940) (lf 48933166948361) (lf 48933166948361)) (node (lf 53332690018337) (lf 8634085152666482901082) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 83418980732527781374738436) (lf 3293521) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450033) (lf 9150638986443679940632) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 9150485880549023481910) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1108016365720617126) (lf 828744803935240200) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 828750302635262088) (lf 3375485) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11585104750433446215706) (lf 8265123215508996046876) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 14698569875) (lf 1053944574903140410) (lf 14698569875) (lf 14698569875)) (node (lf 16040911023) (lf 7453277316283856453644) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 9463472261) (lf 17249018081) (lf 936836689329520672) (lf 9463472261)) (node (lf 106113677893785) (lf 981894678989979720) (lf 106113677893785) (lf 106113677893785)) (node (lf 125908377247941) (lf 128656551526476) (lf 125908377247941) (lf 125908377247941)) (node (lf 6241869909) (lf 8486529206778466173004) (lf 6241869909) (lf 6241869909))) (node (node (lf 1433745) (lf 3244331) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 9150359763266782461976) (lf 129204227498147) (lf 129204227498147)) (node (lf 1663051) (lf 7896125292435443646508) (lf 1663051) (lf 1663051)) (node (lf 1153045214564941984) (lf 1035951067114553440) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 14295474325) (lf 3490139) (lf 14295474325) (lf 14295474325)) (node (lf 3691405347) (lf 6862963500321660567580) (lf 3691405347) (lf 3691405347)) (node (lf 7449862223) (lf 9150548930943806783542) (lf 7449862223) (lf 7449862223)) (node (lf 59930564976683) (lf 765686709349597192) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 120409073868947) (lf 837753102634795032) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953510047) (lf 100067101294636) (lf 12953510047) (lf 12953510047)) (node (lf 990909030104334484) (lf 8412670166292385923136) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 679987) (lf 675621313871790100) (lf 679987) (lf 679987)))) (node (node (node (lf 1122439) (lf 3211529) (lf 936849888971980842) (lf 1122439)) (node (lf 2617548835) (lf 981902375571374166) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 136353804124246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 14832804045) (lf 981901274516242516) (lf 14832804045) (lf 14832804045))) (node (node (lf 3288604689) (lf 3359035) (lf 3288604689) (lf 3288604689)) (node (lf 90673421238059478307651596) (lf 8043681219631762702360) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 129207314800843) (lf 981879284283686956) (lf 129207314800843) (lf 129207314800843)) (node (lf 8634112179769926238370) (lf 675616917771436044) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 6715326495144419672198) (lf 3457381) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101167016476820) (lf 837755300114546716) (lf 101167016476820) (lf 101167016476820)) (node (lf 62128917192777) (lf 7822284280641524072506) (lf 62128917192777) (lf 62128917192777)) (node (lf 1071985919098699946) (lf 8191291192222633558024) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 85837127663780156267462668) (lf 11543830572) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1441187618913386528) (lf 109963377180726) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 135804116066455) (lf 9150620994035402981440) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 6272586621870053474326) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 155659) (lf 1007707) (lf 891795195497594902) (lf 155659)) (node (lf 6375596059) (lf 981879285827190828) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 12483166266) (lf 15235342531) (lf 15235342531)) (node (lf 66526426865737) (lf 9150566955237920948296) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 614411) (lf 3211543) (lf 108863999901766) (lf 614411)) (node (lf 15369347237) (lf 1117021359509012586) (lf 15369347237) (lf 15369347237)) (node (lf 4899528773) (lf 136355146301546) (lf 4899528773) (lf 4899528773)) (node (lf 15101321423) (lf 8486511197877514797142) (lf 15101321423) (lf 15101321423))) (node (node (lf 12013707411) (lf 3260743) (lf 12013707411) (lf 12013707411)) (node (lf 7449468971) (lf 8265123213309972791320) (lf 7449468971) (lf 7449468971)) (node (lf 121510062301387) (lf 7822284278442500816950) (lf 121510062301387) (lf 121510062301387)) (node (lf 65427854647335) (lf 5460866824533992112136) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 88520954929289) (lf 3424627) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416639129) (lf 8265060165114212745244) (lf 12416639129) (lf 12416639129)) (node (lf 5839167571) (lf 9150548933142830039098) (lf 5839167571) (lf 5839167571)) (node (lf 62129856929895) (lf 6493929530858903093260) (lf 62129856929895) (lf 62129856929895)))) (node (node (node (lf 1597603) (lf 2105591) (lf 936833390794637338) (lf 1597603)) (node (lf 53330676293661) (lf 900825487650652224) (lf 53330676293661) (lf 53330676293661)) (node (lf 112713432342723) (lf 119860189937736) (lf 112713432342723) (lf 112713432342723)) (node (lf 121510733373595) (lf 8043744298613848326220) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 385041) (lf 3244321) (lf 999913472794493008) (lf 385041)) (node (lf 1035927981531652230) (lf 119856968712216) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436416009) (lf 7822284272944942678060) (lf 5436416009) (lf 5436416009)) (node (lf 12986944728738600517712) (lf 8634103167064992415834) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10268876947) (lf 3424597) (lf 10268876947) (lf 10268876947)) (node (lf 11216124826914795126800) (lf 102265050841116) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8707854107422429315212) (lf 918834387058524214) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 6913040457) (lf 693629115311538184) (lf 6913040457) (lf 6913040457))) (node (node (lf 50031738724379) (lf 3473789) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550758555) (lf 8412724189696705167388) (lf 12550758555) (lf 12550758555)) (node (lf 48933972254741) (lf 7822320312737077985344) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856716849) (lf 936849886958714892) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 101166076330020) (lf 10000375941)) (node (lf 123708011454621) (lf 109960223391816) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670172896167502018) (lf 119860995244116) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510321741) (lf 8634112166567665778764) (lf 6510321741) (lf 6510321741))) (node (node (lf 1695879) (lf 3440941) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 819738702581776408) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829979639883) (lf 918828889500385324) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859683) (lf 1117015860944175200) (lf 1859683) (lf 1859683))) (node (node (lf 30238650343447) (lf 3277151) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466531) (lf 7822194192156302082076) (lf 1466531) (lf 1466531)) (node (lf 16040730831) (lf 9150566945342316298294) (lf 16040730831) (lf 16040730831)) (node (lf 109412288176133265261412394) (lf 891813890416492552) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 981886983818403986) (lf 963853892201398296) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12550856863) (lf 112161729380396) (lf 12550856863) (lf 12550856863)) (node (lf 52232775720983) (lf 8043744292016778559552) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023603) (lf 6493974571253223391252) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1122313) (lf 3326217) (lf 936842186887659562) (lf 1122313)) (node (lf 11476967587) (lf 1117010364392734806) (lf 11476967587) (lf 11476967587)) (node (lf 127007083520195) (lf 128657491050586) (lf 127007083520195) (lf 127007083520195)) (node (lf 1826911) (lf 8634085149367948017748) (lf 1826911) (lf 1826911))) (node (node (lf 10805715085) (lf 3506491) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292621) (lf 9150485864056349065240) (lf 97318390292621) (lf 97318390292621)) (node (lf 1053962173398221003) (lf 9150593961442522431532) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 107598678076771388835266596) (lf 909809595953266710) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7896026205551422750854) (lf 3342697) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1396146124410372118) (lf 7822284264148849655836) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 101553901350691461298454544) (lf 9150449853951027707962) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7315742797) (lf 5682263784414951669772) (lf 7315742797) (lf 7315742797))) (node (node (lf 121506840682651) (lf 13422878792) (lf 121506840682651) (lf 121506840682651)) (node (lf 17248559265) (lf 119858981978166) (lf 17248559265) (lf 17248559265)) (node (lf 1108003719927611542) (lf 7822338331533634011208) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712130791) (lf 6272631657866327261206) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 548883) (lf 1007677) (lf 936831191771381782) (lf 548883)) (node (lf 1319071) (lf 94567060602924) (lf 1319071) (lf 1319071)) (node (lf 1613893) (lf 116561118134336) (lf 1613893) (lf 1613893)) (node (lf 53332287234073) (lf 8486529204579442917448) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 81000833945388945089052676) (lf 3326231) (lf 999913478834339920) (lf 81000833945388945089052676)) (node (lf 1368103) (lf 8043483061248158040088) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 7822239236948668891180) (lf 44535120453641) (lf 44535120453641)) (node (lf 122610245099679) (lf 8634103164865969160278) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 14161207443) (lf 3195211) (lf 14161207443) (lf 14161207443)) (node (lf 1450159) (lf 8486511163792654336024) (lf 1450159) (lf 1450159)) (node (lf 121509793849485) (lf 864791191529979958) (lf 121509793849485) (lf 121509793849485)) (node (lf 135805726941383) (lf 7305541231908302716936) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 101715631349909) (lf 3408249) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711622809) (lf 8043735265026314502172) (lf 16711622809) (lf 16711622809)) (node (lf 14430150867) (lf 8412724206189379584058) (lf 14430150867) (lf 14430150867)) (node (lf 13503521126143398363182) (lf 7674521151578461880332) (lf 13503521126143398363182) (lf 13503521126143398363182)))) (node (node (node (lf 1409359877) (lf 16577847519) (lf 765699903489130528) (lf 1409359877)) (node (lf 87046201075363972919787536) (lf 1008911878707740736) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907840311491) (lf 128656283091016) (lf 125907840311491) (lf 125907840311491)) (node (lf 120410684874907) (lf 9150548943038434689100) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 647179) (lf 3162407) (lf 647179) (lf 647179)) (node (lf 58827831894059) (lf 128653061865496) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912455614601) (lf 864785693971841068) (lf 114912455614601) (lf 114912455614601)) (node (lf 123710025212113) (lf 9150621008329054142554) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 14295408787) (lf 3359063) (lf 14295408787) (lf 14295408787)) (node (lf 106114751766673) (lf 116558702215196) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465223) (lf 8265096208204882935862) (lf 5436465223) (lf 5436465223)) (node (lf 8121098341) (lf 720650713075810312) (lf 8121098341) (lf 8121098341))) (node (node (lf 85232590957989897410068490) (lf 83571943604235) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4094124061) (lf 8486529180390187106332) (lf 4094124061) (lf 4094124061)) (node (lf 102762974726246480931749908) (lf 9150485886046581620800) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007735) (lf 7674737324360576057356) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221666949) (lf 3260675) (lf 936849888703545382) (lf 13221666949)) (node (lf 123708011454609) (lf 112159246647372) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670172895966150788) (lf 128657088397396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6241755165) (lf 9150639015030982262860) (lf 6241755165) (lf 6241755165))) (node (node (lf 927837191354318982) (lf 3211569) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944578930204834) (lf 9150422813661565763608) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99740291233317385788735498) (lf 8265096202707324796972) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772459235) (lf 1053967664647323748) (lf 15772459235) (lf 15772459235))) (node (node (lf 84023517546404981246148614) (lf 3408225) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550824099) (lf 819740901605031964) (lf 12550824099) (lf 12550824099)) (node (lf 14966972615) (lf 9150611981338590085174) (lf 14966972615) (lf 14966972615)) (node (lf 131407411962059) (lf 7674728314962298044424) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 18143888236557) (lf 1035911486239457304) (lf 18143888236557) (lf 18143888236557)) (node (lf 1499311) (lf 123156845821996) (lf 1499311) (lf 1499311)) (node (lf 103367511432038939215151126) (lf 981890279399964736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135255098540210) (lf 936849887495585812) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 9740205143286557491204) (lf 3162383) (lf 882802289893998640) (lf 9740205143286557491204)) (node (lf 12013854883) (lf 119854284357639) (lf 12013854883) (lf 12013854883)) (node (lf 118211393151171) (lf 126458870415456) (lf 118211393151171) (lf 118211393151171)) (node (lf 12913153249393756520526) (lf 1026937270790029396) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 11879456905) (lf 3375425) (lf 11879456905) (lf 11879456905)) (node (lf 130304007577765) (lf 7896161310237346398232) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921925) (lf 9150611975841031946284) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307497435301) (lf 87968782680096) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 48929945346069) (lf 3457387) (lf 48929945346069) (lf 48929945346069)) (node (lf 1396180759362191382) (lf 8486367050803601473564) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 123709085573321) (lf 8412616119798322495546) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584194605) (lf 6272559594774731063308) (lf 7584194605) (lf 7584194605))) (node (node (lf 121506840682645) (lf 15033491552) (lf 121506840682645) (lf 121506840682645)) (node (lf 141300197630113) (lf 128655075131446) (lf 141300197630113) (lf 141300197630113)) (node (lf 48934106603593) (lf 8633995070778330677320) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023607) (lf 765694405930991638) (lf 2023607) (lf 2023607))))) (node (node (node (node (lf 1204357) (lf 761917) (lf 720660608680460314) (lf 1204357)) (node (lf 14966579355) (lf 954863185621057590) (lf 14966579355) (lf 14966579355)) (node (lf 55530505183301) (lf 125357211287616) (lf 55530505183301) (lf 55530505183301)) (node (lf 52232909840411) (lf 9150620998433449492552) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 95118293049477) (lf 3244315) (lf 7674737355146901635140) (lf 95118293049477)) (node (lf 10847144907794593103878) (lf 9150287705672744402968) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852101) (lf 7084387488397454164012) (lf 48933703852101) (lf 48933703852101)) (node (lf 14967038111) (lf 9150621006130030886998) (lf 14967038111) (lf 14967038111))) (node (node (lf 1220629) (lf 3178833) (lf 1220629) (lf 1220629)) (node (lf 16040452267) (lf 1026904285441196056) (lf 16040452267) (lf 16040452267)) (node (lf 121510062301325) (lf 8043681236124437119030) (lf 121510062301325) (lf 121510062301325)) (node (lf 1108016365720846534) (lf 7305577260705321746440) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 720660063086346376) (lf 3506553) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 33539064422427) (lf 954848890426392604) (lf 33539064422427) (lf 33539064422427)) (node (lf 14698602707) (lf 1026922977138868282) (lf 14698602707) (lf 14698602707)) (node (lf 131407411994799) (lf 828750301761896460) (lf 131407411994799) (lf 131407411994799)))) (node (node (node (lf 2483134469) (lf 140753999085790) (lf 101165807894560) (lf 2483134469)) (node (lf 106113677910169) (lf 1116998269764829248) (lf 106113677910169) (lf 106113677910169)) (node (lf 112713432342661) (lf 119860458373196) (lf 112713432342661) (lf 112713432342661)) (node (lf 990912328639266970) (lf 9150566957436944203852) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 647215) (lf 3309863) (lf 647215) (lf 647215)) (node (lf 90068884532267569981440010) (lf 7895981166252251250712) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 936859236700815496) (lf 8265042159511796252716) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 123709890896033) (lf 8486529217773582450784) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 117108257235077) (lf 3359067) (lf 117108257235077) (lf 117108257235077)) (node (lf 864788446912544912) (lf 126454307012636) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6375989323) (lf 8265105215404137693238) (lf 6375989323) (lf 6375989323)) (node (lf 1621357445350457416) (lf 7305658325498614562824) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 102814874558611) (lf 702645113813434392) (lf 102814874558611) (lf 102814874558611)) (node (lf 11658630518499585654812) (lf 9150620974244193681436) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 121510330671253) (lf 9150503900445091135552) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007699) (lf 6272568606372032331796) (lf 1007699) (lf 1007699)))) (node (node (node (lf 73735) (lf 3514795) (lf 891803991590617126) (lf 73735)) (node (lf 8265006124671624773776) (lf 1008922873824018516) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 56630151028807) (lf 123159664394326) (lf 56630151028807) (lf 56630151028807)) (node (lf 14832853149) (lf 963886876006727764) (lf 14832853149) (lf 14832853149))) (node (node (lf 3288473613) (lf 3359031) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 864774698855563288) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410282221763) (lf 8043744281021662281772) (lf 120410282221763) (lf 120410282221763)) (node (lf 15504007363) (lf 1117019159479058534) (lf 15504007363) (lf 15504007363))) (node (node (lf 118207768879251) (lf 3539297) (lf 118207768879251) (lf 118207768879251)) (node (lf 12013838485) (lf 7822257242551085383708) (lf 12013838485) (lf 12013838485)) (node (lf 1712209) (lf 1053942375879884854) (lf 1712209) (lf 1712209)) (node (lf 1071986469458690250) (lf 891787498916200456) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 18143888187405) (lf 954848891969896476) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223011888) (lf 11543642156) (lf 175926223011888) (lf 175926223011888)) (node (lf 118211661586583) (lf 8486529200181396406336) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 7674755343157132083220) (lf 2023543) (lf 2023543)))) (node (node (node (lf 684626317392527492) (lf 3293455) (lf 909823887658270768) (lf 684626317392527492)) (node (lf 8338730055520019054755) (lf 123154362925152) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7896134315035445444742) (lf 126459138850916) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 12913153249393488019486) (lf 1053958868554301524) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 14027202705) (lf 3522881) (lf 14027202705) (lf 14027202705)) (node (lf 1062946280693907596) (lf 8634031073187070640152) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 59928551710733) (lf 1053936878321745964) (lf 59928551710733) (lf 59928551710733)) (node (lf 1062975421309026468) (lf 936845487368699952) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 18143619751945) (lf 3285391) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107859607) (lf 7822320292945868685340) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085524113) (lf 8412634134196832010298) (lf 123709085524113) (lf 123709085524113)) (node (lf 15906726117) (lf 7305577262904345001996) (lf 15906726117) (lf 15906726117))) (node (node (lf 990879889489084556) (lf 917511) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5033730115) (lf 109963645616186) (lf 5033730115) (lf 5033730115)) (node (lf 66526963769431) (lf 8265096218100487585864) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 101165136805910) (lf 2039929) (lf 2039929)))))) (node (node (node (node (node (lf 155653) (lf 16712122552) (lf 882787996242837526) (lf 155653)) (node (lf 2214846487) (lf 900814492534374444) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 125356808634426) (lf 15235326147) (lf 15235326147)) (node (lf 53332287332425) (lf 963880278936961096) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 106507) (lf 3277077) (lf 936856486981271620) (lf 106507)) (node (lf 125905692565667) (lf 126452897808486) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 15435956326) (lf 1646665) (lf 1646665)) (node (lf 123710025162959) (lf 981902374027870294) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1812127763) (lf 3162439) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 8412679151501408124952) (lf 3288719399) (lf 3288719399)) (node (lf 100344827939107644646129676) (lf 837769593765707830) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 6912794663) (lf 114357061746768) (lf 6912794663) (lf 6912794663))) (node (node (lf 88520954929301) (lf 3482023) (lf 88520954929301) (lf 88520954929301)) (node (lf 16577388695) (lf 7822338307344378200092) (lf 16577388695) (lf 16577388695)) (node (lf 1008921229322158224) (lf 954865383100809274) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 15906480301) (lf 8781316788803793485836) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1597575) (lf 17181802716) (lf 7305793443383040573466) (lf 1597575)) (node (lf 53330676293663) (lf 1116992772206690358) (lf 53330676293663) (lf 53330676293663)) (node (lf 97926090784102505085681668) (lf 112163608428616) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 104576584825607806998102042) (lf 8265096220299510841420) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 918828891648401540) (lf 3522845) (lf 936857580050448454) (lf 918828891648401540)) (node (lf 819750800901554310) (lf 112160387203096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4899512329) (lf 9150422824656682041388) (lf 4899512329) (lf 4899512329)) (node (lf 53332689952801) (lf 1008926170815397978) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 10182981044251920580612) (lf 3342673) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737416605713) (lf 1116976278525575192) (lf 35737416605713) (lf 35737416605713)) (node (lf 8117504253868195217548) (lf 7822338321638029361206) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9076870067985174806694) (lf 7305586267904576503816) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1269787) (lf 3391869) (lf 1269787) (lf 1269787)) (node (lf 94905178115550791936065562) (lf 8412697168098940895260) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8043744303020015894674) (lf 9150639005135377612858) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1076488969238724782) (lf 792710506137124876) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 10000343173) (lf 17249018049) (lf 999887084515426336) (lf 10000343173)) (node (lf 123705863938201) (lf 1008916276754251848) (lf 123705863938201) (lf 123705863938201)) (node (lf 117111747289221) (lf 13691125836) (lf 117111747289221) (lf 117111747289221)) (node (lf 6241869901) (lf 8634103159368411021388) (lf 6241869901) (lf 6241869901))) (node (node (lf 1695889) (lf 3309867) (lf 1695889) (lf 1695889)) (node (lf 129205167038635) (lf 7822239225953552613400) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829174317131) (lf 8043699245025388494892) (lf 58829174317131) (lf 58829174317131)) (node (lf 9445746397716005126304) (lf 9150621011627589025888) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 14295408773) (lf 3539291) (lf 14295408773) (lf 14295408773)) (node (lf 3691405331) (lf 7084324429206577840156) (lf 3691405331) (lf 3691405331)) (node (lf 14027448523) (lf 8265123229802647207990) (lf 14027448523) (lf 14027448523)) (node (lf 61030076604459) (lf 7305703361494888349704) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 837756402579759250) (lf 900803497418096664) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1581239) (lf 102266124582956) (lf 1581239) (lf 1581239)) (node (lf 120960574849172) (lf 8634031095177303195712) (lf 120960574849172) (lf 120960574849172)) (node (lf 111830139851395718072385586) (lf 8781325800401094754324) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1237127) (lf 3227913) (lf 101166478983210) (lf 1237127)) (node (lf 2885984291) (lf 1008923973335646294) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 123159932829786) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 14832803997) (lf 9150566961834990714964) (lf 14832803997) (lf 14832803997))) (node (node (lf 5436088337) (lf 3391803) (lf 5436088337) (lf 5436088337)) (node (lf 90673421238057828838834188) (lf 8265042148516679974936) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 129207314768067) (lf 9150566939844758159404) (lf 129207314768067) (lf 129207314768067)) (node (lf 1876069) (lf 720652914045222924) (lf 1876069) (lf 1876069))) (node (node (lf 7895918115861830975622) (lf 3506533) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11946721428) (lf 9150422815860589019164) (lf 11946721428) (lf 11946721428)) (node (lf 101553310987325458780586000) (lf 7896071256936496496698) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941613) (lf 999873890375893000) (lf 1941613) (lf 1941613))) (node (node (lf 85837127663781805736230924) (lf 12214919222) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12953526449) (lf 112162400469046) (lf 12953526449) (lf 12953526449)) (node (lf 1108007568553951430) (lf 1053947873438023744) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986798647) (lf 6493974572352735019030) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 286731) (lf 1007675) (lf 8191246163922941165590) (lf 286731)) (node (lf 6375596055) (lf 1008900883591462956) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 136351925076026) (lf 14161633475) (lf 14161633475)) (node (lf 48933972287513) (lf 8634085142770878251080) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 1155085) (lf 3227927) (lf 936859785516154954) (lf 1155085)) (node (lf 125905692565637) (lf 136348502524016) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 16643981424) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101321375) (lf 1008923971792142422) (lf 15101321375) (lf 15101321375))) (node (node (lf 14161191059) (lf 3293511) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 8412697165899917639704) (lf 7449468967) (lf 7449468967)) (node (lf 114912724082829) (lf 7896071254737473241142) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407143526599) (lf 6051162634893771505672) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 101715631349911) (lf 3506547) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115288719513) (lf 8412634117704157593628) (lf 106115288719513) (lf 106115288719513)) (node (lf 6107603027) (lf 8634058113476532584506) (lf 6107603027) (lf 6107603027)) (node (lf 13503521126143666995246) (lf 7231799293808627335180) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 873787397950718084) (lf 17248936159) (lf 999883785980543002) (lf 873787397950718084)) (node (lf 53330676293657) (lf 954868683179196480) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111478853827) (lf 123158724870216) (lf 117111478853827) (lf 117111478853827)) (node (lf 122610245066955) (lf 8265105227498765598796) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 647185) (lf 3277089) (lf 1071971067906162768) (lf 647185)) (node (lf 8486322024707295297670) (lf 123155503644696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973286921) (lf 7896071249239915102252) (lf 5973286921) (lf 5973286921)) (node (lf 12986944728738600517664) (lf 1026940569324912730) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 117108257235091) (lf 3473749) (lf 117108257235091) (lf 117108257235091)) (node (lf 11216124835161333678096) (lf 105563585773596) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8707854109071898083468) (lf 9150503894947532996662) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121098343) (lf 6493974564656153624584) (lf 8121098343) (lf 8121098343))) (node (node (lf 85231410240267290920763402) (lf 3506557) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 102816283967642) (lf 8486511165991677591580) (lf 102816283967642) (lf 102816283967642)) (node (lf 102762974726248130400632900) (lf 8043681241621995257920) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194609) (lf 101164465717260) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 11074117765) (lf 3195139) (lf 882795692824231972) (lf 11074117765)) (node (lf 106113677861009) (lf 109958679560203) (lf 106113677861009) (lf 106113677861009)) (node (lf 7822338331541218279556) (lf 123159530176596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510321693) (lf 1035940071998275660) (lf 6510321693) (lf 6510321693))) (node (node (lf 1433759) (lf 3457325) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 9150404799263056248856) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 99739700883462732043010058) (lf 9150503889449974857772) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7181475939) (lf 8634112179761805312100) (lf 7181475939) (lf 7181475939))) (node (node (lf 47832447000599) (lf 3318163) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466515) (lf 774704905331245084) (lf 1466515) (lf 1466515)) (node (lf 13893198023) (lf 1008906379606097974) (lf 13893198023) (lf 13893198023)) (node (lf 109412288167125515646877738) (lf 936849886690279432) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 981886983952621714) (lf 981868290710913048) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1532087) (lf 116559775957036) (lf 1532087) (lf 1532087)) (node (lf 48934106488855) (lf 8634040102376557953088) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 828750302298767380) (lf 1859795) (lf 1859795)))) (node (node (node (lf 9739988966106397196292) (lf 3178765) (lf 936849889374634032) (lf 9739988966106397196292)) (node (lf 12013838499) (lf 1008926172358901850) (lf 12013838499) (lf 12013838499)) (node (lf 118211393167559) (lf 14630649946) (lf 118211393167559) (lf 118211393167559)) (node (lf 53332690034775) (lf 1008922872280514644) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 11879456909) (lf 3522875) (lf 11879456909) (lf 11879456909)) (node (lf 95119232770189) (lf 7822338305145354944536) (lf 95119232770189) (lf 95119232770189)) (node (lf 1053962173263995074) (lf 8486529189186280128556) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 130307497681093) (lf 82471224541206) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1253401) (lf 3359083) (lf 1253401) (lf 1253401)) (node (lf 1396180759362289702) (lf 7896071240443822080028) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 101553901350691461164236816) (lf 7527172404258653405242) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7315742765) (lf 5903624713299868942348) (lf 7315742765) (lf 7315742765))) (node (node (lf 86322065875085) (lf 14228185172) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115288670369) (lf 123157516910646) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108007568553853078) (lf 8043699260418551283784) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130775) (lf 6493992586751244533782) (lf 16712130775) (lf 16712130775))))) (node (node (node (node (lf 548899) (lf 958525) (lf 999881586957287446) (lf 548899)) (node (lf 14966595743) (lf 94565516541963) (lf 14966595743) (lf 14966595743)) (node (lf 46734412128323) (lf 117660629778496) (lf 46734412128323) (lf 46734412128323)) (node (lf 66526963769369) (lf 1026930673720262728) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 95118293082253) (lf 3490073) (lf 1071971072872398928) (lf 95118293082253)) (node (lf 30239724199971) (lf 8412417942723020161048) (lf 30239724199971) (lf 30239724199971)) (node (lf 5973286983) (lf 8043600165833586163756) (lf 5973286983) (lf 5973286983)) (node (lf 14967070927) (lf 1026938370301657174) (lf 14967070927) (lf 14967070927))) (node (node (lf 12013756563) (lf 3342667) (lf 12013756563) (lf 12013756563)) (node (lf 16040468655) (lf 1008889886931681304) (lf 16040468655) (lf 16040468655)) (node (lf 121510062301381) (lf 9150449851752004452406) (lf 121510062301381) (lf 121510062301381)) (node (lf 135805726941351) (lf 630578720528236552) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 101715094446217) (lf 3424633) (lf 101715094446217) (lf 101715094446217)) (node (lf 136902151184537) (lf 8265096193911231774748) (lf 136902151184537) (lf 136902151184537)) (node (lf 14698586323) (lf 1008908578629353530) (lf 14698586323) (lf 14698586323)) (node (lf 13503516619794991923246) (lf 675616915825278988) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 2483101701) (lf 2023663) (lf 792721501253402656) (lf 2483101701)) (node (lf 88521357631641) (lf 1035933476472012864) (lf 88521357631641) (lf 88521357631641)) (node (lf 125908377182403) (lf 13422690376) (lf 125908377182403) (lf 125908377182403)) (node (lf 999920078253867210) (lf 8265123241897275113548) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 385031) (lf 3211559) (lf 385031) (lf 385031)) (node (lf 58827831861283) (lf 10201464856) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912455598217) (lf 9150449846254446313516) (lf 114912455598217) (lf 114912455598217)) (node (lf 141302345490641) (lf 1053962167089184858) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 10537345173) (lf 3408215) (lf 10537345173) (lf 10537345173)) (node (lf 864788446912544912) (lf 119857237147676) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6376005711) (lf 954863184077553718) (lf 6376005711) (lf 6376005711)) (node (lf 7584129097) (lf 6272631650169745866760) (lf 7584129097) (lf 7584129097))) (node (node (lf 87421711769747) (lf 1105931) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362575917) (lf 1026906484464451612) (lf 4362575917) (lf 4362575917)) (node (lf 102762974726248130400518164) (lf 7822338327135587500096) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974947) (lf 891789697939456012) (lf 974947) (lf 974947)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 101166210547750) (lf 13221798021)) (node (lf 7084274890716363292816) (lf 1117004866834595916) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8412670172896167501956) (lf 14227996756) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15101305051) (lf 1117004865827897420) (lf 15101305051) (lf 15101305051))) (node (node (lf 1187857) (lf 3244337) (lf 1187857) (lf 1187857)) (node (lf 1053944579064422562) (lf 7822284261949826400280) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 113813212455107) (lf 8634031084182186917932) (lf 113813212455107) (lf 113813212455107)) (node (lf 15369789635) (lf 9150639028225121796196) (lf 15369789635) (lf 15369789635))) (node (node (lf 84023517546408279781031942) (lf 3440993) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824083) (lf 7084387479601361141788) (lf 12550824083) (lf 12550824083)) (node (lf 16040714439) (lf 8634112154473037873206) (lf 16040714439) (lf 16040714439)) (node (lf 131407411962027) (lf 882780299661443080) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 33537319477275) (lf 83571944325144) (lf 33537319477275) (lf 33537319477275)) (node (lf 1499295) (lf 125355869110316) (lf 1499295) (lf 1499295)) (node (lf 103367511405016791359471638) (lf 9150566950839874437184) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 991349) (lf 101165002588180) (lf 991349) (lf 991349)))) (node (node (node (lf 9740205143287027277830) (lf 3211535) (lf 7674737344151785357360) (lf 9740205143287027277830)) (node (lf 15235080355) (lf 119855828041818) (lf 15235080355) (lf 15235080355)) (node (lf 127007486173379) (lf 128657893703776) (lf 127007486173379) (lf 127007486173379)) (node (lf 105784551419033653416149022) (lf 9150611997831264501844) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 14026940553) (lf 3408193) (lf 14026940553) (lf 14026940553)) (node (lf 130303739076749) (lf 8043735262827291246616) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921869) (lf 8634112148975479734316) (lf 44535388921869) (lf 44535388921869)) (node (lf 129757741859012) (lf 87969185333280) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 18143619768329) (lf 3539307) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107957911) (lf 864776897878818844) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556937) (lf 900822187572265018) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315693645) (lf 6493920523659648335884) (lf 7315693645) (lf 7315693645))) (node (node (lf 121506840682637) (lf 15301927012) (lf 121506840682637) (lf 121506840682637)) (node (lf 1153027619828400288) (lf 12214730806) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 66526426882133) (lf 918844282663174216) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 828759098526138390) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1335429) (lf 14020074998952721350716) (lf 6494019610548032061466) (lf 1335429)) (node (lf 1302679) (lf 963870384875814966) (lf 1302679) (lf 1302679)) (node (lf 55531042054213) (lf 126456722931776) (lf 55531042054213) (lf 55531042054213)) (node (lf 104576584825608357357961290) (lf 1053952271484534856) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 112710479093893) (lf 3277083) (lf 891820484265033796) (lf 112710479093893)) (node (lf 10847144912193109417990) (lf 94568200896536) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436416069) (lf 7379535393577343860780) (lf 5436416069) (lf 5436416069)) (node (lf 8265145767599913156766) (lf 1053959968065929302) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 46731190542357) (lf 3211601) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433767) (lf 9150611964845915668504) (lf 1433767) (lf 1433767)) (node (lf 130306155323533) (lf 8265042165009354391606) (lf 130306155323533) (lf 130306155323533)) (node (lf 1108016365720846502) (lf 7674512142180183867400) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 828750302635278484) (lf 3539321) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 32439015923739) (lf 9150539909450900865052) (lf 32439015923739) (lf 32439015923739)) (node (lf 14430134467) (lf 9150611983537613340730) (lf 14430134467) (lf 14430134467)) (node (lf 16040943823) (lf 720652912099065868) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 2483200005) (lf 2105593) (lf 882793493800976416) (lf 2483200005)) (node (lf 123705863954585) (lf 918844284206678088) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377215173) (lf 123158993305676) (lf 125908377215173) (lf 125908377215173)) (node (lf 999919527894007962) (lf 8412724216084984234060) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 81605370723245044590002182) (lf 3326247) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102816082665643) (lf 8264916047727113371672) (lf 102816082665643) (lf 102816082665643)) (node (lf 110514207752328) (lf 8633977040986658373676) (lf 110514207752328) (lf 110514207752328)) (node (lf 141302345375905) (lf 8634103170363527299168) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 14295441557) (lf 3391835) (lf 14295441557) (lf 14295441557)) (node (lf 105564995960976) (lf 128653330300956) (lf 105564995960976) (lf 105564995960976)) (node (lf 7449731147) (lf 8486466144289054965814) (lf 7449731147) (lf 7449731147)) (node (lf 1621361843396968520) (lf 747672310840082440) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 120407060603027) (lf 10201653272) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953542831) (lf 1053928082228723740) (lf 12953542831) (lf 12953542831)) (node (lf 120960574963908) (lf 7896161332227578953792) (lf 120960574963908) (lf 120960574963908)) (node (lf 1007667) (lf 6493929535256949604372) (lf 1007667) (lf 1007667)))) (node (node (node (lf 188423) (lf 3547567) (lf 999890383050309670) (lf 188423)) (node (lf 8265006124671624741008) (lf 1026937272333533268) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 56630687899719) (lf 125358687682646) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101305045) (lf 9150548947436481200212) (lf 15101305045) (lf 15101305045))) (node (node (lf 2214731785) (lf 3408183) (lf 2214731785) (lf 2214731785)) (node (lf 24741897609229) (lf 9150449835259330035736) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206375243971) (lf 963864885774172204) (lf 129206375243971) (lf 129206375243971)) (node (lf 15504007331) (lf 1117021358502314090) (lf 15504007331) (lf 15504007331))) (node (node (lf 118208171548823) (lf 3375461) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416491669) (lf 7896044218846057807900) (lf 12416491669) (lf 12416491669)) (node (lf 53331750395977) (lf 9150639002936354357302) (lf 53331750395977) (lf 53331750395977)) (node (lf 1071986469458690218) (lf 8191246156226359771144) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 33537319477269) (lf 963856091224653852) (lf 33537319477269) (lf 33537319477269)) (node (lf 175926223011872) (lf 136350985551916) (lf 175926223011872) (lf 175926223011872)) (node (lf 135804653068487) (lf 1026926275673751616) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147495) (lf 909808494495481876) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 7379382255801213173892) (lf 3326223) (lf 936845485422542896) (lf 7379382255801213173892)) (node (lf 1351717) (lf 1117015861950873696) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 128658162139236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 12913148743045081579550) (lf 9150639019429028773972) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 7674638256168252833928) (lf 3547567) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1062944631225090188) (lf 954846691403137048) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162629) (lf 9150638997438796218412) (lf 59928820162629) (lf 59928820162629)) (node (lf 129757741613220) (lf 96765278355504) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 48929945329673) (lf 3309935) (lf 48929945329673) (lf 48929945329673)) (node (lf 12282388647) (lf 8043681221830785957916) (lf 12282388647) (lf 12282388647)) (node (lf 1008921229322191048) (lf 918836586081779770) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 15906726093) (lf 7453151215494289850380) (lf 15906726093) (lf 15906726093))) (node (node (lf 990878240020267148) (lf 1106032) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033746499) (lf 116560715481146) (lf 5033746499) (lf 5033746499)) (node (lf 53332287348761) (lf 8634031099575349706824) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693419988264583256) (lf 1071957876451164182) (lf 1693419988264583256) (lf 1693419988264583256)))))) (node (node (node (node (node (lf 286725) (lf 17181909176) (lf 7453376400973216923670) (lf 286725)) (node (lf 6375612447) (lf 954857688062918700) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 126456320278586) (lf 13624729795) (lf 13624729795)) (node (lf 66526963769429) (lf 9150548940839411433544) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 221195) (lf 3326229) (lf 107764488273988) (lf 221195)) (node (lf 15369281699) (lf 1117019160485757030) (lf 15369281699) (lf 15369281699)) (node (lf 44535120453701) (lf 136354877866086) (lf 44535120453701) (lf 44535120453701)) (node (lf 15101321431) (lf 9150566962934502342742) (lf 15101321431) (lf 15101321431))) (node (node (lf 10134659219) (lf 3211591) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 963853890657894424) (lf 7449485359) (lf 7449485359)) (node (lf 100344827939109294114897932) (lf 9150422830154240180278) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 56631493189671) (lf 114357464399952) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 84122774184073) (lf 3359091) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076626847213796245654) (lf 7896125283639350624284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008921229187940496) (lf 9150539925943575281722) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1067481769849749676) (lf 6051207673089068548108) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 1335443) (lf 17249001711) (lf 7674737332057157451802) (lf 1335443)) (node (lf 35736342732825) (lf 963872583899070522) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926681079912863791333380) (lf 116561655005256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122610379350219) (lf 954875278705459276) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 918828892453707908) (lf 3178785) (lf 999907975236354118) (lf 918828892453707908)) (node (lf 1035923583015338118) (lf 116558433779736) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973352521) (lf 7379562415175108132908) (lf 5973352521) (lf 5973352521)) (node (lf 53332555800657) (lf 9150593986731289870426) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 10182981046451145187332) (lf 3375445) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 62126769446957) (lf 94568469331996) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707800064226900869260) (lf 8043699250522946633782) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584145509) (lf 675614716802023432) (lf 7584145509) (lf 7584145509))) (node (node (lf 32437673631771) (lf 3416479) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550824107) (lf 981870488190664732) (lf 12550824107) (lf 12550824107)) (node (lf 1744981) (lf 1116994970223247418) (lf 1744981) (lf 1744981)) (node (lf 7584211025) (lf 882806691430170636) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 11074084997) (lf 17248821441) (lf 765702102512386084) (lf 11074084997)) (node (lf 106113677893777) (lf 1026930675263766600) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907840311429) (lf 136353133035596) (lf 125907840311429) (lf 125907840311429)) (node (lf 6241869853) (lf 1026932872743518284) (lf 6241869853) (lf 6241869853))) (node (node (lf 1302663) (lf 3375405) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 7896026202248525037592) (lf 129204361715875) (lf 129204361715875)) (node (lf 58829040083011) (lf 8412634126500250615852) (lf 58829040083011) (lf 58829040083011)) (node (lf 1153045214564843680) (lf 1053965465624068192) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 7822122132367603810436) (lf 3162463) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1499315) (lf 7379472334386467536924) (lf 1499315) (lf 1499315)) (node (lf 14027448519) (lf 8634058111277509328950) (lf 14027448519) (lf 14027448519)) (node (lf 109412288176133265261609034) (lf 792708307113869320) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 981871590655615122) (lf 918817895927611416) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1581231) (lf 105564659515436) (lf 1581231) (lf 1581231)) (node (lf 1761367) (lf 954868681635692608) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 828747003763834900) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1368199) (lf 3260681) (lf 882798991359115306) (lf 1368199)) (node (lf 2886000675) (lf 1026938371845161046) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 125358956118106) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 14832738461) (lf 8412724220483030745172) (lf 14832738461) (lf 14832738461))) (node (node (lf 5436219409) (lf 3440955) (lf 5436219409) (lf 5436219409)) (node (lf 90673421238059478307602444) (lf 8486403077401597247512) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 981897982156300482) (lf 8634085127377715462188) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7315693637) (lf 720652914447876108) (lf 7315693637) (lf 7315693637))) (node (node (lf 7896026202252887867526) (lf 3228009) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12349374612) (lf 7379562406379015110684) (lf 12349374612) (lf 12349374612)) (node (lf 101553901283135817486237712) (lf 8412580091001303466042) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584194667) (lf 1071931485487562760) (lf 7584194667) (lf 7584194667))) (node (node (lf 88521223397525) (lf 12483354682) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526433) (lf 116560447045686) (lf 12953526433) (lf 12953526433)) (node (lf 999917328870719638) (lf 9150639008433912496192) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986667575) (lf 828750302432985110) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 548875) (lf 1007725) (lf 7674755344256643710998) (lf 548875)) (node (lf 10805829787) (lf 1053936879865249836) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 109964048269376) (lf 15235375299) (lf 15235375299)) (node (lf 66526426865689) (lf 1008916275210747976) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 42334217805837) (lf 3277079) (lf 111063023157322) (lf 42334217805837)) (node (lf 15369281669) (lf 85772107743256) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852103) (lf 7084369473998944649260) (lf 48933703852103) (lf 48933703852103)) (node (lf 122610245099727) (lf 9150593984532266614870) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 10403111059) (lf 3342663) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 981868289167409176) (lf 11879702699) (lf 11879702699)) (node (lf 121509793849541) (lf 8043645207327418089526) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407143526567) (lf 6272523563778688778248) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 101715094462601) (lf 3252619) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526425) (lf 918820093407363100) (lf 12953526425) (lf 12953526425)) (node (lf 6107619411) (lf 981886980865081402) (lf 6107619411) (lf 6107619411)) (node (lf 110620845065368920025317422) (lf 7305586270103599759372) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 1089541) (lf 2105583) (lf 738678305724858400) (lf 1089541)) (node (lf 87045020344130017658339344) (lf 963875882433953856) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907571876035) (lf 125357748158536) (lf 125907571876035) (lf 125907571876035)) (node (lf 122610245066907) (lf 8486466156383682871372) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 253963) (lf 3195173) (lf 253963) (lf 253963)) (node (lf 1400875) (lf 125354526933016) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 8412580083304722071596) (lf 114912455614661) (lf 114912455614661)) (node (lf 12986944728738600452128) (lf 9150612001129799385178) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 10537312403) (lf 3490133) (lf 10537312403) (lf 10537312403)) (node (lf 11216124835161333661712) (lf 109961632350236) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1695823) (lf 7896161326730020814902) (lf 1695823) (lf 1695823)) (node (lf 7584145481) (lf 828750301493461000) (lf 7584145481) (lf 7584145481))) (node (node (lf 85232590831888008332066826) (lf 3539325) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362575931) (lf 1008892085954936860) (lf 4362575931) (lf 4362575931)) (node (lf 102762974726248130400632852) (lf 8265042170506912530496) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7583965233) (lf 7305793435686459179020) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 13221601413) (lf 3227907) (lf 7674737337554715590692) (lf 13221601413)) (node (lf 123705863905425) (lf 1117002667811340360) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412634141899923931268) (lf 125358553464916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6241820749) (lf 9150621000632472748108) (lf 6241820749) (lf 6241820749))) (node (node (lf 1695903) (lf 3522861) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 7379535382582227583000) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 99740291179273090748661770) (lf 7896161321232462676012) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181492323) (lf 1035953266137808996) (lf 7181492323) (lf 7181492323))) (node (node (lf 84022336846697872777953286) (lf 3342687) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388643) (lf 9150359765465805717532) (lf 12282388643) (lf 12282388643)) (node (lf 14966972619) (lf 9150593966940080570422) (lf 14966972619) (lf 14966972619)) (node (lf 131407546245323) (lf 101164197281800) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1286173) (lf 1008889888475185176) (lf 1286173) (lf 1286173)) (node (lf 1532079) (lf 117659287601196) (lf 1532079) (lf 1532079)) (node (lf 52232641470535) (lf 963875880890449984) (lf 52232641470535) (lf 52232641470535)) (node (lf 1859763) (lf 720657310145576980) (lf 1859763) (lf 1859763)))) (node (node (node (lf 79791760533807327459983364) (lf 3195149) (lf 101166881636400) (lf 79791760533807327459983364)) (node (lf 15235063971) (lf 1026940570868416602) (lf 15235063971) (lf 15235063971)) (node (lf 127007486189767) (lf 136354072559706) (lf 127007486189767) (lf 127007486189767)) (node (lf 53332690034767) (lf 9150593983432754987092) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 14026940557) (lf 3309885) (lf 14026940557) (lf 14026940557)) (node (lf 130303739125925) (lf 918817894384107544) (lf 130303739125925) (lf 130303739125925)) (node (lf 1053962173398212802) (lf 8634103141776224976940) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 130307497681061) (lf 82471627194390) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 18143619768341) (lf 3391851) (lf 18143619768341) (lf 18143619768341)) (node (lf 1396180759362289686) (lf 8043645193033766928412) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 114912858317001) (lf 7822320309438543102010) (lf 114912858317001) (lf 114912858317001)) (node (lf 7584194661) (lf 6051198665889813790732) (lf 7584194661) (lf 7584194661))) (node (node (lf 121506572230797) (lf 14362402902) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197695665) (lf 125356540198966) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076798001593970114710) (lf 8265060189303468556360) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023655) (lf 7305658333195195957270) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 77978150488493595035746308) (lf 893021) (lf 1071939182068957206) (lf 77978150488493595035746308)) (node (lf 10671579287) (lf 1116987274648551468) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021443) (lf 119859653066816) (lf 55531042021443) (lf 55531042021443)) (node (lf 66526426767385) (lf 9150611991234194735176) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 112710479126669) (lf 3522841) (lf 122058139484248) (lf 112710479126669)) (node (lf 56628540203047) (lf 8486204919017992585240) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 819749697698054188) (lf 48933166964745) (lf 48933166964745)) (node (lf 14967070879) (lf 9150611998930776129622) (lf 14967070879) (lf 14967070879))) (node (node (lf 14161240211) (lf 3457357) (lf 14161240211) (lf 14161240211)) (node (lf 11745452199) (lf 9150593950447406153752) (lf 11745452199) (lf 11745452199)) (node (lf 130306155323589) (lf 7527172402059630149686) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407143297191) (lf 6493920521460625080328) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 101715631349897) (lf 3449251) (lf 101715631349897) (lf 101715631349897)) (node (lf 1116998273120780440) (lf 8412670146501176623132) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14295916739) (lf 9150593969139103825978) (lf 14295916739) (lf 14295916739)) (node (lf 16040943847) (lf 828747003226963980) (lf 16040943847) (lf 16040943847)))) (node (node (node (lf 4630585349) (lf 2023647) (lf 891813892027105312) (lf 4630585349)) (node (lf 106113677910173) (lf 1053947874981527616) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111747322053) (lf 136352864600136) (lf 117111747322053) (lf 117111747322053)) (node (lf 999920078253867162) (lf 8634058123372137234508) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 385055) (lf 3227943) (lf 385055) (lf 385055)) (node (lf 90067113590792198824411146) (lf 136349643374616) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114362699792580) (lf 7527172396562072010796) (lf 114362699792580) (lf 114362699792580)) (node (lf 123710025113761) (lf 9150639022727563657306) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 117108525703317) (lf 3424599) (lf 117108525703317) (lf 117108525703317)) (node (lf 105564995961004) (lf 123155772080156) (lf 105564995961004) (lf 105564995961004)) (node (lf 7449747535) (lf 9150539923744552026166) (lf 7449747535) (lf 7449747535)) (node (lf 8121000009) (lf 6493992579054663139336) (lf 8121000009) (lf 8121000009))) (node (node (lf 102815008792731) (lf 117656804573195) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362575901) (lf 9150611967044938924060) (lf 4362575901) (lf 4362575901)) (node (lf 121510330785941) (lf 8043699256020504772672) (lf 121510330785941) (lf 121510330785941)) (node (lf 974931) (lf 8191246158425383026700) (lf 974931) (lf 974931)))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 882796792335859750) (lf 7231862348606289805445)) (node (lf 8264866511433774596240) (lf 963886877550231636) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1630279) (lf 136353669906516) (lf 1630279) (lf 1630279)) (node (lf 14832853205) (lf 8265105231896812109908) (lf 14832853205) (lf 14832853205))) (node (node (lf 1140957193) (lf 3309873) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 7896071238244798824472) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 954857686519414828) (lf 120410416455883) (lf 120410416455883)) (node (lf 15369789603) (lf 1117018059967430756) (lf 15369789603) (lf 15369789603))) (node (node (lf 87421443301523) (lf 3490145) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416606373) (lf 7379535384781250838556) (lf 12416606373) (lf 12416606373)) (node (lf 16040845519) (lf 1035927977370370102) (lf 16040845519) (lf 16040845519)) (node (lf 131407411765419) (lf 7453376393276635529224) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 15944730714125) (lf 1116976279532273688) (lf 15944730714125) (lf 15944730714125)) (node (lf 864793395251757214) (lf 126455380754476) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 122609976631495) (lf 1008911877164236864) (lf 122609976631495) (lf 122609976631495)) (node (lf 958565) (lf 7674737328758622568468) (lf 958565) (lf 958565)))) (node (node (node (lf 110511187370117) (lf 3244303) (lf 891809489148756016) (lf 110511187370117)) (node (lf 12013887651) (lf 119854284357643) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 15033303136) (lf 127008023044291) (lf 127008023044291)) (node (lf 12913153249393756520478) (lf 1035944470044786772) (lf 12913153249393756520478) (lf 12913153249393756520478))) (node (node (lf 11879587985) (lf 3440961) (lf 11879587985) (lf 11879587985)) (node (lf 792728653582860428) (lf 8265096191712208519192) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 59928551710789) (lf 1035922479812231212) (lf 59928551710789) (lf 59928551710789)) (node (lf 129757741858980) (lf 1071944680097038368) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 48930482233367) (lf 3162479) (lf 48930482233367) (lf 48930482233367)) (node (lf 12416639143) (lf 9150449837458353291292) (lf 12416639143) (lf 12416639143)) (node (lf 114912724066449) (lf 9150485882748046737466) (lf 114912724066449) (lf 114912724066449)) (node (lf 7315693613) (lf 828743704692031500) (lf 7315693613) (lf 7315693613))) (node (node (lf 720662262378037388) (lf 15436144742) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1597507) (lf 136351656640566) (lf 1597507) (lf 1597507)) (node (lf 48934106603545) (lf 9150503904843137646664) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577781943) (lf 792716003695263766) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1597573) (lf 2105581) (lf 792718202718519322) (lf 1597573)) (node (lf 14966579351) (lf 981884783385329718) (lf 14966579351) (lf 14966579351)) (node (lf 55531042086981) (lf 128655746220096) (lf 55531042086981) (lf 55531042086981)) (node (lf 104576584825608357357961242) (lf 9150639012831959007304) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 112711552966797) (lf 3326235) (lf 8191246189211708604484) (lf 112711552966797)) (node (lf 88859811120685952352403462) (lf 100065759117336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 8264979109117012951084) (lf 44535120437257) (lf 44535120437257)) (node (lf 1843297) (lf 9150639020528540401750) (lf 1843297) (lf 1843297))) (node (node (lf 46731190509573) (lf 3244369) (lf 46731190509573) (lf 46731190509573)) (node (lf 16040452263) (lf 9150620972045170425880) (lf 16040452263) (lf 16040452263)) (node (lf 121509793800333) (lf 8633977046484216512566) (lf 121509793800333) (lf 121509793800333)) (node (lf 1071983720075411622) (lf 666607517547266056) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 828746454143238280) (lf 3187075) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11585104750433446281258) (lf 963856089681149980) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14430134419) (lf 1035930176393625658) (lf 14430134419) (lf 14430134419)) (node (lf 16040943791) (lf 738667310608580620) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 4630683653) (lf 2105569) (lf 891800693055733792) (lf 4630683653)) (node (lf 123708011454623) (lf 954873081225707592) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853765) (lf 125358016593996) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810525) (lf 1008918474234003532) (lf 1810525) (lf 1810525))) (node (node (lf 1187975) (lf 3162411) (lf 1187975) (lf 1187975)) (node (lf 129204361732267) (lf 8633850929201975492632) (lf 129204361732267) (lf 129204361732267)) (node (lf 114362699792520) (lf 900814490990870572) (lf 114362699792520) (lf 114362699792520)) (node (lf 1153045214564942032) (lf 1026943867859796064) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10537312389) (lf 3440987) (lf 10537312389) (lf 10537312389)) (node (lf 105564995944592) (lf 10469900316) (lf 105564995944592) (lf 105564995944592)) (node (lf 6375989319) (lf 8634040096878999814198) (lf 6375989319) (lf 6375989319)) (node (lf 1621361844068073544) (lf 6494019600652427411464) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 120409073885339) (lf 774702707851493400) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953542815) (lf 9150638988642703196188) (lf 12953542815) (lf 12953542815)) (node (lf 120960574963860) (lf 8043735284817523802176) (lf 120960574963860) (lf 120960574963860)) (node (lf 811091) (lf 828744804740546580) (lf 811091) (lf 811091)))) (node (node (node (lf 319495) (lf 3383707) (lf 7305703380186586021930) (lf 319495)) (node (lf 8265006124671490523280) (lf 116557293158484) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 98530627489893313900199942) (lf 126458199326806) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101305037) (lf 8265123246295321624660) (lf 15101305037) (lf 15101305037))) (node (node (lf 3288473609) (lf 3424567) (lf 3288473609) (lf 3288473609)) (node (lf 26941055082509) (lf 7822320290746845429784) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314784459) (lf 9150548925446248644652) (lf 129207314784459) (lf 129207314784459)) (node (lf 15772442819) (lf 666609718516678668) (lf 15772442819) (lf 15772442819))) (node (node (lf 118209782161559) (lf 3391845) (lf 118209782161559) (lf 118209782161559)) (node (lf 12349489316) (lf 8264979100320919928860) (lf 12349489316) (lf 12349489316)) (node (lf 62127843418185) (lf 1116992771199991862) (lf 62127843418185) (lf 62127843418185)) (node (lf 1071986469458493610) (lf 909801897425715208) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 85837127663781805736280084) (lf 85770967580700) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1441187618913386528) (lf 102266795671606) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 122609976533143) (lf 9150611986836148224064) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147479) (lf 936830092259754004) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 900799099506311300) (lf 3178773) (lf 999895880608448560) (lf 900799099506311300)) (node (lf 1315075282931302404) (lf 1117015860944044043) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 8486466154191170060422) (lf 15301738596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123710025195735) (lf 1117009263874408532) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1204243) (lf 3195205) (lf 1204243) (lf 1204243)) (node (lf 1062946280693858444) (lf 9150539907251877609496) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535388872717) (lf 1116987273641852972) (lf 44535388872717) (lf 44535388872717)) (node (lf 1892455) (lf 114361558278224) (lf 1892455) (lf 1892455))) (node (node (lf 48930482233353) (lf 3342703) (lf 48930482233353) (lf 48930482233353)) (node (lf 12282388631) (lf 8265042150715703230492) (lf 12282388631) (lf 12282388631)) (node (lf 8265082710607389065360) (lf 9150503897146556252218) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 15906726061) (lf 7674512144379207122956) (lf 15906726061) (lf 15906726061))) (node (node (lf 990879889489035404) (lf 16644104312) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13356277955) (lf 117660227125306) (lf 13356277955) (lf 13356277955)) (node (lf 66526426882121) (lf 9150539933640156676168) (lf 66526426882121) (lf 66526426882121)) (node (lf 17181909238) (lf 7305793441184017317910) (lf 17181909238) (lf 17181909238)))))) (node (node (node (node (node (lf 548869) (lf 1007723) (lf 7674737329858134196246) (lf 548869)) (node (lf 2080595991) (lf 963864887317676076) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 128655343566906) (lf 14161600707) (lf 14161600707)) (node (lf 53332287332377) (lf 981894677446475848) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 352267) (lf 3162391) (lf 936857586492899398) (lf 352267)) (node (lf 11611185285) (lf 128651921064042) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964805) (lf 15704391786) (lf 48933166964805) (lf 48933166964805)) (node (lf 123710025162911) (lf 8412724221582542372950) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 10403094675) (lf 3227975) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 9150548914451132366872) (lf 3154468903) (lf 3154468903)) (node (lf 114912724082885) (lf 7527136373262611120182) (lf 114912724082885) (lf 114912724082885)) (node (lf 61029808136231) (lf 130850138996824) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 101715094462613) (lf 3391859) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526455) (lf 8043699236229295472668) (lf 12953526455) (lf 12953526455)) (node (lf 1728595) (lf 963872582355566650) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 6272568601973985820684) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1597587) (lf 17249001695) (lf 891797394520850458) (lf 1597587)) (node (lf 53328528777241) (lf 102263641997370) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926681115941660810297348) (lf 117661166649416) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 122610379350171) (lf 9150539935839179931724) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 253969) (lf 3211553) (lf 999910174259609674) (lf 253969)) (node (lf 1035927981061849222) (lf 117657945423896) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852041) (lf 7527136367765052981292) (lf 48933703852041) (lf 48933703852041)) (node (lf 53332287299617) (lf 8486529214475047567450) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 86321931657363) (lf 3391829) (lf 86321931657363) (lf 86321931657363)) (node (lf 11215908654132681342992) (lf 100066027552796) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8707854109071898132620) (lf 8265060179407863906358) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121016421) (lf 7305604282303086018568) (lf 8121016421) (lf 8121016421))) (node (node (lf 32437539397651) (lf 3441021) (lf 32437539397651) (lf 32437539397651)) (node (lf 12550824091) (lf 9150566931048665137180) (lf 12550824091) (lf 12550824091)) (node (lf 46734814781461) (lf 7527172407557188288576) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584210993) (lf 909828289194442764) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 13221568645) (lf 3162371) (lf 792723700276658212) (lf 13221568645)) (node (lf 123705863938193) (lf 1053952273028038728) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377182341) (lf 117661971955796) (lf 125908377182341) (lf 125908377182341)) (node (lf 6510321749) (lf 9150611993433217990732) (lf 6510321749) (lf 6510321749))) (node (node (lf 1433735) (lf 3391789) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 8264961083723387158552) (lf 129205167055019) (lf 129205167055019)) (node (lf 58829979623499) (lf 8633995055385167888428) (lf 58829979623499) (lf 58829979623499)) (node (lf 1153045214430625952) (lf 9150639026026098540640) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 1237015) (lf 3211615) (lf 1237015) (lf 1237015)) (node (lf 1532083) (lf 7527046286976412385308) (lf 1532083) (lf 1532083)) (node (lf 14966989007) (lf 981884781841825846) (lf 14966989007) (lf 14966989007)) (node (lf 109412288176133265261609002) (lf 882806691161735176) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 981886983952629915) (lf 954846692946640920) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1581215) (lf 109962706092076) (lf 1581215) (lf 1581215)) (node (lf 52232775721031) (lf 9150539929242110165056) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 693635712381304852) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1630343) (lf 3293449) (lf 7674737340853250474026) (lf 1630343)) (node (lf 11208532131) (lf 117656804786262) (lf 11208532131) (lf 11208532131)) (node (lf 118210990497987) (lf 126458467762266) (lf 118210990497987) (lf 118210990497987)) (node (lf 8265136760400524181660) (lf 8486511196778003169364) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 9731940489) (lf 3473723) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292645) (lf 900803495874592792) (lf 97318390292645) (lf 97318390292645)) (node (lf 1053955576194228418) (lf 1008900882047959084) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 6778560549) (lf 76974069055500) (lf 6778560549) (lf 6778560549))) (node (node (lf 7896026205551489900678) (lf 3309929) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499191) (lf 7527136358968959959068) (lf 1499191) (lf 1499191)) (node (lf 101553901350691461298487312) (lf 864793390553235514) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7315742821) (lf 5534689831825006821388) (lf 7315742821) (lf 7315742821))) (node (node (lf 88521223397517) (lf 12886007872) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953460897) (lf 117659958689846) (lf 12953460897) (lf 12953460897)) (node (lf 1108007568553951382) (lf 1116998268758130752) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2040055) (lf 720658409657204758) (lf 2040055) (lf 2040055))))) (node (node (node (node (lf 286739) (lf 1007709) (lf 909809594007109654) (lf 286739)) (node (lf 10805829783) (lf 94565516541959) (lf 10805829783) (lf 10805829783)) (node (lf 8338874188302428700867) (lf 112163071557696) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66526963769417) (lf 9150593976835685220424) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 80999653353768227677749252) (lf 3293463) (lf 114361558040656) (lf 80999653353768227677749252)) (node (lf 1026915284114751620) (lf 7822122132363240767512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416071) (lf 7379517379178834346028) (lf 5436416071) (lf 5436416071)) (node (lf 14967070935) (lf 8486529212276024311894) (lf 14967070935) (lf 14967070935))) (node (node (lf 12013723795) (lf 3162443) (lf 12013723795) (lf 12013723795)) (node (lf 11879702695) (lf 9150566928849641881624) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 8633941017687197483062) (lf 112713566560397) (lf 112713566560397)) (node (lf 127008828350631) (lf 6493884492663606050824) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 88520954912905) (lf 3375481) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711688377) (lf 9150503880653881835548) (lf 16711688377) (lf 16711688377)) (node (lf 6107586579) (lf 9150566947541339553850) (lf 6107586579) (lf 6107586579)) (node (lf 13503521126143666798638) (lf 7453160222693544607756) (lf 13503521126143666798638) (lf 13503521126143666798638)))) (node (node (node (lf 872488965) (lf 2105567) (lf 828753601639006240) (lf 872488965)) (node (lf 87046200935750735069642768) (lf 981890280943468608) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111747289283) (lf 126457259802696) (lf 117111747289283) (lf 117111747289283)) (node (lf 122610245001371) (lf 963882477960216652) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 385035) (lf 3309861) (lf 385035) (lf 385035)) (node (lf 58827831877675) (lf 126454038577176) (lf 58827831877675) (lf 58827831877675)) (node (lf 110514274869385) (lf 8486367059599694495788) (lf 110514274869385) (lf 110514274869385)) (node (lf 12986944727638820388896) (lf 1035947768579670106) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 117108525670547) (lf 3539285) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751783085) (lf 112160655638556) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465227) (lf 8043735279319965663286) (lf 5436465227) (lf 5436465227)) (node (lf 8121016393) (lf 7305631303900850290696) (lf 8121016393) (lf 8121016393))) (node (node (lf 85232590957988797898440714) (lf 3383707) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4094124077) (lf 9150593952646429409308) (lf 4094124077) (lf 4094124077)) (node (lf 102762974708232082422267924) (lf 900825486107148352) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13577312605488510795824) (lf 882782498684698636) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 891802892078989348) (lf 11074183301)) (node (lf 123708011454617) (lf 1026932874287022156) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670170696942895236) (lf 126458065109076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6241820701) (lf 1053954470507790412) (lf 6241820701) (lf 6241820701))) (node (node (lf 1695919) (lf 3178801) (lf 1695919) (lf 1695919)) (node (lf 1053944579064430763) (lf 837753101091291160) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 99740291233317385855918090) (lf 8043735273822407524396) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15504023779) (lf 9150621013826612281444) (lf 15504023779) (lf 15504023779))) (node (node (lf 84023517438318590189256710) (lf 3375457) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388627) (lf 7379517370382741323804) (lf 12282388627) (lf 12282388627)) (node (lf 16040714443) (lf 1026920778115612726) (lf 16040714443) (lf 16040714443)) (node (lf 131407546245291) (lf 7305793433487435923464) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 18143888236565) (lf 1026904286984699928) (lf 18143888236565) (lf 18143888236565)) (node (lf 1532063) (lf 119858310889516) (lf 1532063) (lf 1532063)) (node (lf 52232641372183) (lf 9150548936441364922432) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 765693306419363860) (lf 1728691) (lf 1728691)))) (node (node (node (lf 9740205138888510980100) (lf 3244301) (lf 7305793455477668479024) (lf 9740205138888510980100)) (node (lf 11476983971) (lf 1053962168632688730) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 125359358771296) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332690001951) (lf 8486529211176512684116) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 10805715081) (lf 3350935) (lf 10805715081) (lf 10805715081)) (node (lf 97318390243469) (lf 9150503878454858579992) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 1026915280557473836) (lf 1679437) (lf 1679437)) (node (lf 125909316706469) (lf 792721503199559712) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 13745439023113) (lf 3441003) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512780695877238806) (lf 8412580074508629049372) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709085573325) (lf 8265042167208377647162) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584194637) (lf 6124985642184786214924) (lf 7584194637) (lf 7584194637))) (node (node (lf 88521223348365) (lf 14630838362) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197695649) (lf 126456051843126) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332287348821) (lf 8412634141893413404744) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023639) (lf 6494019608349008805910) (lf 2023639) (lf 2023639))))) (node (node (node (node (lf 1106053) (lf 892989) (lf 828750302701420570) (lf 1106053)) (node (lf 1302683) (lf 918834388602028086) (lf 1302683) (lf 1302683)) (node (lf 46734412161093) (lf 123158187999296) (lf 46734412161093) (lf 46734412161093)) (node (lf 1794139) (lf 1035937872975020104) (lf 1794139) (lf 1794139))) (node (node (lf 112711552868493) (lf 3195163) (lf 130854232637528) (lf 112711552868493)) (node (lf 10846928735012479320070) (lf 702645112269930520) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4899528713) (lf 9150404810258172526636) (lf 4899528713) (lf 4899528713)) (node (lf 14967038159) (lf 1035945569556414550) (lf 14967038159) (lf 14967038159))) (node (node (lf 7748434236364146507923) (lf 3490125) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433771) (lf 8634103130781108699160) (lf 1433771) (lf 1433771)) (node (lf 114912724033677) (lf 7822320307239519846454) (lf 114912724033677) (lf 114912724033677)) (node (lf 135805189808295) (lf 828743704423596040) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 6789122479188201341064) (lf 3473785) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1531963) (lf 8486457122796149047324) (lf 1531963) (lf 1531963)) (node (lf 14295916691) (lf 8486529196882861523002) (lf 14295916691) (lf 14295916691)) (node (lf 131407411994831) (lf 693631314334793740) (lf 131407411994831) (lf 131407411994831)))) (node (node (node (lf 1409392645) (lf 1958111) (lf 936849888300892192) (lf 1409392645)) (node (lf 123705863954589) (lf 105562176880704) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907840344261) (lf 116561923440716) (lf 125907840344261) (lf 125907840344261)) (node (lf 999920078253801626) (lf 981896876469731404) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 647199) (lf 3260711) (lf 647199) (lf 647199)) (node (lf 90068884478223274941366282) (lf 7822194189957278826520) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936859236700815496) (lf 7822320301741961707564) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 141302345490593) (lf 1117012562409291866) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 10268876933) (lf 3490135) (lf 10268876933) (lf 10268876933)) (node (lf 97318457409680) (lf 125354795368476) (lf 97318457409680) (lf 97318457409680)) (node (lf 5302214727) (lf 8043744286519220420662) (lf 5302214727) (lf 5302214727)) (node (lf 8121098313) (lf 7305649318299359805448) (lf 8121098313) (lf 8121098313))) (node (node (lf 120407194837147) (lf 123154362793995) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094009373) (lf 1035913683719208988) (lf 4094009373) (lf 4094009373)) (node (lf 117112149942421) (lf 918839884616663104) (lf 117112149942421) (lf 117112149942421)) (node (lf 974899) (lf 936825694213242892) (lf 974899) (lf 974899)))) (node (node (node (lf 1105927) (lf 3482023) (lf 7674737338654227218470) (lf 1105927)) (node (lf 8265006124671624773784) (lf 981901276059746388) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 47834058006599) (lf 119861129461846) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832853197) (lf 8412679184486756958292) (lf 14832853197) (lf 14832853197))) (node (node (lf 2214731789) (lf 3326257) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 8633941001194523066392) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206509478091) (lf 9150539918246993887276) (lf 129206509478091) (lf 129206509478091)) (node (lf 15772475619) (lf 1053968764158951526) (lf 15772475619) (lf 15772475619))) (node (node (lf 100615582834835) (lf 3514795) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416606357) (lf 7527109337371195686940) (lf 12416606357) (lf 12416606357)) (node (lf 8781650092566125297862) (lf 9150620988537844842550) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 129207851638955) (lf 7674737322161552801800) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 33537051025429) (lf 10470088732) (lf 33537051025429) (lf 33537051025429)) (node (lf 1581121) (lf 128654404042796) (lf 1581121) (lf 1581121)) (node (lf 122609976631447) (lf 9150593972437638709312) (lf 122609976631447) (lf 122609976631447)) (node (lf 958549) (lf 891794095985967124) (lf 958549) (lf 958549)))) (node (node (node (lf 110511187435657) (lf 3260687) (lf 7674755358550294872112) (lf 110511187435657)) (node (lf 15235113123) (lf 1117012563415990362) (lf 15235113123) (lf 15235113123)) (node (lf 127008023109831) (lf 136354475212896) (lf 127008023109831) (lf 127008023109831)) (node (lf 12913153249393756454942) (lf 9150621005030519259220) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 14027071633) (lf 3506497) (lf 14027071633) (lf 14027071633)) (node (lf 1062946280693907620) (lf 8412670144302153367576) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 42336231399437) (lf 9150620983040286703660) (lf 42336231399437) (lf 42336231399437)) (node (lf 125909249589412) (lf 101166881873968) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 48929945346057) (lf 3244399) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416639127) (lf 7527172387765978988572) (lf 12416639127) (lf 12416639127)) (node (lf 123709085556881) (lf 8265060181606887161914) (lf 123709085556881) (lf 123709085556881)) (node (lf 7315497005) (lf 7231790286609372577804) (lf 7315497005) (lf 7315497005))) (node (node (lf 990879889489084564) (lf 15435874315) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4765294659) (lf 105565599039546) (lf 4765294659) (lf 4765294659)) (node (lf 53332287348809) (lf 7896161336625625464904) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 936849887629803542) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1204359) (lf 2105565) (lf 936849887898239002) (lf 1204359)) (node (lf 1826975) (lf 1053942377423388726) (lf 1826975) (lf 1826975)) (node (lf 46734412128261) (lf 12885819456) (lf 46734412128261) (lf 46734412128261)) (node (lf 104576584825608357357895706) (lf 1117002666804641864) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 774704907479523460) (lf 3440925) (lf 909834882774548548) (lf 774704907479523460)) (node (lf 127005875298467) (lf 105563317338136) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973286981) (lf 8412553061706957799468) (lf 5973286981) (lf 5973286981)) (node (lf 53332690018385) (lf 1117010363386036310) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 10182728842672787832836) (lf 3260753) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1958063) (lf 1053925883205468184) (lf 1958063) (lf 1958063)) (node (lf 130305886822541) (lf 900819988549009462) (lf 130305886822541) (lf 130305886822541)) (node (lf 1108012517094375590) (lf 6493929528659879837704) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 828750302635278472) (lf 3219847) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11585104750433446281242) (lf 9150548916650155622428) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14698569923) (lf 9150620990736868098106) (lf 14698569923) (lf 14698569923)) (node (lf 16040911055) (lf 765688908372852748) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 4630814725) (lf 2105537) (lf 909815091565248544) (lf 4630814725)) (node (lf 88521223381137) (lf 963880280480464968) (lf 88521223381137) (lf 88521223381137)) (node (lf 125907571875973) (lf 126457528238156) (lf 125907571875973) (lf 125907571875973)) (node (lf 6510321755) (lf 9150593979034708475980) (lf 6510321755) (lf 6510321755))) (node (node (lf 1302673) (lf 3195179) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 774702706307989528) (lf 102815948431523) (lf 102815948431523)) (node (lf 114362699776136) (lf 9150485875051465343020) (lf 114362699776136) (lf 114362699776136)) (node (lf 1013431976714698912) (lf 9150612004428334268512) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 117108525670533) (lf 3473755) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959873587) (lf 136349911810076) (lf 3959873587) (lf 3959873587)) (node (lf 7449731143) (lf 963870383332311094) (lf 7449731143) (lf 7449731143)) (node (lf 1925227) (lf 7305676339897124077576) (lf 1925227) (lf 1925227))) (node (node (lf 102815008776339) (lf 819738704125280280) (lf 102815008776339) (lf 102815008776339)) (node (lf 1581243) (lf 1116978477548830748) (lf 1581243) (lf 1581243)) (node (lf 117112082825364) (lf 8265096213702441074752) (lf 117112082825364) (lf 117112082825364)) (node (lf 811059) (lf 7453160227091591118868) (lf 811059) (lf 811059)))) (node (node (node (lf 581639) (lf 3178761) (lf 792726998811541546) (lf 581639)) (node (lf 1335331) (lf 1117009264881107028) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 14362214486) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101304989) (lf 8634058127770183745620) (lf 15101304989) (lf 15101304989))) (node (node (lf 5435957257) (lf 3522871) (lf 5435957257) (lf 5435957257)) (node (lf 90673421238059478307651620) (lf 7896107267041817853976) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 120410416439491) (lf 8634058105779951190060) (lf 120410416439491) (lf 120410416439491)) (node (lf 15772442787) (lf 666609718919331852) (lf 15772442787) (lf 15772442787))) (node (node (lf 118209782145171) (lf 3424613) (lf 118209782145171) (lf 118209782145171)) (node (lf 12349489300) (lf 8412553052910864777244) (lf 12349489300) (lf 12349489300)) (node (lf 62128917192781) (lf 7379562422871689527354) (lf 62128917192781) (lf 62128917192781)) (node (lf 1062978719843958954) (lf 936823495189987336) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 85837127663781805736280076) (lf 1116978478555529244) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 175926222913568) (lf 105565330604086) (lf 175926222913568) (lf 175926222913568)) (node (lf 135804653068439) (lf 1035933474928508992) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147447) (lf 1071938082557329428) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 900803497552822404) (lf 3195157) (lf 1071953475720118320) (lf 900803497552822404)) (node (lf 10773348923200854310916) (lf 1053967666190827620) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466157489772093574) (lf 136354743648356) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123710025195727) (lf 8265123247394833252438) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1543675923) (lf 3227973) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 8043744270026546003992) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 7379535399074901999670) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927751) (lf 114361558327376) (lf 7449927751) (lf 7449927751))) (node (node (lf 10330573015638421454868) (lf 3408241) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12282290327) (lf 900805694897848348) (lf 12282290327) (lf 12282290327)) (node (lf 941365585509941392) (lf 8265096210403906191418) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 15906676941) (lf 666609716570521612) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302559) (lf 819749699241558060) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 119859250413626) (lf 13624713411) (lf 13624713411)) (node (lf 48934106505241) (lf 8043744296414825070664) (lf 48934106505241) (lf 48934106505241)) (node (lf 140754200477880) (lf 7453367393773962166294) (lf 140754200477880) (lf 140754200477880)))))))
set_option maxRecDepth 524288 in
private def p43709 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15a48868870a43748541f0422da40608b28ecc26723b1486631f858d0cd6187249dc06512750ad604382b491c72694471521781d60bbc19951fb81d60bbc8fd5215932623d2429c8531245484e13d8362a4230c3c151520f903626444d289a2a3cf02fc06291e6a35f11bc2f647fb8fa6162c30686410ff5216642c892c92770c3c8d745858b0a1aaa478c9a51275238647089af11e1264e4ca899290f321e405d4927934a249a906c13306bd21761ec885d11c146ce1f980e92365482e147836290ff21fc4cf8860a41303bc0c48078a40f152406848b181ce22c2902c06304360ddc0b048bd933a22f245ac98d1169480e4548863931a218a8dbc05d236d48060b9822ca3ff016c05d91e302a547f607280ba91a326bc47048bf917e23441945139808644e28dbc03100d521b64cf886ca1d346dc19449858f86206c8748984a3f7012c04f51f9933e22fa8f0d1e1116947de12483f2a3e301748f851dd90e2267443548b18082027a42ac90d10a702ec42a887a909322c445c884910a6217c48591dc920f21d405d484f817621c443a8849109e217c48391dda3ba01ba8fac98d120d47ce45c894b121547c61328298a3df0fec2e78464a3db321c1578c08a3d701ac001814ca3d3023c193886d11a3267c46851e7808601e28f2c54301a1477e8ef80ba9117263444551e3911647864c68874a3bf21dc89a814c91ab214c46a51dd800e117a8d9c1ef2365221e4ce8886a3b7016c01980db02e646d603580bb236a217a8ecc31b00ca0dd4151489b92f2226a8ebc37506b947168e288b0a3ab081c0a651d3933a22c28e8c06100f1225e4cf88969207267448151cf8176225c4cf8872914b2124452822ea39b02fc19951cb820a0582446c88d12f222da8e4c14d00d6471e44391c5933a217a453c22d023e229c8e1c99f10fd470642988b892db26944b651bf917202ec4298878a37b0c5c16751bb84ca0a5a8dcc10d039546de05d88cf236b267443851b38092027a8d8c065063646be13382a280ff018403f498180ca0c6c13382a490af215c4c05105808e44128d6c43511bf19842dd485b90b6237a8d5c27104e61f428b3c66522cd1fee2d6892d0ff6216642c8998a353192c11386aa91e323c41ed51a782ba0e128d2c0950a55468e0d481dca34304cc0cc519f847e07f28b8d17111c146361a2835e8d5b206c356918d1345467647b83daa33744bc015485d90ba23c28ccc6ab0fae16244a989290b59465e134804b051d46460999190a32b164433181410b79464e47888d9935e23628c8c34707220d7a8c7c927231b26944a8518b84520f6a8c4c591230f198c09a85bca3070e348c15185868e460e09d835ea3031f4c3fd517f8cae208a8bec14b06d926264c487c2a2f7227c494c995125145e608987d0a2ef03dc1f9489390b2224a8bac94112ae23a28b9c925127326bc49c5171935e263a8b7c925126326bc498516d804a009c370516b8cca025412381f8a2d309dc18c82cca2cf091404a81f8a2cb1f942fd814b0ba1458e18b82caa2c30c54166515f8cc21dfc2208520a2bb21043fe515b8d5216164c9899512a515ee2bd80c30b09456637988210b75455e41d87fea2ab1f5c2f885890b55454e00c8027089545467d782dd20e1453e1358269075545361d5914b84d2452618b82cca28f17742ea8116a28b018407880788d77101435d4e4d8a9610142764e419c82451439287311c99451672987271c9539067238e450e5639028a1d1431ebe123c7ac5143894a124c7ab5141865222c44ce88ce90071f9c401513f907e208a89ec0c3019a095289dc06708f61fcc23c513980c203bc0c7807aa26f242489ac979111944ce1a3835ca2630324015512f84d609b43e845e58fe61794033854b08f544b6033854b08f144ae2aa80d0a253042c2d151278cba149a892c7c50f96179a891c2130d3520164218804a2431fa4401511f81de01840ca8078928b26744a2511d820a051288dc65d0a55097605e80c504b1095e12e80bf04ad44663c18822a22f1ad488ac5470b05444e19d80cb04b1444603080f100f9443e481910d933a2462885c129050200aa35dc54b09c917ae2f587c70bc91ae635d86b91045442635986b1104544061ff9100a20f151403384ad07fa11ea87dc54521f5441603080f3096601f2881c0610a8a12c423d51018a0e43fe2a184e4a1fb15142588478a1f712c42c150f98b3616743e790f506b943de40d83d91346269447950f5851a0a1401550f38fbe184c3fd50f18f0643be3328822a1db190c40484c70ed243ae30d881b127243a64d789a08e9f1d3c873c319059d439613782caa1c720243b484c70e9125764d2895ca1c32024321877705be437e40d88cb130626a286ec78321b7197441150d98f3e1c6286bc8090c86131c31050d58e2a42d2869c63f0c394346085811503ed433e2b8857901a143363e987dd0c021fea865c115038943263e587c70e3e1c6418e82a2a18f431c73585f31d15431e2fc86051cb143163e987df0ff5430e86183ad076a2d82861cb730762359a860cdc50766335285fc3b5076e32c25a5cb7307662d2a85ec5950b2e00aa85cd0b921771dac64350b985122f6285bc80b067e0eb41ce50b584de0c5415550b38c7e2024335858d0c3542c63b7864909fd42be192877105bd42b62ae85611c7d) (q (ReplayFast.packedGroup 6 0x4ac61798822a55f0ff422552ad805211328a0c95710f6217c4869140a55744bc147514180de001c22e48fd86061c043d3914105311cee0a7888710f9109e14c88b3117623f4486894d084e11842f9873aa553173c0a952a783264742952c14f244206b2947d28f07a94a8e4418014a5430ff4240529f84ca474c45e829705720d9c94ec39707a94a6e1ea9299907e0fca94bc6fd09013efe7df816f02f6403a94ac86300dd3efe7df81771fb549be9378160a52701148e8529187aa1fbc947c31f10714a361fb845ea517151424052898fde20e2943c21b250b04140b0528391f2206a940c31f24ff154c06848bf860222fc15b527d896221da93dc77b104549be087835ea4cf1dfc8775261863e03428eac88723a9495e1cb83d707a94936047886f1102047a91ac0ed0a2e028a918c3fd089d48b609085f1029d48a640d922391f20f6a8f7c40308021f4228fc04b05e6147c05151e980d6471c8ea51e18cba49d28edc83d0fde1a1441c418f81de063c02191d0a17f268c4aa86a880730c0c06c803905ba42fa8e4c917134546fe20b85aaa227160c937857ea21701240f79266a1a747cc22f50bf810647a2858c05d237d42be02e91e09697039492649af811248b24d6c3032469212602f88489357080c8ed45e58bca179a4d4c1372215269e29991c8934b14e48f749a181ea444a4cfc06724ad26761019230932b080c911406f80b201ba035c05900d501c602c807080db0164036407380b201ca3a4c8070e911d2e403874a8e8f201c3a34745900e1d12311c8090c45187e404861e8c37202430d46e98faa1ba20d5c08503550a5e02e8296856f021c15b41ad810a06b20d8c0850361118602f846088bf017c22f408f8106023a266c0890999117602f845c88cb017c232446380be118a14ec05d05390a6602e82988537017414d415380b6054a0a7c05b029d054602d8150829b016c0a644cb8112132a267c089099d02460418090931b157c85845af8fae16ba2d9c7d70b6516c63eb85b08b5b1f5c2d642b9810e0ae2268c08909a10e76405839c8c432024310461d901218724c4c80921a50e8e40583a28743202c1d0439f90160e7a2d5c7d70b5506be04281ae930742fc5a5497d876642ba03cc06300f125ee0c5926092eb26544c44935932a24d246ec99511b9257e4ca895e92e326944d048c7934a231a426c98d109925964c68964910326344404957933a48a2423c99d108d243e4ce897491f7267448748f991f623e2475c8fb11d5233647d88cc914723ec451489591f622524aac95712a925064ab8940926f255c49b492d92ae24b248bc957122d22864ab88a092d7260c4b84915930624524b0c98312c125a64d7896a91df23bc4be494d91de25a24a5c8ef1299248e4778922920323bc48043b992960ee24bcc94b12f5259e4a58966915f252c457494992f22522455c9791155212e4cf884a91fb267c47e48ad933e22b240dc9ad1035268e4d5881a9343268c40d498b9342206a476c9a9103521464d3881a8f87262c3e143b991da0ee200ac8510029213642680149097212c00a4847908e0052116c059040203740bc8031039e08b28ddc05d23754756081805b23a949e6073804123a148460329210a433202490c52778fd6200287ec06721f943ee07990faa22f03dc88b50d580ca4352151c06505450aae03282aa854f019415342a580ca0a92154c065055111ee033847a82c3018c0b0416780c6059a0b4c06302d101ee030807a81030184040416580c605920b1c06302c501f6030807c88fb019c23e447f80ce11fa23cc06708f148760c3921ca25b10148965111808a444285ac065216949d641e8822a4e70c7c90351cb80c6083c0c58160845b08b40354183841e018c0c191caa4e31b7401548cb9306232a8dbc0dd236d49be28d86b8a4cf03a4050809f04aa499c12950db908a436a936c063041e06240b0526b8f060bda934c7eb0ff94826031820f03124822933c84521b947f616b827c8903019c24051458efa0be2489c8ef12252296022914480f3010c03c487181c202248fe86a7114a21c2932c02708a1498e10c9250a4c30194107837902c1497e10780d0a4bb099c147525b88de17a243bc061008a01f205dc877017547f629791fca4b3011488f525781f249562a280d0a4a716244c2525181f2493e2a380d09c53173c714520982c200649044079830a01e2441c97911054936248924b8f521592924c90310bd491e44b8904a3c3478405d51bb860e46ea922c6511309490e07c923ea4832414488c99f122148fe18680d0a47b016405d8871133a217c0378005237d478e05d91e3029d48ee032830f01a148ce91984eca4731b8c14748c190c62302916c0dd0a6e48b291bc52f00b20fec248845ea46b037429e8703245921d643a80baa3bb477404752338046034243ac87510c601ba43dc87b017548c602c8173029d48be351910ca45b125c427c059109d48ae21886f8a45321c405d51bfa37e0a624c3c9a5130e1f0a913c059006601aa912c86311a5488e0b980db060622e28f5c059006a128c03651c98d4615a245cc05923d6252c45c8297001e00148e451eb80b2219c44791eaa3c3478414d52219116226290fc10506bd230e4a588c291ff263447f521d820a4812486c8ef121947768ee80ba90e721cc05d510d8176) (ReplayFast.packedGroup 6 0xa92a2ac30f2889514e02680a2a8a3313461b84191849513e3b582af131623441ce427584ea09dc3e8544d8fa209dc1d5544ba16617e4335944991e225443555447810e0c0443c544584ce0a92920c53707f6119492084d0a88703e42c0544181ea0fac199543f8a760fec3838464a87b1c1c231543b8206478aa1cc4e709da195c9e85437811214e44ab4f618d421a9c7b0427d84c209f2a1ac5d9080e1202a19c69f0cf150c610b83a9038550be07a92e0a10b421424e908ea85b154c23f5429861a50a2a15c2d5247150a6173942784d20b2aa03c211280d509601393ef217a0512949c0ef2525508e022807aa8431cd43988e169c271cac39787271c25507e1d983daa83b119c015541180c65042a0dc5992705506636586e8a82f13cc2788f769f873f0c1ca540f8c864fce3e992f5a18a0ecc907501587660c9487b4fdf925225ba7e1c7eb27e60d1ca0787eb27e6084412d884104a6197c40083ab0372472c97a4fbfa64211727dccfbf1f7205bc0bd90150e863fc27dccfcf02ee3ee43a18fc29f9f3f3c3a18fdea82b3dfc0bb8f66a8271d843bd84e4a5eb0f3434288390d7a17ac2a492f4a81f084412d88410fd6094c32f868510721af4962940f2823019c2f5540f90761fac108825b28061a142f5940d8aa620e2924c0f701d23df21b8c53109224924231436986d21edc1b848bf8e8622faa05c49108c5502638a82aaa7e708441ea93f30182096aa03c31107a950164aa89a2a8070c5c06854019c9a1aec9ffc77b0eb54ff618d82a290ff12842d4887f00d90e9e08983a727f71a3c0e553f981fe040c7b4487f90fe0482910c1130395478e02d91e28357081c0d59221029d230646082b4a7ef099415a53f580a600aa9f9c3d5063e1a149f8c83d10714fbe36c93ed8fea1f429f5c30104c60b5c15b53e98a7e1bfc22f53e7819e030c152801b00f94f963d4832aa7c708540868168a787152c9e153e1842e0ea49efc31707a94f761d49162867b03ac0514335867a030419a53db8cca02740fe53d9a7b20fca229c24f0cb6114a9ecd2cf0d8d2d665ac83b51ac1466640c85ef23314f5e2c485ef0b594f5632f86c0a7a7196c2dd53d18b3218d29e7c10703854f3621b86f2a79710d42e153c98f961bca8d6c59323594f1e2c985baa78b03b42c053b590864ed29e1c40508f5114e36386c1259e0fca224c449003a114a9e0c0ed01454efe026850f277b0ffc22553bb8f9a1be29dcc92d13454ede4208822a76b0e3440053b38c7e1aaa9d8c6550b2616f29a9c76726a54ebe2c985c0a75b0a241b153ab868e0d8a9d4c38d06c94e9e32b809d274b06f40fd53a3888217023a4c76b131625a43a453a18fee17b29cfc43b273b16442df539b8876170a9ccc7cb0dea1bcc029840108954e5e2c885bca72b0d141b0539388821be29c8c2c307554e3e9be85aca71b1b443ac538b8cae137431953898cb24e0a9c3c8a113454e164a886a8a70706f431a5381887645629bfc6d500554df6496899923014dee49e9379925216b29bbc95112a6249c9bac9930b5a1ed48c045018abe1dbc28053738daa1b4c015537192d2262a9b7c6050b5a16ac08c841103fa14ac11085590d5d4db62c98632a6d7194c411536984421b029a1c64126854d9e8c09215a42a0f6a11bc247046e03429b2c14106c54d8e3bc8822a6c30c7c3d1535f8a921af29aec76310454d6e161875aa6b3206c3d89180a6af245449f535584d20b329a9c089010e4d2a9a8c99312dd4d3e90c893d269b264c8c0534b8d961d2a9a4c84510454d1e1e293458a9e1e8a9a1c58b0c414d0602e890b23ea4704483800b05314cfe07480d0a67b459c068533b8cae18e299cc04d01414cde27484ed07fe446a99ac3fb092e4cce22f9249a49201ba998c551041a175498a862d048e1a6a997c21301ee493a996c05b0b9e269489b8152a65707640475329806a0374251806ea64f1b5c3ac53258cbe07f2991c0350916117c990d24900d941be9909075094241ba990c48b092a41c298fc04101414c76086926c8d1b1a3498dc5990c654c6610a810d03854c5e3c18528a62b18b486553138f4a1bfc3c646c58d8a207c35f531182260d1c0e1530f8b32194c33e8632a61b06840b0530b820e08340f281c2a6130a3c1a4835ea5730ff42ee92b8a57b1de495e53078386071c08a8632917f0b5c13188bea4e3083c1f3825a8dbf1b7c9385305804e0424085848126071c2c38887d0a603198c41152ff8d0a1af2204c409080e1f421f8c51507e14bf6486845ca5f7471414c52f9a3de112a1f8c3f110454bde2a2847aa5eb019c06852f384c2489c8e28296a5e30d141ae52ef80c6086c06852ed8d6a096a974c20f25d14bae10e8160a5d30fac0c58252a5cf1dec3af52e58ef643ba971c79b10714b8610880d0a5bf03c495352dd87c60f5296dc6d10de54a9e02192a6a4bf018c92f52d981ea15fa96bc61703614b5610f83d4a5a7198441152d1877a0342967c311043e4942966c31101e20bbc19b512b843e44aa965c14502120d72964c59123594b1e0828168a58b086c0319272a5870a64009845ea5830d9c14d52bf86061c043d3878ca2570c7c89552bd8da21d7a95dd1c30241480e901822ea573154423c522d90c62204445922d00d94ade1b383d4a56b19842de52b38a8a11e2889c0e92225))) (q (ReplayFast.packedGroup 6 0x1a1441e87db0fbe3a0c08e949f07a60ac45418ed70f36077c0ee8bb683bf188c8ed831f0fb60ac43ef811d293e0f4c5418ed70f3603447418eaf266e1a1441e87b70f6a1ec43e981a9073e239447488eb125222844a0881b0c421d8c26081df0566107c72541df8fb62a0c3da865b0cba39d472584f909ea077c2d582210c121b148678e168563188c3ef87db23b60474a4f83d31d064cdc1cb831f0d0a1edc3da87b10fa61e7c3ca8eb3150e0ac45dd81a9073e239447488eb125222844a0881b0c42130c32d865d1cf2393c27c84f503be16ac11086090d8a433c70d44c389821d8c8ed831f150e0344342883d0566393c20fc5770d864cfc89342b389f24da40ef42b1a3b60c7c3cf8795150e1a1441e81dd8cbe08dca7386c2823b3a0c99b83970c46476c18f87870d0a20f43ed87df0fa604746aa8a211a8e1e7ca6f8d290cba069c10886c0834f19741ea80d1034b09442bb86c2823b3a0c99b862323b60c7c3c386850fb61edc3da87b10f661f4c1e9935f0cb6197432f94e329d25364a5c879f03ba29c453a8e3701a21da4069881b1316268c4758969125a0e741cf874505660ac40d281a7098a130c483884d083e04742d841dd8cba197ca6c94e90f6e1ec4a2794e510421cfc1cb94df03520e7c06888e911d6228440d87671c8a077436280ed01f20be417e828305a5077632e865f29b2196ca718221049a077408d8aeca9733abca6f8e4aa6bf188c8ed8685107a4d7c41e86230d0a476c18f8e8307a64cdca5c86bd0c46476c18f87d30f0e53a40688685107a53ae07b86c0a9d32944a6f8a72a9cf034411b80ed1619539667094df1991538e73094df1c492c360fc9325020e072a576cb0d29be2bb2a6ccba529be2e32a5cc6bd0aee50440684e83872e188c8ed86850fb2194c2cc8e8327a1527e6aa87951ab14cde1cb862323b61a143ed87df0fb218f46c38b9d0c461f642cc868527a2476c741d30f0a9e3a0a74dc7d11d2f153c3a8840d09cd3a0e8ed831f0d0a20f4a2f85e7282208dc98c4d878d0a476c41e948b28be527c35e818306fa16442f185bb220e1c2c3e84b9d863e20f45ce86430c8219147128d3314ba39d45cc83d30f3e08dca64857701a12e7618f883d1a8e3abc5398e6107a61e7c327864d01a22e94a718e368c4720f43ed87dd0fbe1f6469f8a671d2e188c74186530d0220e41e183d107a60f2c3c3879f0f2a37346c380d11d360eb45ce8815266e164c72c864f0c9a539299bc7b70f6618d431981a309820e7c4738744973b194c3ee87d3173a1da471785770d792e763db87b10f66206c4c588eb12d20e7c3a281a3098218da311c7db0fba3a5c3ef8d3f107a1edc3da87b10fa653646e683d107a60f2c6c383ad266e19a434488370c461b5c5ce94b90ec6206c4c588eb12720e7430d82ad09821d82a5cc6d70f6e1ed4993875b09820ab430d917507392e7631e864324f638ba311ca6701a2361c30b8e9b0c4643b4717878319b651bc32086451cb22e7404a916b2972072a99bca67107a1f6441c87870f3e1e5406893370c861914a72ce2f173a538e2bb94e1846e532299bce9b0f6e1ec43d9944f19b6537c7178783266d537e3d887b3098e1da4a6dc8ed12d61d12311ce9b21da38bc2bb94db073e23a44a0861d0c4619142608b9d012a449aa6ec96b127d4cde2bb8e9b0c2e536ca3a8cdb012e4cdc89354db834606a48b58b9ca9b30f0c69f4ddfa9aa476c18f8787146e377c688879f0f2a0f4c1e580d11bc6359c3a28747098e13041578db7196219742bb80970f06149aa6ad1db0f0e535c1e18ddf1ba21e5498794d51bc5535e8ed87871aaa351c3ca930f1ab253562608744a9a7018c030824f033153463f68838a99f1644a66c7f70fa14a2e25d928b097d532e021807ea993197c36154c7871246323dec2112805169e3de85a70dd152fe1db94bea98b07e40fb80490145530e26e8528a9831b3c37953bd8dea1bcc02993bca97f1ddc046850591da245428254bd8fee178aa5dc34b02620d8aa5cc237025e4c928e4c64923922632a5bc7890d9a1d12a5ac783013a0be2a59c42d087e00aa932c01924c9516602680a48fd31fa4a2c54b1887612ea97dd2fb00dd52be49289310ba152b6327811b28f552ae3f186cd130952a637a87cd06b9400608c85ac9f231e8c41c4f8ba0023e442788f8aa00313cc27b9000a17f157c85f54a7882e5172a52c33707e5528e3e7835ea9435014355549f8b221a143f785e6a93b093c1f9549b8ae61b1a3e1c7c3125a16aaa4cc64d2909525e1579062a92b131c85954938cca149aa48c6d70f2a1d827e2cfcb1f8a07447ba548fa6ee1aaaa46c82105f1496e3f9925aa917196c9cb54898a761e444bc8878a90f206c45181e0a90b4d3442853758c8e1f4c30289a310a224b49ba5483898e1d12a40c4c70c3551fe303947d8b1616b28bec7e522f951ee2c485f50b5951e632787e5029617d408d85d122df45bc2d65477904207e2a3ac76b055e0e8c3a388e792d6239aa39c96b0e8d51c63e6871ea66b14dc99a5371855e4dc43a3546f90160ebca27546d91da215c3d7546b8f9a0d8aa34c80b289d519e3ef836d2302216c4cd5465a2220fcaa31c265108d518649689992189517e34286c0a6f34de4428545da77216aaa2dc7eb28b3210c4004f9b83aa3e6aa2bc31504de) (q (ReplayFast.packedGroup 6 0x3c6678c84931e393f561f6849700ce544a78dc0671e363f5424a84911fb93c6e03380611e363c62a81cf231e5e17243508a6287db1c8433494110906032405e806700c601841f692d92a063d247908f4d090e3d1c2c1952f0d72067ca868f2ca5b3019ca9092d9092a124484752d9a112129c84343ed8e424b641f6951eaa6f299c39b8a68aa1f128c255909aa5b319a4241806725b21b04a5c950f2a6b125ca99c06700c2450aa98c6692822018c0308f311ebe3c9435185cf14c5543ea8b8f618cd25044033806300c23cbc7ac8f611e46172453152d99046032406380c5017a06441f5825b0d7a4b643c183388e43543c24b8720aa4b09948584721aa1e1c8403395168e431c84a879525107a120c03386b12a66128ca98909aa3e30c1c8f855338956543aa98c8232a5f032405e85150afd54b64fd832513cd54ae515832514b954a654583251471549603384ab2149543e03380612a1e450aa91c65d0895548603380611e923d342468f4aaa1f1c84a90806700c6018435a950f1e923c847a68f2d033e1a14a86550f8906032405e857f0e42543ca90952500ce0184a919527aa323d62a91c35b092644240308067018e02f401087830ef6146c19b82cd1e223d0ca9189e0aa4b145439091092a41548e16c82dd1e6528b65338a2d064a281aa90c06700c23d8c2498f5aaa3f031c05e833aaa3b1904a3e551b8046005c227877f089554662448f528073031405e80670322095412d81cd03de0f5c01c8fb28e431c844f84f3980ce019482c8f3920ad413e82784a72099545e25484ab21453f562548fd4aa2b249c2d9550faa1e01840338f192a2712ac7eb550f892e543aa88c7eb22b9543e24980611e3954360ba85cb13913c6e78e848d1e35542e11081988e431a7439054f992f21e42390c721090652e4a7c55098d9e1bd2a83c7cb0f8a17a2a7cd4fd29be0184a7c8f5ea9c71fcca714721a9fa120c06480bd00ce125c255858321451c7639087c50e3954163309396aa07019ca8154f98c1e180c2fb8a5f29f229a2a81c4ab092e4222a7ec06700c2123ca7e950189523d22a7ec4a929f93f060b98fc0a747164433093a2a9ff13743ac54fd891e156ca6f806700c253f430786030c221a9c2fb8a5314d2297c4ea8f2f0cc206449cb54fd891e01840338f58a9f71e0c04e852aa877081ca1d54f98fde538aa7bc655104553d632386aaa95f1f942c494af0b5d4cce0098005266553ce3b694a0a9e31e0441154ef8296404aa76d22710be0a544ab54e98b1216aaa73c38f10054c8e1fb93229e73019c0328061091a129c79c54e5a9ca17bc3018a3ea9cb290c2f88a629387270ca728a630c2228faa72c5fb0bfe290a4e1c9cd138617dc4e454e380ce018c2c885e8a9bf1f9c41d87fca9b33d340ba8f20a9af05b47904fcb9f9605cc0bc8fbc9f973f2c0b78fe4a9ab0a744468152a973032405e8582a94f19640de81f6a54b4a948b2549f8cb2208aa41c9bb13da052c4f1544f8f020a249fdd3bb06b94da60328063068a0e128abc7e70722455a9afc06700ca4cde367871ea54b24c44a7529580360a8a8dfc8651212124422e800700d9464e3aa87570e313abe18193409d370c0c858484990920a62741d19307b539d63e587cf04f1385e32c81fc9bbf0fdc243845c9b5f09846cec30b053136362b18d47a52a24725dbc04101ce01ea5cec01d004600a485e85be95db44c423d4a838aa611ea53ac7970dae1c62538c50f144f0ffc27248e98c5a072a311c3bf27f513e68d582a289eb18640d844c5881a1f42261c62f0d75107e02884bd08990ac608885d902d1077e32b84d50d1907761038103039e05b495241a781ce01f208ec7db0fbe1f643da87d3107a188c8ed8685063e04740d381dd1b0e077c6ce8a271a06359c6c1879f0f2a0f4c0688da1056635cc304841f098635ec2bb86c3044208dc1268b61159e193c15844c38f6a1ec43268769294d107e51380d11ace0ecc8618ca1046e024c3618345161a15dc2cc8e9b261d077e3ec86230fa61f7c3ed91db023a1a140d381dd1b0e0c7c41e83cb079e3554510949f1a2234cc159879f0f2a347c06881df07660ed464a8b510126506c11b81fd03f2351c361882327c215dc07c87811a5213a417a8449082e131c1ad908083bf188c8ed831f0fbe0f2c1e78a210fb635543cf80d10fb21f4c08e8685034e07746c3883d083e2d44a0d8237173a1b0c0ef85771a51107e3ec86230fa61f7c3ed91db023a1a140d381dd1b0e0f2c699883d063e0f3c1598d1f0c1228846aa879f01a234443da864f03be34a42bb86c30442093456482b182360f6c2d6892911e9077e8ed949f0f0e1ec43d9876929be262c4b494d683bb1e1c31e865d0cbe194c0ee83cb293e2d446888d291a8e0ed4a6f41dd8f0e36746bd8d8d21861e54a6f8da0834f0f0c1df8d02823b1f7c1cb811d0762069c32f8b510786430a0d3c11d075a0ebc1cb86230d0a476c41e87db0fbe07740d391191961069e18f883d07860f1c6aa8a210f3e069a0eec11d075a1f7c0ee8d29078636da0eec7df0c4604741d687d91b0e077c40c881723b60c7c342883d0fb61ed43d981dd12de24a4360821105660ac430491be85671af4a0890ce8563347c1e18dae83bf34cc1e18dc483bb476c3c394d51bbe0f0ca41949e823b0e5c31191db063e) (ReplayFast.packedGroup 6 0x1ace01180170a0e44049d8844a8d630f949d583d48a3b0c941d983e08a33146424180671e8a545a28cc0670906545c1f7c0c9017a1ae42c142e980760ba403384ab20790ba601d806700c60fbc17485190a3a080c25490068a3b00ec01c817901b600c4033806500c6147482b900720e603fc8db885f10a6221c34e899d1d5e428a28cc51d0a320ba41f7803b0072019c84383e30232018c033900701fe05e406d80310906031c05e8023002e0ccc9ed84a3213201ac22588610b4a4aea28cc2e9007600e40bc811900c6018435942e987de00ec01c817901b6031405e806700ca007c00b81cd03b2073c28e90571f62409404f81c305aa0e5c28c91fb05d24134833922704c20c1c4604519803e03140e1839700ce019482b90730a3246dc42f88bd28624fdc833451d895200ea28cc067003e0c0c183943120b90fbe1f7820300c6019c102900b007600e40bc80610232120c28e91090d6214640cc89b703fa26e228ec06300ce05e406d80310906032405e857d09de128c7fe806b0a2e21847c6886d02410fbe24180c9017a160c01d80390a3a22a435b83ef10c605e406d803100ce0194031873b1fda03fc91690588e770fbc0bc80610232120c06480bd00c646dc0cc89b90afe031c05e806727b6145c19b906e8d6f00ec01c81790232018c03093250a321ace0cc89b88a3b1a7401d803902f2036c117851980ce00e401d83ef03b205e408c84830a3254bc2518fac8a33018c0338f8d00c244247da81991f66504428e43ef839e07340bc806700c2046406280bd00c6007c00b80a10a2e142c28d83ef038a4c3c28c8ffd221242740cc909b0a3b17244e44519817a005c050851b0a16145c32e809f0232018c03091090c6606642e187cf138e0d8c20d8289139d0fbe03390230942409a01dc06700c200e47a486b300763d62090c1d9024107b604382651095048606b8090807701840338483018a02f401180170076169430185a90c123d3c22581ed02420fbc32e825904aa0e4c53d412180c2019c0318f2302e20464062801f033204844e489cd1e4e17ac33e81c487df546c41183ef04ba1adc42081f3a82229a20f6c48300761694011801700ce01842d48f4f0896546c304860300c63c8c0b8866503da07cc08c81fc83e7208c1f781f30cd250444e4824329c907ce06280bd00ce01847ad86b704b6455c53d41ed8906008c00b844b00ce018428b84a51ead00ee030806700c63c8c0b88119018a007c8ee873b1e2200ec79381c503da079c0cc89c7272e272201dc06100ce018c79181710232477439d8f1101fe120c06480bd002e081c0a78889112e00ec050809f0f0604840f985190a3a295453085c3035229c47aa84f510463d6c35b91228a3b1e0c03380630bd6208c1f786b704b9146603380610a3214747ab84991e9d07ce4ed950513b10486030806700c63c8c0b881191e5e06640e789b88077018403380631e4605c407f8207029e22248e188970e763c4408c80c9039a04840d6803d00763d3c79b8a711eaa18647ad81f30332271c4e48663272d07ce05e851f00c2019c06480c7018a008c00b81f310460fbc35b92170d363d0c9cb952b08960274502473b80c2019c0318f2301fe3cfc79382070e76413a79fc03700c2019c0318f2301fe031c062801f038a072c0e6812110fa2204443886f029e029c10183a9011e3cbc79f82d505b251047a151dd80ce018c9d88a550bd619f4a6f8a590c1e297a359c06100ce1acc7ab84a51eb1413e01b81d502413ce601180170cb6548a359cf3900c2019c0318f23007204648278f2f02da413c030806700c63c8c7ac81990b9217f42f88f5b13aa271c35986b10ffa1f1c2de504f80c2019c0318f230d6a3d6c2e48f58a0131bcc7b0c7cb0b813ce603080671d5e3d6278dc7950e453abe2fb85fd29be29ea4e1c6610b2217024dbc0c9017a146c2bf485382e6480c035456790a6159a35fc2af216d0fb603380630f961f142f6403987da00e424180c9017a1afc32e857e8e431f748c046bf890652e41f6c0390e4219a4a08806725b23c6c1f686bf136e3d844e190a3207a1a8c4f849c38906019c03194e50942129c84c90070b72172452a49b78cd20fb435f9411090601844db94e5092a12342e3848714aa16e47a849b78cd250440319531092240442e789ec8d7f031405e81f1032209521f6c01f002e1b1432f865b0322051201cc72107da270c78d953325b219a4a08806700c6125c01c84a7200e17244f6403980ce3ce43348063214641d480480df0a660c0c105835b209e00cc35f8039207a1a8c4db89aa8d7f031405e806700ae1af435f88450322094c0e681ef1f66020c16e91dc9387270c24b89c31d5e120c033883d10463d16a97950e936b14f402b820b0b9e26d478cc0dd0606255c8f1885f000601aa757c4832971270e033806113863d242498f4c93873c641f687210cd25044241950d1d5e270c0c8849300ce018c03095029d5f120c06480bd0afa019c032806300c2015c7a28f591e4a3cec29e820b09121c0c7a985070a2e3d7478989a501b23abaa86c72100ce0184a868f5900c63c942e78669282227b2a86c7210cd25044241950d2a5e544c2e389ecaa27019c03180611e46208c2e488412a6d543603380611fab124c24f8f4e9e33019c0308f1887db019c03083ed1faa)))) (q (q (ReplayFast.packedGroup 6 0x55be202854b09cd55b625a80470979536e3c388070d961d9ca6d556b8fde1f42aa2c0c101865512ab4c4ed0a8614aaab3d30b0d8128a601c8a28aacb00e45235563a2ea0e8aa20c7dd28815586012802705a6033c276538591e24e12aafc0f300f955764b5934aaab743146ac55598aea0342aabc59b0055486e90d9180a6971d9c9a5555582ba17aaaa9c23301a1554620684eca6df19944c88999124e25549b7554f907a5342aa6c83f1071552e3f985e2aa9324b44b155478fda1c8aaa2c2d3005213b282ec7db20ba4d42aa1c59d0055382e30286091c15550630286091c1954fe3e587c50bc554f621b94c0aa77085408681c4aa7303dc2c155378be65212a9ac7ed0e313f7e7ef85ac83c74e1c0f155338ac21ceaa98c0f9067552e630394b8aa5f17e43078df6aa5744a43e8552380560d4ca90c59d0fa145ce2c5934322e616aa9d0c59d02be4e82842d0851e99253e49c894eaa3f046c3fd551b88de408aa8cd37d0b65545e30285b292eb4a0c1ee496f92ea25bc3a555138452543e90a90c48517111414586f8aa1b083406847bf8f7e0e8aa81c2290e7553f63b28ed483e718142f781f2a9f70c3419d54e5807228f2a71c26f062a0b4aa61c0c1017e0b4c01281c2a97f180c30285ef1c0952e630185ef15bd51e64039478a96f17e4578547f8eca1d9c5d954798ece5212a3acedb0eda3b4a540d4750eca1d9c540547594fe1db4543545f900e0ec419f8589295551062fc94849b1b037c6c64b0d8cbe2c32a1ec651297d4c3610e930ca0df00f4837500b8fba402a7a1c0df1e853c4e2a78f12a37f037c8df5439875e51d29f2c0e527c950ce299943286e3037c1b843a7843e0e9a996c20b26594c4e29f9312a60b154c9824b4b8a6a2d2a7fec7671ff93e6e3ee8f9a9e5f0ec4797527181ea49c20f6c05d03d950be24b950ea8431904a3f44f5841213d2a0dc6572985506612193d484fb00cc13e54138a7e50f2a04c72728415016188942ea7ef1624a3c53d7907a517a0d5c10303554cae01b932a934f038c4d349a580be2692886c65522191ade10c86b6824300dc090538d8cca53ea9c1c7672831361e3f78d86a6a31d94a5b5333863a502298fc64727ad4c5632c941aa5d303d497450f38fa643ca93bc779271923a610c88e89083210493b52d98266531a0d3c041034d4aee10c9314a2d31d4c8b450e5862a439290bd16f242e028a916c4e909ce00a4205938305a1485e00d801d059a033c27352038e0e21228eec1bd0c6a468e3e783aaa2df030406182cd0052139a8b0c55f0d51455e42c90cca2870924a64510d837a3ce2884c26705450b8686f82e0a13b01a420884b8a0e70c3c154506f8b52048a833c267054d41769a89180a0b31b443bc86f4a0af504c3ad504f81ba2122826c7cf07093f0e1f28fc2a04f0fac6ce502587ee1182424d3331091408e3f785990d1e178a80cc68f27a1402e2c4900a96b32d641d683b116d12dae1d683b116d5402e7cd85f322dd401e49385ac970f19045c34d978e621cac6cb4ecb8e621cac7654ffd883a50627f6cfed1ffa1dbc3b68e429ffb3fb476887731c9d3fb63b287690ece39127daccd30ee239e27cdc5f30b12174a5c3c64f0c9a2e1a149c2931f3640627d9c65b0b792a3e5798645151d3ec607c80f50d893d163998f449f5b1ccc39687371d9d3e5e3fa86cf0e3130be61a872b185d3d567aa91429f1b03c419d4f5b87560b9c8a64f55892e545a7a4cc2d1e8b1cdc63f4e15883a106c6114e138e4a1ccc3988e189c2338547098e1091d304544744f43894e1a9c2b44f3f81ce4c7a79dc269051d3ce62c986349e6f08649e74f2f8c8a468a794c7d123de3c9e36d802a9e470ff49594f138eaa50e2311c26f22c1109610b83a9062e0ddc086816907aa072c2cc86230fde178a01fc03f09361b9c2124f11821a4812757c77b0dba136c3ac4d9d81ea0cea538c03101ba01aa531ca631b7e17cc6eb4a638bde17e46e34a618f5a44324ecc04d013d27462fa85fb0c0239b24e6c9cd14b217e452a49cd8c0a17cc531403b8e0e367201cc03b0072125c031806109263c924dbc66503f923de1a28362918319842e048898efe4782436c6410b1616aa435c92712a21aba429c2611d351ceea0286ae8d6f18bc0e246b5840603848f146b386ce4f8222cc8ef0f21115e4bb879087df168c3e8429383b2073c7cb4057921e1e4201cc6b70072124c01d4039807203fc01d81190906018c03083ef0d6a3cc40cc820300ae14c422c84570a6e3d7c4e889c9029e3d74a7188890d66271c4368f53082e00f44e281210a163c4a02bc3ef00c200e408c80630d6a066479880651e7600ec24180c9017a015c42984891ea61acc39d8f5d1e260fec14981d909de26e4992857c90a7018401c811900c6066401d84831ebe1214a7e8f53139a3ce441e86c68d6b00eca9a83ef007600e424180c9017a1ad42c1484b87c21abc4aa88f68d6b03fc06280bd00c2007c00b869d0d6a50447b1820b0a7a173c28c89c91122090c4a589db0ce6185c0e28f2903aa18647898f5d0a1602821f7c0610076546401d8483007201840b68f312a6a54bc1f74293806e020c07f82030242035c437886b111621344ab829302991cee06480bd0a2e15fa35bc49700750fa61f488228a33082c174c5cf029d00ee17485190075) (q (ReplayFast.packedGroup 6 0x47244c584111272588486b963d2c4541deafa94df1476388c2bd8c450fae20241a39669198e59442af8db1149a51b4192963d0f0e1e2419a90771c321aeca9a56879012131c2af95e92b86304ab42c6070fae2024b28855f2b86303283bc4c70abe41dab37c59b2ad557d6a6f8c8a9c5f162c3eb8e2f183e317c1d995f49c5f20246db966f1c5d5a0e01c8a48ad03166c233840eacff11bc3e8871f21f20dd41ca567d8fe61f442c3859d0b3616b487a811906c551b619283b328d959ee1d990f6a70b18fc9c2861aacf30e3490656778b361f42b3ac54309d159ce1a3877f2c8206e4b34963d0de61bd421890f4ace324e430e566f876619ac11594a0acdb17c43058b00acd717dc3088af0acd304f4146836299b337241d98cd887270e4c40256678b1a19ac8b25351898e4d42b32c43f0ded598e1928c16acc3099c38f565f8a9a139a8aac41722a959763679630acb71c7cab8d5712cb30c74151565788de12f2b2ac6cf0ded594e2379554ac6311bcab855378fba54da8d1d63108de1fcc38f85e30c46468aacfc7f508de1c7a711d59f1c455936b2685aaaca3162c2638603082e156c2d5964f89fe593648a892aac970c941f056498ab6456e8ad9180ac8f162c4c4564583ee07ec07480a2ac87131c8b950d78b16435a750c01b0052112a72ec809100e3a82711ce230c9218fc7104e239c46190c72e5641ac62453437a53ed8d9e4fb2b1fcde90c9237e2b1ec6d50da6584ab1dc68f26290fb636a9613105e0fb2520c039148158d6b1a8a42ac731814304860d15c53ed67da87650ed6335272fc809100e397ab1bc6650efe007404d84452ad158d6303860b1c1d58ce6a686031a4158c63e686d5229154be32386411d4936fe6df860f1b5152fe69886091a35290e58a8ae90c062bf251fca43297e54bc51f562f9cc2486472c55178c8e545a8b9c64122e5581e39b8ab2abdf00942d195ea9487581caf78a42ac5b18fc73156079caa39b42fe8df8abdf17cc3048e00a21b11e438e4a4781ee4692521ce0f0be23a3251fce5b0bee37f251dc6632c4a1104219844714760d1c8c8814106be0d8c1c78285229a581cb0981b5017a096a51dd625221a111c21d84330882198c1a3814106c60a14b039613044200e451d8a47148629345208649272e131ca258a3ea21b198c2c9910d037a18e42a695eeac5715342a7958eac4b198cb1256298d9a1e243a356278fa65212b12c1410b8558860308067017a0324b1056238dee068c8a656218b0212e2b0fd5c12c3b08440fb561b81d60cdab0ccb0f0bf63a12b0bc6130bf2183c56f56158b2255aab09d603005658460dc9148ac1f583c30086151c01583e57185fd16015836061869aac1719ac74f560999c6486466e560783fa07dca2981b9017a00aab02ceb50cd63a72b01c35106a600aab00c23f03fa039c0cc55ff8daa09e2afec25b03f157ce06780c3066d57060fb81fb01d2096a683d5c11a1a341c6858d111a1e157caf955fba1ae486471855f99db60c9467d55f79012201c75a55f58cd643b2af9c4c72bd1351640488071a894d664cd9358aad355a42944d398fba1f7c69c55f1931624e486b50bf8c9242faaf7c4412bdb0ffc27355eb86a21b543e855e98cd64e148594cc7998e1da4af3c76b0eca3322af2c55f0ab6381a66fccdf1d661dac6704cdf8eca1dc466f55d5abaa1dac3b28cfcabc7578c3b4876b1995578e67d87771ca1578633181350b85577e3b2876b19cd577614f95db8e3e1c6caecc55308f154f63bf953c9193068c31043dd864a232447a82e5011607f411083dcab4b2024ad255d791e60f826a9c7db0fbe354aaeacedb0ee233eaae9c7ed1e51331e6638e4f0eee33e249ac93d126a4592663c76f0ee2331aae8c9351279563e41d958e99db57443b8876d19d95746768877519f1556e7688cf92ab61dd490755cf82c217b2ae6d5cd0c8618fc71f55cd9d4a192471c55cb8fea572636d87d0ab8f03ac04f55c5ab8a3a943228baeab8b18fc3258ba6ab870eccace5149a2920eaaae0c63f0c9236d2adfc585230156f61158a98ab771fcc3e8519d9142467271dce3b171e19245d74e3b8ca2192c71f4b8b9c7619243258b8aab73194459a4e3b9c7619445d455b78fea3ca2adac6550b26014c02785c09a5f34bc31f8d30972756d431f8645172556d672e864b172156ce3ba8970ab5b1904ad655b18b1656be2c48e849743193c5d051a58cca4692ad6c41d22e556ae32086471d4156a63b995a7883a51725d0c6410c8e2e82ad2c58b28b9568e1d99484ab430ecc4d1559f8c8219343238e32aaf30ab49a54963aaf2258a9bfc6fb0dea11149bf559d84561ceaacdc7f50709566631887d0ab2f032c129545d8fae5172acac08b05c9564e0a5892f112a05faac8c7f308de178aac7c7e71071563602580a4a3bb19648ee44c588161312743c5f30c0a3a1aac4c7672b11562e4af8ffc9c87390c3ba8773198d390e67687771c8556263b5876919890b8e86f82e2ab0f02344d189170a052e265c49587170619245c955878c9619447114b898c9a191c3278b88ab0b012c0505583973619447135581845248a2abfc32105ed55f62a186bcaaf703b40505579925a16ca435c86b0b6555de2d081c10c6955d68c0899112ba249c2d385aaaae7150c27353b9a77216caab8c7f30e31) (ReplayFast.packedGroup 6 0x390e3328141279538be90c894107d934960da86650ada34940684e01830e062c0fb4d53886a578269ed5d10ba1349604a85229a1f1a5c23585ea99cb153c26284ec8adb15b4aac4cafa6863236a6e874495b3019c93f4ad78052168a55fc46b0f452af6ac5885094f306f4b0f4a6b823216ca52cc4c7083a21b48b9892b034625acabc83aa94af47bc2264a3bab12390a51bcab7199a08ac33586aa946b34245698dbb126b163449a4a2ba2920eac0128a2a926b19ac49a9218946310242404a2b8052168c13a4a1f9fb6403c0b6903e941b105c850909f09e63eba505c0292bdd281e18e84f8907759ac6fb85fb15b91ff60de914d06c604cc89983cb077e28120f9c1f3037a0d1c41d87fc940b537c1ca4a01acda38042fa8ae28ffb07cc0de8347075645341b18133077e280441a882f079644cc3fe83949403196431b922d242e45bc06695fc937b181c2f78ad490774524010967287db201c3b595a083e728ec0f98c5103e626f41f68a6f2ce50fb60f9880907da3b14672877114010fb641d860507d920ee0f989bd24ce20ec544967287db20240f995ab0fae26f4933883f07da0f2c5068a87143e28d43b892f483e726f451d81f3140e281452b9672940f26f451d81f314b259ca502c1f3137a28ec5028a0b140d28763088dfc940f28ec933883b140d282e4de9267147617e4309860f1416018c03389cd105e17aa505c1f3137a0d1cb1b8a3b2c7a282c3bf83630df204cc21b8adc94170d1cb1e82852c2659bc6234a05a4ce20ec5028a0794be59ca502c63f1f6a201c933883f0fa659cc1e58a0514324bd451541f3937a07cc50389bd14d659ca503ca07141259ca503c64719be1f5c4039267107e20ecb398a7707962874517860525e907ce40389bd03e6577c5008a0b2ce5280632087d7137a499c41f83ed14f2405451843edace626f20f9c9bd03e61d943b58a112ce507ce4de926710760d1c3bf963703e60fb430185ef0c0a32fc66e8a1514010fb60f989bd24ce20ec1a3877f2c6e59ccb208023142a068c5198039140e280c1f693cc94671f749a741f383e626f2500c4370fde58f437c87d1050a166cb0941f3900e0d1c933883f10761dfcb39964100ca019c0d1882f105a07cc38e8a01076628dc51c872b14652806b1b80230c821f5c933883f0cca1dfcad2898b1036104449c88cd0de61becab4921907da09ec0458a2d05c926f61df89bd18e626f451d8c4b137a318c51d8e23157a26f472e8a01198e2f4472e87d32cc659ec60b4a5d8b3643d2500c7d3068e331c71e8ce71baa0ecc4c5893921ae068c1e5914d1a960d8c3ef811902661fec58949bd877e2af46638a3b137a31446348bd7183a202430287d3068e59a451d8e2307664bd44d188510796287c496934d2c7a1f746a9967d1a7926f655e8cc71476388c4038a5d137a31243e986051402330c6da92f507963492500cbcf0abe305430287d315ae4bd455492d917d126f652e8abd198e28ec71189bd186e28ec5e58c110abe131c40387d3076651b44c587870f1224e439b8c4f21663094b2e8c46937b297455e8a3b1c462afc5e48605098e157c1e595e920ba0d1cb3489bd195628046468caf2c7a431442c967c937b131c302855f2bd21fe41a38ad9137a04cc1b1914d0346435c49e8993218a2f024dec3472cd20e544de8ab92c7a41da56cc6050ff205ac11583950d5e0d7c08c9376957f2af46638abf100e303c30287d31476388c97a83cb17c52afe2638abd0c0a29742af8a3b1c4657a482e8cc7157e2b6454f834702660d8c8a681b91836304c4f390f50d9e59ba56cca3b1c46331cb288abd0c0a201c3e9953525ea0f2c5f04abf8c0a131c82e855f100e1fe43e9834702d6570cb4396851836279c3f786cf2cfd29766358807157a1f4c1a39669198e28ec7118abf1c4a297486084c72c7a25c44c58991127242cc72c956b0b3a166c87a8363079604cc69990f315f52afe4038abd0fa6331c51d8e230c0a2afc6648db725ea0f2c6944abf957a181451d8e23098e2b647178d0f157d38be1a3813325b20d8c8c88c949a1f0d1cb348a112c7a32c43fc816b0456512c66d956b21f20f2c1ca4ad99a1e2af430283471c5e2b6409992d906c634448c8d14d0fbe068c9a6893d21ad38be51d8e23198e594455e86050b16201c3e983b325ea262c42890ed0796347c49c934d0cd219ac86b87db1a7e068c8d18d549a1f2af430288070ff20d1cb348cc71476388c6878a372c7a0f2c0b58347072a38bc83bd0f92ad5343e30287d3198e28ec71192f507962fca55ec3bf157a28eca6f8e5d198e388c7648ce91cda375c3eb9014957b2af463483bf100e2af41a39669198e28ec71194df1c72338c7318a771d6e374c2af87d72c7a2b5ca368b0f0f0e1e240998eb106c61fb438c82850fa2101cb094abd9476388c83b83bf1012331c51d8abd1cf633ec6f287d72bf259ea56bc7d70c0e570a55eca3b079646446438c51157a157c6204abd8fae20246638d0f157a405456b4d0f9076331c6878bd692b3256447c83de9a1f181c2c587d71012570c68792691b9619ac95286a8a0ef0efc83b8a3b2c47537c62a55f5864a304283bd07729be2f6a83bc7d72bea20246638a3b1c46537c83b9623202a36e2b11d535184158863f684690e3154d626387d710120d1cb348cc70766))) (q (ReplayFast.packedGroup 6 0x10441e595e107292af63e98c1525ea2fa251bc16b072928d62cd86d92b75258e20e89631ff926f62cd93ee87bb1dd43b38cfa835706ac1ee890183e631ba1eec3bf03560f740f98bd287bb0f740f981ab189a07cc63d86050c8e07cc48083cb0fa6201c3b592f5202a353a480c1f318310f760d5836983e6537c63f41ab877e0da40d58a3512020da41ee81ab2c76397460b87750faa1cc47518641269d26263ea90f6920306ac1b487311cd50da60d594df1cda0f74b1d94df077e375c76387672a5e33a472e87d5202a3b220d5c3dd06d206aa2abc7750b5a16ac08c86e72b2a26da1b4c3bf06d1132649c964686d307cc26489010e6233e43988605068e1c9c39a898914b233241e583cd079e18143f78a11192a33d465e87df218a11bc2b6934d13220da449e892703464d0cb23886d098219a42088556931358ec670490187961814323963b0faa1cc44808de307663acc404955a92031cc43ba83cb0c0a191c3ea88070fb24bd45f948db883a225490985b28fb31cc460f461f868e45341d58363055a04647ef45579a4a1e7c2ab44c9a9be13245ed458f8d2e20e2264d4df19161dd4b1d95f70c8e1f5480a8c2086d30d1c84f83ab0f96188c38f41ab877e588c1ee963b03561cc483b41abac460f741e581ab17950c8e07287a9060a43a20d5cbe518a21f54b1d87d91cbe0d1c62487ef0b8a0e5c3ef890112e2268c4c588db11e626444a0896921e64d4ca4281ab0b0e1f042c78c11213e0db41b583d9283e068c18186a10d6a132430f41ab8d961f7c3ea89850682262c4b4935312e2264487989a3128223cc46d81cd290a1c9c60883d9283e0c8c11186a11312186c0d584c91d360da2480c3b31a5d108e480842287bb0efc1ee48958faa201c55e47d98eea1d9c66943dd912a54d41ee8e5d03e633b44de8c170fb24b6469c8a370c82318a51bca370be631623ecd4df2a6a0f7444a81f319da26f460b83cb245a298c58086411cfe350c3ec8b089603298c69c8e5d146f1f5451b948494c718342f98b00946f0ecc51ac73119cd26f61ee892fa9be31da44ac3dd1cd6537c1ee87311cd91f660a583951ff10f76a9a834729be07cc67683dd1c461f6496c813306c645340d18a35112a24bcafb8c6d1a12162cafd96052c8d2256a108c208fb354d41ee8e2303e633b41a387d529be0f2c44a89bd14c61f640d1892f992618143ea87df125e04641b1827b2aea107451b880914664bd46604a37998638d440392f48fb30d1c515914d0fb228da531c605068e341c3ef94210346453451bc363023224ba4dec9bd1cbe28da4decdbb1b7a37146d98dc314c61634335855f098e4e1244ace23068e1f54afb8c91137a22540d18e2f2a9122561a389bd2bee48b43ea8a2b229a20d41b181192ab22254695947314b2356a4decdd31bca26f46dc4c919cb6335c6e38e7d15fa389c4e8855f2b850f760f98ced2a6a0d1ca6f8665146a324496c813306c609ec8a681a31a1650841ee8c939a8a324a1eec605068e0d8c8a681a304f6191c3ea83dd179e28cc3988cda87bb43144c983b325ea0f747ed4d0b8c8e57dc6108c6d1a125824b239343243258147da8e9e9a131f544a089a307662f6a648ca350cca07cc6769535068e1f54a6f83cb1922068c684860529de35146858c938c0a191c3ea8c9314661cc469f4c939a6e324c1d995369a13068c32387d52a923424717d5f70c8e5564abc8b21160e38bc56055798b16191c303822b199e3a7c6868cdc999f1f940a58cceaab32c3c6718eb7045634361d9916e9a1734345198d0aaa93344c6ad8c971a8238bc6a454ef8fbe24bc08c9449872a0d7aa10c605284228cc3988dcca8431cc46e8528387664a0ca0f4d3d99c6405475b4d098c8e374c56d8dcf0cd6162c3038cd98fca5122648c3cb245a537c32381f319da0d1c515961f0fb220d408c892f2bee22546898d5d202a325a497c6470c0a46044c88927263e16b43dc858b19b24dd244ac6472bee324444a8b23202a2b0244ac6070456342449788f9112a507c0bf814b19b9342698f94211d0932466e98adb1b9e19ac30394ee946b07cc6769535068e537c51a92d902660d8c8a681a31cbe1f54aac8c910fbe34244c891810e62431a697c7311b89342647887312c5d333e3358d3c946b0f2ca9a8e5f03e633b43ea94df1a12068c51a8a37aab25524648861321e608ac4cc950f12aa20641d98a37199d34261e5834729be45341ca9132992334bc6998d09202a3242aa4cad3156e2becaa48af2aab3398c66b8dc71cfa552631f9014aa6b537c0de83cb068e4534899836329bb04cc1ca54738c0a181c565544d837a0d1c84f944b906a4e22a24c14b1a794d5eaa48ffc9a7b34f430e44ffa6ae13fa9e6c46f0e394f2e0129610a69f405463a52a5813626da93fc14b295d49a60d181f6a45b4f8c0b2802506a6452290bc41b28b942ce31f85fb289242ca909c1192425468e027925c937b26f452c51918abe1cea860c55f0b1a131c33585fb27093f7e7ef90c09f6b130419283b30faa206c46682e5011625f4476896127061d0c2088fb528d945be4b888f32c9533b667687650ed61d9c6774d2f8c8e34ba860c6cb0e8d427ea269148a0ef191c31f8e60a0bb106cad24fdb9012201c7594ea99012201c7544fb58ab2148a7d7c8ed0d9651ca51aca351b79) (q (ReplayFast.packedGroup 6 0x33663e385ba950b0084a014a598a2a1b1a51dcd5b1d3a052c5904a13907a197c2b78a118d7a1b1c3448236941f0ff423e48db8d961d12394c7291db1187e39a8731186509b61368421868e05041b181ab0cbe20f441187850b86108422185150d121b1c1e6828f004208da210c5c30a2a1af2136c3bf04d90d060a58ff884db0d1c676826d0356197c3fe8341082b1e1493a43418c3e0d0420a86410e623aca20ac34107961f5420a87311fb6356497a8cf8882b0d043988de28683187c1a086410e6231aa1a1c36329ba0d721a0c6cb100e0f2c1e7861f0ff21f540d581cd14b21cc408e8ce11422283c5098c950b1643144c88927130e1cd443685ad06820d0c65e8421082a046442388db06c621f466d914d023e068c51d8d2e94b3201c3ea81ab0e620474ad18c1e947719a466c495f8b1616246e4461f8e62314a136c34704d9155e340938884db06ac32f826d0c3e28ec5428a8b19be155c67d8eb50b1634dc54595f7141234222abc26d0c3e2a140d58a8b19be28241df81ab0aae236e32f883d0d0a0f3c1e682b28aaf06ac54595f71476236c52c8ccb1b72155c6fa48db8faa257c71c88511252236a66fc26d0c3e2a140d58a8b1412197c66b8e7b1c4e337c69bc8451a0d337e5458e63098e371c1d987d529b6476a669c83d25fd2a2e33e9314950b54440d5461f8c3e09b2537c8451473092432f86c6942b4544825498984863f0a30fc1ab0cbe20f4342963b079e1fbc1e583cd077e0acc54283dd2bee29bc30f8cfb1bca3ad470e83b30c82162c90b461f83561a141e787ef107a0f3432f82b307962a1453781ab107a1a141e58a85079e197c1e682b32c76187c3208eb70e66382230fd63b035620f434283cb150a57dc1ee83cf079a0efc8ed87870faa26242c5861f19a653242ac856f14722854a368a8a99a7090c12381e51f860d7a4c4ceb71ba6257c6718325131129be52f856f1cfa29bc7094a858cbe2104a0c86c1048e3f0a520d671131524ce32085890fca052c66c85d1034624cc0fb8a2f924e40022abc3b320b909b63fe826d0aae334c504ca090c82190c7134a099cc6193471c455784da24041df85570c8215de2bb87ed1cee1c9473e457794be0f3c3fe81ab279628ac49787d11cfa0f3466f8a851411155e3fe85570ffa29dc1e781ab27960f2c5178a2b125e1f4469783cd19be19a434496132aa244bc2bb8363082204640998d3692031ff40d593cb0fce28ac4978d3900c2019c4808a410c82539269cc7e7198534de7318e851a9249fc5874d2f907a0f342b794c9048634960f294489a17018403389012d0528a60308067120228a2684ce7b1bca39441d995a684db09b40d5883d0cbe341e3c2882299a706ac32f8785276d0fb63f2925284db09b41f64a85835606d42b786db2c26026c5378689046e55444db80510aed29be41e883929921e7c11b426d877e09b2504c7251ced09b613687e70fda28245458725150928263f687e714de334c0da81ab1012282267bc58b0b1a396a504c7ed0fce20f48778763079a20d4504856f04425322669c7ed0fce06ac41e90ef0ec620248a483cd079e20d4010856f299208845048a6f99fa1c9467b4a098faa4a0c5378de684db06ac41e90ef0ec620243fe93cb0faa28ac4978a0904da28e450a952907662622136c1ab107a4f2c3fe8a2b125e0f341e58a2f0fa206d40d190ef0ec620242b78cdf2c2609b41b1811903ca04cca6486690d1255442bb8d070822334c66b8c9719ba49fc5604d079cfa35745918e9f0b16336266fd1ef081a15da669c7d10faa1b6c80a8a6f8e4a3782517c13d01360d7c4db8243072928260d5883d21de1d8c661806100ce240401c96831406405451449018ae612f21f6c3bf0ffa240466f87d507da29bc5048a2f14e6333e403901492031f9c2abc7ed1d6e1c9475843ed83564f2c3fe87d519be24044978cc31ba6257cafb8eb51d6e398c6718e8507da0c944768589125a25d446582210aad330e0da87fd03560f346618363225e0a3c00e80530aee58ac2764cc38ade20f432f81e50d8d24be0da87c70b46008c8f7840b079a15de41e865f0ade148c0f3809529921a24068456f8aee15bc068490194561f9c6e995f71a7906ae4978901077e06aa1b4c411097506ae1a381aa83e71f4ca2041ab8796330c0d58369125e537c0f9814106be0d8c8a681a3199e31945198c5a999f46241ca4cc38356164ca26436986d224be1a3892e99831eb48744c93900e190caf84c918fe61f44631c6d91e4d305623786692aa92f3eae5802a92b71834555492f925e256c3988c74957b10bc2e04a0580a61134014828e925f24bc4adc1ab077e256c0a08363229a068c55e8a33140a46243988c5e946717e45194abd92b605041b1914d037a281496c8c692312201c3b38c150c922af45e74c158e6a30a46a98c38957b2af42fc8c56940b0f2c0a08a0506bd2bfe2fc861315fd256e1df895a96131634667495ba9be3224a6f814106c645340de895b0c7e31b2580cdcf076633724afcdd30766338a4adc6cb29be05041b1914d037a068c13d835f16020f2c36595f707ba198c3ea83952312257c2e184110dd2256c4b0893911da48641d98dce92bf4624b04893d12be1ba420895e09603537c0a08363229a06f4afb83dd04f60d7c3ea8dd319c60ecc428895f0dd2) (ReplayFast.packedGroup 6 0x273452f85ef14f555661c4835ea7cb0c149f254ef82da585a8a1c65929dd337e04e8cde91b71d9c46d4cdb8cb2336a5d0c84522852e4e5d08b9285171e0c14553938efe4e4aa0dc77b28354cae06b932aa9af194ca6b4af18cb22bc2a79c7812ab14f1e32a93c69b0f196c6c3542580525092a76c05d29d952ae40394aaa9131f54a79529f811252228efc05b23bd114e42284528a4b0c1c94f45238a4a208429150d38e0e434c01d561784063cc28dfc8b710ca01ac00282989f7f05cc8df8491226a267400880031f7d50ee042943aac2701148cd55b38faa56cab08c80b0c8e1f5c1d693b8865f0cc419780d0ac1f190c4284e69907a194c734560980a2454c0a2535d907a4d72b02c83d23b60f1c1e2854901a203e41f951558c9a4552afec051089557ee1a5835eabf313c482055f1906e1b12af7c211063e1af4af4c0f7240d577e12895d0a2f719142c5811b0b5a45ec79755d1878e0f140684e698d021b0a705c2290c961aaa6fdce0b1bf6183c73455c3ab863b6c3b78e50ab871d943b48e529fa73f4c7a6816f1ff156be023807eab571d6c8728722aa4f50bca935089a12a173c84455a79d464002ad2c1570709568e3e387c9022d5546b01802b024e06e42ce9550ab43039c05155958da610cc3794f1f82f205b478f558b83ea4f8c0cb5589912e2182abcc7130fa155d61249324aacb58fc323864d1bd934e63fa871e9a2f345c69c4e35888e38d2aadc64903e5556636a82830de9554e10681caaaa3056408b55498fee59da8d3c28d234d54d61338d44aa530abc8715521868a4fba16fc2af05bd535e33e93d09f973f2c79694d71e2d544631f95e8aa0310cc2ca85c0a8db09a4a36519f8fe6548271fce3f1cda19247134e3f8c8e193471f50478eee156c324873aa08b072c0fc4fa38266467a7cfc1b9025a07ea7cecf9d20be3e8c16d90469f3b3e7416b82dd1f3d3e767ce82d9208953be09681bb03f51d2640582af0e912bc60dd8af0a9cb0c3416754cd8b325332886c577221952fe06794bea9b74ef493b54c9861a0b2a8e6c0cb239952fe0618332a97309a41685499868e0d7aa49c215021a0582a39c217039535fe1ff802a9adb35b46b786091afd35b63028d6ca8db033c1654fc19e4a3f347e08f1ca89b053c00489569e6303fc0a74f259e623c940bc8fe69e6305b40b78f30a8830c5c16942b78e860adaa10c40b09c9507e031821b0222555c0b45419870a086c0b14d17a97e183c68b53cba5d629768008a5ca76f168c085835ea6a735149a7c31b05494c562a8847aa5ff37941578d68a5eb173ca1d52eb868a5332968c4d90a41494e2719276a46b19642d081bb245a597c31c522d8cb2333431a84e7037644c290bccf72b5e398a909c1b70c69345e68b8d1b0c0a34828d3d0f51e4e469a905c7f51d461f428d3c12d06bd45be4b48746a2bb0ff47935151ac2e583a6b6c60f1ad9427e1c2907782221f4282ec48f2a0140063fb95209fbf1bd43e686d30daa0d8c7dac12d005532de65c8605196d3c9e1a4834b005538d62198e349d470d347514f19809a48d2763c0cd08f53ace2cc8ccc9d470d3c0154e7f807227a273bc31d05492b8e5718add0c2637e2571c60d0c0a2b8a72fc05d1e3138d60a08de09c5f19242ad86ae94870d941b1834507292876b1a8a43143a39b26f0d4bb06c60d240154dc9875a543a3f3c14106c908ce0db823303ed182e30587e69b7f1fdc2ce834f0fa136c633190bd005604bc2de4d458fee469a6a1c09d292534f609983649a7358cc69a4d379a6e36c46e386031bad34de6df86090c0a36b241dd4b910753496028844b068a47ba084c10902161f42685c0c3019a096a684c23f2aa5337e3329316999f30bc6194ccd8cb218ca661c25b03e92c3608785e89573156c55c4b01846e03440498b0c95e3168431a4ad58fa617cca4c4ad38ac257946f54ab9882e180c85043bb87764b42542c65f26911f9e3f38dc68c17182c2f9860b0c1a2b52515c59f09cd28a600b802300c2019c22884ba88430efc1e584209203180457d460b9b76180456945f1920217c430585f51c09284e73e8b230bea3a7a3f3cdcf0bea2b6a210c7e70841280e304861515e124be49785f30c1a2ae2497cccd0c022ada3f3c7f90fce337c39896828fcf0d1c1e781ab107a197c2b986bd0d8e1a2412182471a4a1f9a3fec58b0c8229023f3d149150a0eaa2bbc7f30e35146e9f18198884306ac1e784210d0a0f34a088a12884306ac32f883d10460d1c3fe8b01084233b413687d50aee1b1c360851b0cd207e40fe81a3023204cc3f38d0d1a1257dc67b89010c82187449e89411252268c2d8841b076636c2480ce5b15fa17fc6fe47e7925e06ac67687d5120234e46858a292aca00e46678a028aef0d1c210892f0ffa15dc3f38a2b198607940108017241515de0d5824304422c04210826d1a1a15dc73d8b210c1638722f8cae90be22c1a697c46709792c060d58573084209b432f883d19a61b1c1108243160234342bb8e7b1d3a17d45904d0d99ae33742fa8ac096031f9c8ae4577884233b41368347100e1ff43ea94df1a1215dc3208b010bea2b6c6868b2296033a7c6e78b0122dd24be3fe93cb03561f1c4978a2a9a13398c74285f5161d33e62f492eb0bc5338625e956d23a1337e0d583cf079a284a66dc1bd0c71))))) (q (q (q (ReplayFast.packedGroup 6 0xd748c69201809e05127f5c60d0c2639927e2c3af28d13e567ca8fc48bab17542ed91aa9f1340e479681771fc93e1606d92009a1b343416d82d71f1134367c282d91fd52ade55b8d0caea31fdc2f352138cb2484a6c5c8091016362aba7c6650a413f66ba78fd909ee3df2ba7c4fd09e23dea6a3c0df1a8e5a6aba6c5310d4e12342b4574b803a11eaba4c05308a1246e278969b0e86244648d891109995a6e278969aae8f0c2c91e57458c0a31ba0aac155022d212e1da864b109551c61da9470ae87085c1d5423b84761b12ba0c23b0d812cd610c8627038d2a7e59a8a9ea6f7162c9bd861a982f191c3258b30966b2cd4115822716552cd660b822516692a7e5558a9f04522a325aac3b5075a2d52b9fc3b3076a2d12b9ec04700f95cee9de844899271da4649573984523cbab9bc5912b755cd625686f29f4302347d0539587124e52a34c33f28d12b563ee8ad4a32319248c857338abe1abab98c5890be616b2b97c3af055e0c9442e5171823616b2149d0c522e242da0e8c29303a15cb624084b4ac23197c93a55058cb64e6aa81c6e52c4d25d61d68974a2df04eca824c8d898e1da4646861aa02b1074b0848c58f921f3438c42df85be0abc8b788c49e6b1dc480a4f0f91a242da786c64b0762202c11489749e173c3479a8f0b05ae3c3a79ac2d905b63cd2a38c64b2a05491e3e494709e7b3db43738f769e6747d422f49a5934a491c27a4f0d9e1a3ccc16e8f3cadf31fb436b96f8ae57166431d537f8efe4dfab94c7c906b95c9e9e192f70a4d5c963bf86f29ec319842208f612725572640387690ca225c299dc7ed2b913c7e013859f26763c7c31957239736191c5d757218c96191c5ca571f85f603ac05042838daa0a0c9c9571d900e1d94b13571b8d1e4a22b8cc8a507e5508e0779422ae2f0924360533990be01aa28bc4bb097a039c28b9338ae2b062c2f357138c0a18345894b038c1a2c0a073c0ed01ce12f2b88c1a703315c3e12686c6ae1b1df436b875aae170b0c164828eae131e543ad57078db21f42abfc3ad216e0f64156957eae0b087c34d4b0d961a33e2b81c63b263217b2b80c31b23620a8c138835cadff0c6c27c56fd881618ac27656fb821200aa79bd33b1e6e18ca16fc3af05bd5bde3e8872323565bdab7cc7950e314ab600d92acadef0c6c1bd82a2adeb012405256f38f020a24a8456f18f021bd2b77c661088216eaad3d5a700555bb63f687950e355bae2cc942096e303743d68b70add3016406e83010175489691292268243076401b80d7011e1ddc09055a18ca6197c0e2404180825682b70c04b27815666a45865b00a216eaa40c58d2901405eacc83aa9f2b5b8480b8f94adcf1dfc37d56e58cc61702b71c5910b755b860ec8f94adbf1364207407981e601e2b6ec7032d61480e29f9202adb70c6416956d98a8a11fa42ec85d216d5b5e33085c2a9d753ac35e4fcd8fae193c4b84fc7803a01f20e8cf7f1f8e07447e64f999eee3dbc7bc853f04c20fdc24390d29f2b3e640e78f94a02f075480b472598f231fc6458725190931e6b6b8c7d0e5631e2b6bc7270e62320ab6ac03300d95366a6c817d02e63fe2081c103029d5b4e38f8a070e315b4613a82caad9f220409256cd8a9a289ab65c27522c548969128326ad9312b479156c787f614dc22f402f805e01b2b62c0bf019a15fab61c11102d157b62a195ec9f770cfc1cf4f1f8432070a78acfbb1e3e3c52b60caef1c62052c69556bf82da3dd25b8c30106552a565d58a9504562dc218ac26f062a0a8ab5ec10523ce0582b5dd109008a03048e856b9ab82083c0fb4ecf81de096a75cceb91cde181476756b78a96101424056b5a4ba5ace1a28387009e0d7a4a6c7011b5e22ec4a68738ad634d0422f96af801a004c85851cf8a82473ab56d6910c7218d437b83ff2cbd59063bc9640ad57137499d56a98ca61a0431a56a7830e5a960828164ad470c74154557d8436059a33fc67f2afa18cab50c60d0c9e589ab02c24f0d0a5814362569f82ba067a9d9c66b27655a7642c8720ad3714bc2b256998c965282b4bcf27005604a41af55358db211d438f535387120d14a9a9352ad2b04ec2df5693a92617b2b48c7cb0c6a18e4206965ead1f1fbc41c868f0a9a1392668c7cf0f92179a55dc14127612ade6688abb0c0a2ada686ccd719d2181c5604cd18c261834668492f925e3432b46c1332c015a2e2718632ad131c5425d5687870e4632b42c3b112e15a0e1c392f0a78b014c6bf535387124d4a285c50b278959fe3478eb2a2eb45d430e4faf8faa3ebab3ec80b044e0ec439d504f8606413a620c76f188159ee3b28769188559de16382bb035559ce10681c2a4970394925487580b221d2b38d49922c559b610585c91e6159ae0798061043e493ab31c31501a1594629b83fb08b94ae625692b884ef0b3c16582770eb11ade08686b690ff00c443f564b840e053a954c20b25513eee0bc81731f755906368875a9e73195479c563f81ba01bab1ec25b04563f9e03380631fce173c81e563790ca01b2b1ac6d726b558ce89a814ea3931dbc8e4504382e6410aa25c7c7289529e632c8a78ac5f1d5427351618c92458290cc1a9243156fe32386052b7d58ae3f7806700c6166434785ecac47173c7df436b867e0daab0bc7ed0e3d4d6e3be935a94f710eca6049cd8b8a) (q (ReplayFast.packedGroup 6 0x434c7b792f306ce4b747ba50d3862a36bea2b87f506f61c3c3e8466f8cde3dd2459c0ef1ed603cc7be80f11ee601dc7bf87ad02ea2aca438c3a911d2154410f940310e23dec896862f2a8a176c0e5875722f121c645983a911d2154410f940310e23dfa45bc73f05a521c6069805b0a5e022405d88ab075205d43538871046207341eb943129864f8400c80270dae482a459c05b27864c547bd80271efe50c40ba81cd10e115f62e280f321a615f47bc854511661c046d748b380c222cc45b88ad226a053c00193f910ee085ca018f6d01a23dc418891fd1ee536be6d788771ed900460088013029e223414c457d8b8a434c079830b0e0e14fcb19943f2ea611947bd8f7707ea150c28380470896522c2be56339212242c89a91c1029e003e0078298a1a7120c25884b31ef23ddc1fb853f2ea6434c484800f2c655e7e9678f72a89b247448c888b28995e6e03080f101a11ade99286b687070e0cbc9978f83163dd2921c303060e3dcc9218f7087070574bc78f7d06fa0e0cbcd8f790a7e59acbcec31f1f055e6e20490fcaf1f0574031852f2f1e3deabccd2492f2f14cc29a9795a6423e02bc9c37703415e4620290fcaf1f14b429885330a6a3de47c08f83080a11e403b912aa7eb47bc9fa578d9eea0de47b357898f524c82bc3d76f00be3dcc072803300de217c48191d32f0e3dbc18182612eb60a5c7c183670aaa153c7c08f7b286e594410582090b8a3d9c9f18f68af0f5dbc7b980e5006601bc43388d510be240cbc386fd2f123e0c2aa854f1f023decb28978b8b8e3dfabc4cf7301ca0c143d4945706520b5c7b85787a46e3dec2a780571f055e1607792491e125dbc0199774af0700cc99a578182d23d9abbfc26f04ce0bd4078830f1eea5df61f1833aaef714d47c1427184ce09c41b157799ee23db47b982f505ae2f4a5e8c27304de3dc413d80c301de03cc0788f7305ea0b5c5e884af0dee3cf45e94bd184de3dc416b8f7f1efa3dac353802908f217543628bd0acd714f4b358f80aeef0fac7ba577581be01babb9c0ef08aa1564bb984b5010206560ca8f74aee7011c88f8f74aee303943d68568aedf12347bf576d85ae0ca2bb5c3791ee95da68848f6caec3120c2479760aecf1534b7e5765862a5d8e1ba8f74aec344b47bc433981860c5c1738338aa4b021ca92575f9ee24f847b4445781e6115c241887688af1e9c185853f0e0e115c383853f23ea22d422f975d802600eabadc0e50616124490157599eee57b628395ecae8f038410294f8acd714c4b358f7ca6274c4c7b891f1117623bc3c6873f0e863dec3178e4ca627154410f8061062e500c1d480ef11d23dac1018f670bba46e498c93e30c4e0e0c6c596d091a7029c38091f1117623bcb0f873f0e863dec9898e4c86471e9c380830300ba097c0058013000a09947b88317059a0b4c16a83a906523da446991f510c64fa40378f791e120c8c7c0854104125282191c067062e154410f966b28063df40778535064608047b5561f8f4e1c04181878aa9f31e9c38083032942021c042800b1ee23da447e829907520c5c16a88bb059e23bc39f878ca9430c0c02e90b110f243a412f826512f20b547b8878d27ba458c39f83a522914f9638089652e8d4c4e0ff80b72496156493e92491ed6080410294a0a4fb152c03387a70e020c0ca018f7104ca47c447e88bb23a60b5c477885f1eda1e3439f956f0a0e3ddc994927d1e11492e3d38701016e07fc1818f7d00ae3de4033854b080a4f9498994031ee247c445d892311de492c3c684ef0e7e139aa50cf810c5e3da29f2c4050a961e9c35d84ed09de1cfc2b292bf12f22482989cf7d00ae3de4202854b00ce1e9c38080b703fe0c0c9898f690402081c1048f6b1ece3e042ee862b0c4a5adc9f2816302ce00641b3920b05361b5c45d9691124613bc92553e5831609348908f7f2762431c64553138e0202dc3178f81041608147b38f6b021a4c4ca188f7123e2116445d53138182342497dcf111ee92596000800b25f5233e044852f24791cf60b482b1021e4c0a111c1af1ee9015e02b822327c919be8ec8f6c84471bfc24783050f5214c4111866f08bd088e3d483050dfe123c298822308c619bea7c890a84471ea418286ff0a62115c1fb8f770026001c00687a9060a039402b832907660b5437f848f0a62017c76e8edf10c622d44b2806f05321ce439e8f091ede1b8c3ba804724ba3db416b8f710c461cfc98988ef121e21ec48c924b0ad21924111866f0bf2528202bc6ff060a1ea42988057119d4ba62498f7ea4e33dd45a5c18d1e12109624a8f7e835f07fc2128f6b2396062c01380fd021e043493881671ed23dcc2e282091f02451c1f28fc31ef23dfc41b80c1018603bc924848d1f060f5478487a90d0a1a3c1cb8257039a587c33284e51ef65944482890b23ea225c4bc891d035e1e3c2638b4a884b08041028f691f024f8c2eb85df084a5bfc7b74425a7c617742128f711ef2524c0c68f091efe12542e2816b25d24c8641b8f82a5d34ba4a09800726414ba629f826521a549c6a498f6903fe08040b38f6b01ea4ba44c49270aeaf06347ba57558f4a1e9c7be8f730622267aba9c70707ee14fc23251fd84c647f26c5c09303f9122e2458f5309224282245c48509163d7a571c8071b15287650e8ae32c7218543078af4a8d3) (ReplayFast.packedGroup 6 0x14c4ba68ddf0f52171cbca456b89061a9c2b58f810a665dc22b5c40500ce120c35380df0ab212fc3d697710ad614d42778f831d2e1aec9fc862b1eda0114b2593eb1e4e4c0ab25c0670bb6584c1a587d0a877037c2ac8f7b1fb214bc2b153f98f5a09ec033832101c644ac7888f7105ea0b5c5ec527d8aa6038c903c3132f3543a618f8fc781e25df247fc313240d15f606d817d00d90ade18482b683ff021c16b90e8807f07fc2028f7b07fa3ddc1fa857d1efa148c7ec852f1efa126c06f81951ed63dfc3538563123a23fc01f8f6d22223dcc3d68df28afb07fc0798fc683ff15440ca8f6b262a11e42e285dd1efe3d9c0ff8f6f0e2a3e0c438821d0afa3df210ec535043921c607182ff060a21c22bec06101c603cc88288772cc648ecb2a8f3d2ef10876101805b01be1a9c3d284a5289a15a20ffc21d03fe3df42a881951ed6038c2be82ff060621c6bcd8f728afb4c5437e855108f217142ee8f670406037ca92943b1ee221c47b4421d83fe3df429a932083ff154423c85dd264206547b58f67040615f2071c21d1efa07fc1088f6b0436085c10f8f6727f23e04bd48f7f0b92053c448894b2865037e06f80e32f5d12ce0ca8f6a85d31c0c7b7421dac963c240ca8f6b1efe0874448821b1ece0ba47bc84b12f4d0ba60ba82e8843b2434bd3964b1e1249f47b78483096212cc7bf8f791eee1c0c81285c70b9608747c057a7ac963c2405f807d003a006443b91051e7a3ddc06296c526fe30b424f8f7e843b08747b3564bac96036cbd357a3a38e01cab25d7a32c963dfa42ec3ad10b9592e10f8f81095601cc42f88870436085c7b38f690b924fe4b2553e586164f92bdac27505a55ece36b87550e354b5e16984ed072e4b5abd8c0e101ba5ebe7b581951e110ba60ff821b042e087c7b393f905d23e0293ed76324f95eb67b397ab832a3dacbd4c1751efd5e9e1088f6aaeaf5d5c8e857a5866e3dcabd1d7a11ed6083ca0a57a182fa3dfa95fc5cf08c549f60658271054547162e48f7e9d370d9c15148d380ce0344a0182ff06360c447b88f6f1ee6021c13291c50532037474d88bb11a623bc25492bf1efa1d0c93e8f7aaf070c2c2968790adfb18ac82b96fcaee73d9ca6ac5cb1efd530e1378f7104ce3db42e2802900420c247c1929522563e042e78f790e2a4fae2a98480a52b0c247c183011ee60dc4a61525fa4be1bf4b515281843605a292fc0a924be3dcc49d97831ed9497e1809102a23f447cbb28f70a23f0c041848f731f0603e42a4923aa2070c547b8494d8a9a3e02249c0f524bd109e2588fc72205065688f8f6f01de124c7c184271ee60654452808123a23db424180471e7a25347bf87a51f3212c47be4427832a109c7bc87a701de02049498483095e1ef67b68f3d1299124e7b780ef25023dcc2138f790f7a3dc40ca8081252612c47b682f51efa0b5c3d68bd8884f06547bf97731efa44147bb83f709261c0c18180ef23a24a4c0168f6d1e7a09842135281862603bcbbb833aa23f3dd418d8375252a447a3dec55301de01843de51c58e061c047bc92811f053d0e004800b29a9235e7c180cf018214d429f85410a763df47bc8f811ef611d423788d70dae415c33e858291af1a3c726450784065e321b8c7151ef2034c06180bf01820dc478480f301de5e6c7be8f6b1ee61eb418082d70652235c491974d1efd0dc6131827b0e2a3de437e80d3018600cc24b806f266a217c43088671ef622f41b888ad11aa3dcc18082d727d609fc194873f1e7a1eb41ff8f7d0a0e139a1b8c0f91efa0dc429885351ef21c547c1437181ea3dac07c8f7d01a602fc01986fd010e3d0c7bc83710b8a47141848f830e1a1c4cb6a8f672f0f173cbc0c8371f015b561bf81692a8b043c83b51c580b226ac4ab8f6704023da41bf93e29e8703d47b580f91efa00cc25497750dfa217c43491d3124647147b787151f061e947a18f7ea38b098c18382988e7b03c4784803301f23df406980bf017214bc29885330a6a3dec7bc8f811f0610142ee95d92d6e120c39e871506ce3dbc14b91c500dd530e0788f0901ea3dac07c8f7d0182530c7b796d52a8a0a92b6ac0f11e1203e47be80f51ed6530c7b780c12daa3de4bc082a4adab03d47b580f11e1205cc101808700b203e47be80d309223efc2e796d51f02217c4ab830926415e0606980f11e1203e47be80f51ed6530c7b7802902e6080c061847b0902120c2e285d51efe5b547c086a710be251433c55458a5e14c42998f7b1ef23e042ea96b6a987021c183979713554cce0b58173263b05847b3525786020b5c912925705694bce2e285cf2f014b761058209040a3d9c7b48f6b263a5e1c784522f92065d8c86a90b51ef21bf424b8462a3fb12ac06e885f123201cc0be8f6b249245e6299869f2ee13c463d6832101a61564241822101f622cc03b8f671eea0ddc788831502ce3da47b780850402017418190d321df17747c050d38a6648ba6d7c5351ef9189e6d78f6f06060ea4474821f0aa20c5c1ea8835105e20dcb6882751f060b4c3be913f0c4e2cd40e591b903d24c9487780fd1ece3dac34d86bb0b8a3dec7bf80890a7605d435a4daf875223a410f831704de538c872877d1b5e4ccc85a83d5264e44fc2618665166921c61d488e900ce087c2a8940301a60c5c4388f7301e250a47848f6d02e6))) (q (ReplayFast.packedGroup 6 0x7c07181531ede06b406880d304463e0c1918f7b09963de405d8f6b01ee124c7b984b304123e042ee84790906492a259c01f01c606b406880bb1ed649241118f8309263dcc3d4853501a6054c7b7810d1ed2021426794a081770c8c7bd82231f06054c05d857d0966134636b96ec817704347b48201099e0c8c7bd82231f06007c07181ad01a2034c0a98f6f00ba021405780fd004e009405d8879113625e4a9287931ee21cfc96b44cf84463e0c0a987011edd132e1118f83003e038c0d680d101a6054c7b7810d1ed202bc383853f09950c8e1118f83003e038c0d680d101a6054c7b7810d1ed202bc29d83231ef21c1c265c4cf1ed6080426544cf81a60654924976f24063c22191c2231f0614ec00f80e3035a034406981531ede01740868f690222043c0578027099e120423c86fd0fda120c3e886d72eaa4a7c3c8820112ee3dac45a849305320c8c7b944cf84463e0c29d801f01c606b406880d302a63dbc02e810d1ed2021408780af0b8a451c7c082090c323c4c05d44cba5d25ac2111c01f01c606b406880d302a63dbc02e810d1ed20214088810f015e03f40138025106620dc3e88f810412088c7bd85390c3202ec43d889b1292244c27a867b072e171426582d31ee2549437e87a289971cfc36b84d127d60fec7bc42238ea21c5a0d7c3771ee906b60a98f6f044606bc7b8810d1ed204440d68f790aa2152c2a98f810c763dec7c182090c321d0c2678c68835b1d4c7be81531ede088c0d78f7104ca14b402e810d1ed2021405780fd1dba3b7c3c68f830aaa153c7c08f7b04121864bb783fb0176241c43d90b1113647d448987050e1213d40d6965109a2132c1cc839b0b9a1d04922478d84ca14b40868f69015e00ec38388bb2a4a2434104878d1f020fec2a68f7a8ea7088c0d78f710a5a030c0a98f6f021a3da40578545258a151c7bc8f831f021c1c10495248447054c086811101be19cc7be85470a8618ec7b480df1efa150c7bd85471f0218642a28f830e3a3dbc06f8f7d0a8a3de43838c66835f14b40578223035e3dd2111c52d02a63dbc02e810d1ed2021405780bb10f2241c43d889b238247d448982231f061d4c2a585431ef23df4383975d0f1b14b4bb7845e8ea704347b48085015e14b40a98f6f00ba02ec44d887b1226088c7c1890723ea03f40128f7b099e0b4c1cb84f51f0215447bc870707f64ba422f44cf9ef63e0c2968085015e017443d8913120e218c8fa887912f21cfc93b84cf0c323e042a885471ef23df438383fb0f1a117c2ae84cc899f14b4013801909a2133c1fd83f909de3de47bb85510a8a11347c08f7d090612bc784894700e5088e29680fd004a154c2aa854f1ef23e047bd861909ea0fec111471789da139c32b86348cef1d4441887d08ce7007c07180d301be03442a48f7c8afb043c08685410a7e14ec7c08f791ef6451cb5b44b3821e0434013801f01c614b42a085350a7e139c7c08f7d1ef215b48a392b282a75dac0a942ff8e1e1c5c3e8422389a20e5c45b40b381663e0c29f86fd010a125c111884e82a7009415140af815e0bfc01282a32ec602ba05ac153226e5942059c70d2af102be05482ff01fa009c00c801f01c63dbc1858303060e3e0c7b98f7124863df405794052f363dac78480b3072e580c1d48f69016a3d6c7b688370f4600cc7c088330d4612cc08885a11ece13b40b98f7b244e562427a44b38dfa02e405487d126063de424893351b1a3dec2778e96816b3dbc1858f832f023dbc1838f7106163e0c3aa8f7b0e7e02cc1d48f69072e0c0c7b980e305fe02bcbcd8f09003e50147b592431efa02e405a80fd004e1a8c30c84f511322274431891312961344339800707f617147bc95d91efe120c2be40b39ede0c0c7b980e305fe02bcbcd8f09003e50147b580d124863df41838f7106163e0c05c80a9004e009416991630ea60cc41ea834f200220dcb7487951f0204449f58f672c463de2057cf6f06163e0c2a78f7b0aa63de41fd85551f02007c9218f7d060e3dc41818f73017202d405980af05fe03f4012879b059a0b4c173839707523db47b482610c3213d444c889d109a252c01986771e121a8c259524386163e0c071854924855ba641987530fa1443641c87c50eb13c4e4a4867a928f05ac02c85330cd2037c0718f7f282a05f48868f751ed63da41bb83e5240a02140b3802701fa17147e180c101ea0f547b983972866251c4a4889701765ba427a83051ee23dec7898f82a5f702d40d7c377035d19c678484a70d3e037c039853301be217c4348945124619c42b1510d82d64bea338c4ef0d76185c33849118a6a15647bd8fd928761d0c1fc891091871c041858299117623bcbc142b58fea0a7c38d42b18db61e1c014802501c60ad47b38169056211dc3f9846f2356443215ac53501be1b6c37e87870052016cbd382b51ede0c3c137871709f23dc404383090f4a21e44ab897912321e3439f87431ef6152ca0084e70b3213bcbb08564856b5e9c06f825f0042038c18582b5010e02247b88f7b061a09a42a58f6d2f36034478480f51ed60a640b991d310be489a15ac30b00b614d406f825f01c621e44618f7506220f8c1ea8397066a0b5415f82b51ee15e9e010820b04063e047b596638aa25012b25c5350a7e3df44cf8f78a7f312a40364ddf921a3ddc06f856b1ef2) (q (ReplayFast.packedGroup 6 0x14fc0a78f6f0e0e02cc7b38207010a02bc1b390af043b00fc7bc80b31ece03f400f80e301a6037c0688f7d0a8e150c7c0932d1ef5053e01280bb863601eebb182a280d300fc7bc80b31ece021410380fd015e53548ff403f807e3c2403d86fd01760d9c0598f67015e0a747b78f7500d2029c101820702923dac7b483e527c23dc4132829923a6217c10e4069853a3dbc013801f003202cc05d80af00f61bf4034803f1e1212cc1b380e31eea053c7b983e307aa580c4cf8f7d01be54947b893e11ed2045c042859d216248f413084831eda0ce423c414f81663d9c7ba803f1e1201a403d86fd015e03f401397b109ea154c19183e51ed605cc8df9135029e171423c848312ca48f2191c07b09ea1c2c3888553015e5ec403486fd007e3c24a928f71017612cc1b380270032007c01280e307aa4f84a918f6908f2021419144f5af6201a4a7c8f8289670c4418b8f731ee25ec4a92429d81760d9c01293fc807f00fc0598f67032a3dac101806900f6007c071846d096222cc7be80d101be0c7c188831b1f063dcca7c8f6e807f0a740598027003200fc03e80c308f244ec2ce85e680d302cc7b380691e125eac0348f090a5a01ec0598f67004e007c07184b301a2500c18f88d71f0643f46d744b3916603cc01f8f7d0a663e0214ec0b32f5901a6059941500d202ac10ec4b300e501a603497971ef90546299979480d3009c29680fd016e02cc7b3885f110e053c2e2847900d2038c7bf85c91f0205442bc97990d3606649d894df155617bc2fc8afc82a3217c8e9852d003e038c068815106363dba0a8c07b0dfa007c07191f128063dc203dc0b31ece03f4013807b090211ec2e2821d1efa12c4784941502a202dc055814f238e1c5a0a8c02700f611ec10e8f7d09623c242568f77006a02cca0a8483090217147b380fd02a23e04105814f226a21940384151843a3df400f979f004e01ec23d821d1efa12c478480b31ece007c07197b102a2080c7b59249044744ac2e6421d804e01ec23d80bb06ce02cc7b380af003e088c7c0821d1e12505414e80b70406081c7b58f69280a3dcc31384f51ee1130e01a80df1a8e15947bd84ef098513d67848f7f01be120c76e8edf00e61eb4433886911aa248c5b883290ad215943bb86a525050a76013807b090202cc10e8f09282a037c23d84830b8a3d9c07e97a3029d0876013807b09023dfc23d84830b8a02cc7b380af01fa065425797ab1ed63ddc10186a7043a053c7c1889124fa248c7b9856b2875088e06f8559004e01ec23d8483090216742e280b31ece016c05780fd0cd2082c29981511e120654bd58f6b1efe179c36291e3289a269c35087eb13ee1cac53e4151804e01ec23d8483090217140598f67015e03f40a8814f23c644d4000963682a302cca0a407b81760d9c0598f67015e03f40138019004a033c061852d0aa2152c2a2855305563e047bd8f7d1f063dbc105808901be3dd40a891e302d6088c23e807b1f863c240b98f6a84473d9c24197ab27ca3c220a8c0b31ece15448e28f80817702cc7b380af01fa02ec29685510a9615147c08f7b1efa082c04480df238a47fa05dc019044602ec7be81512abe3c220a8c29d1ee65ec4013822308f202cc7bf941502a244d443284ab00e50a7605d8f7d004e088c23d8479003e038c27a80f9133e23fc91f88d68177009c111847b0dfa11e40598f67015e037c3828f811efe1ce4784870902a250542538f73111e44d405d91c110ca3dbc036800505391ce60ca803f02ea3daa384c027044611e47bf80b302a244d4a0a84a710ca1ce2382c0df004e088c23d86fd08f216742e280b31ece02bc07e820b0a6647fc0428f431ed23dbc08982fe844702cc2418223226a21943848f090e0a3dbc05d8f73282a1ce6bd880728e2f12b4a0a91eb1eed02ee01280e309ea0c3c05d47058e123c24111913510ca223c8e08483015e15f43828f73015613d2384c2231122248c2418195096212bc7b58f7d1eee3dfc353943b1bbe3dcc27a927d2ef51c1624180af08b31164037457dac7e11660028296844702cc7b3802701c615f405b8203040e3dac7b481950226045478482231ede05442408459260649242e6c8d31f0505460598f6701fa1714a0a815088b313d47b980af004e120437e930305363e0c45d87a908b1088e18d82228afb02cc7b380fd029a5eaca0a8f0889eb0c440598f67015e03f400f80e301a2267cbcd80d301ea3df47848f6b02e6080c0a691df226a000443293f88447007c07180d101663d9c012820b0406081c7c08f6b1ed24cc408982ff054902eeb258f830e2a0a92059c0bb2f3a02ec05981ad86223dca059c0bb019e04440878027004a06b47b780b31ef20bfc240815f054d02ce0d68f6f2f62088c7848f75021a3da40878111015e00941bc80b3054d088e05d80c100325d5a0d6c1ad017602bc1118f810a821c04bd89525099f0c5c7b844cbaf621c1c4298f6d00ae115c7be44b389563dfa111d7b1015e009c00c8025044614d429f853b0afa3df47bc8f7b0dfa177495992b92f22120c7bb8f090f4e4ca43de886711aa259c194942b0e71088e0d682228647120c91e4223af6253e20d6c0bb019e03040868f69015e007c05380b7041208047c08f6b2256065418d8f831e123dbc0a98f79092e480a0a9c0e311a502ee0868f69004e) (ReplayFast.packedGroup 6 0x171494b82988ce7153c903462f9ed6038c10282011f023da42a686b70c5e1a6a313c1951ed61a9c7bf44858a62121494644cb832a3dac29885551f025dbc351977088b33de47b7830301be14b402b8f830a9e15547bd8f812ede5b7401d80e3040a082c7b58f67032a5e2c7849651121624348e0886900e611640b584ca83ff0c847c185551f02017c06f852d04ce09bc7b68f710602189c3d681fe8c4f173496e45d59ee61eb4bd885530a963e0c7bd82a504ce09bc7b688bf1ee11736105978c8ad701bc43489230ad21a7c7bf45658a4a15447b98565090217549a745659efe129c06f802907ea0ff42028f771ef614bca2b8e771ee23e0c3d4891a8a4b5d8c839451990be22f406094451eda034c0718375055642d412f92571ee113d601980d300dd133e18197b10076038c43188b500e615f40b5941509970d9c0b042e98da21be20d6d4311ed102ae2bf865d0b0502a606d8f6b2f1e5ec47b980df1efa038c0d6899f1ef2125c069806311fe3e0c37f925101b63dac249803b02c605842658d0b0fee178c86787cb0e322b92008d7b11ee6037c7be80e3035a267c7bc8f6729aa50547b397b11ee6037c7be80e3035a267c7bc84970156029c05482e91f0249440328f6f0e060044b19845e85d350547b397b11ee6037c7be80e3035a267c7bc84970156133c25992bf00ca0ba2267c4971212243489a88690a32000c03844cbaf623dcc06d97771ed506b6bd881ac8967038c06980df1efa5ec47b988ff1f06267c0688f790a860a741fd8f7a80f70c3c03d44ad8efa0bf214ec49727d108761029436816712b47bb80350906151403380e301a2267c2b680d31ee655bc037873f10be243cb0f40af81c6019c2a08f830a723dec05584ad1eee00d4241806f10ca22ac42f80b71efe57a42b68f6b2ade05f4350873f0eaa08c47b883d70a4901a641b8f811ed63c240b981471efe06643508aaa807f03e447f403b804e00fc7bc803b1ed2044c08a80690a5a14fc29e85371f063e047bd862f0cee13b2034c0691f060874bc04069843a3e04267829d099600ec7b4803f1ef202cc7b380af01fa006400f80e300d23dcc9318f7d09663dac1018fbf1e125e6c078854d23a23dec0b5808923c512ce26780690965053e1f38d9c80d300fc7bc814f1ede1c1c10e8f81099e0a7426580b31ece02bc00f806904063dac0ca932f1e125d6c7be44cf8996053c7b7803f1ef2133c18f8f830e0e0c4418b8f731ee2015c8f88f7d11762434a1f97531ef644047bb44cfaf3a00ec7b4821d1f0218bc7bd86170996053c7b7803f1ef21c1c9208743099d132e01f8f7901665dca14ec01f01c6034c06f80d10a8e3df210ec025053a3dbc18d8e9b043911969f0883f29a1087614e8f6f063602cc7b3820b007e3de42e7803b1ed2045408980af01fa00949548891121a08748ff8087011200347b88f7b08ca0ea437e94e305561d5c1c087d0843b009410e83398dfa0a9214ec4cb06723dcc01f8f79053a3e0c383831101663d9c10585cf015e03f410e8f4323fd132e2658f6b06723dcc01f8f79053a0c44334803b1ed202cc7b380af01fa0d9c7ba83e327c23dc4ac7808709ea036c7c68f0889eb082c2e78a3723c5132e19c8f7306220ce4259cf73204e3dd214ec3391ee602cc7b3820b007e3de42e7803b1ed202bc07e80e3062619cc14e91e323fe12cc0b583671ed60f9c07a83d50372094a14ec03b1ed2009c012808701123dc414e8f7a89670ce47b983130ce602cc7b3820b007e3de42e780af01fa478c0b996bf21d23c2222ec70700d10ce6bd880b31ece082c01f8f790b9e02bc15cc70300d10a762a7875505a607042764069a6825abc232403b80d200ec7c180b31ece021401f8f79015e007c07183130ce60a74068979b01ea03e47848f6b1efa05cc29892f52f010a7601d8f8301663d9c1038085007e3de402d80af0a5a153c2aa854910f63dec7c08f7d121a0a72034c03b1f0602cc7b38207010a00fc7bc805b015e3dccbd8833910f62434034854f0aaa15247bd8f811efa0a761fd85cf2ede1172034cf732f6202cc7b38207015e021402d833910f6252c43991f900d23dd41b3829d00763e0c41b8f8109663dc40a78f6f04ca00fc7bc80b31ece173c01d8f83040e02bc01380e3105a19ec33c86170c323dec27684e50e7e1d3415c839707aa0f947b588230d4614247be44b3807e3de40598f6700763e0c7b988371f02173cbd88207015e021402d833910f6252c013867b0c2e18647bd875509d90ce601d8f83007e3de4191c53d2f0101a67b9829d029e3dbc01f8f7901663d9c00f80e300d214b4298966b01a2492478489951ed501a67b997b100d10a76bce803b829e3dbc0598f67040e00fc7bc80af0e0e14fc259803f1ef2053c7b7870701663d9c07e801f01c60a7401d80d301be5ec40688f7d1ee6151c2a18f751f023dec1f1929d134900ee01f8f790a7e053c7b7870701663d9c103808500b602bc43c887b2382243419183391ee6132c01d8f0900260014232814b23690ce60598f67029e3dbc7ba803f1ef214fc10380af010a016c43d890d10f225e44398897053a1c1c07e802701c60f8c1ea83970f2606c439f86171f1a3c2419d953101863df427692371ef50c8e01f8f790a7e02cc7b38207015e02140a78f6f0e0e42ba14ec03f1ef2)))) (q (q (ReplayFast.packedGroup 6 0xfc7c1800d1e1200ec071923b0a5a06547bc88c5092e037c7be85430a8e447c7bd8f8107f60a744868869041224ec7b68033016201c4008816b02c108260068f090112125c2e6884f06fe004206fc00d1e12125c01d80df01623db449d82670fea4fd47bb8485006a24344349774832b14b4187803b01c6267c2a884731efa3e040ca802d22620a7c1584195801a3c2418780e3133e3df425487a501be15aa054c0a902eb14947b740bba3560a92058c00d1e12125c019852d0076038c99a806f1ef6217c2a689031f02118c95f978d25e502a601f8f8301c6011e023831101a1011e185800d1e12038c067852d008e017c7bc899f0aa2152c7be8f811ef61e9425488cf118608241328f691ee20ea4a1482611ed9017e24b8848808f0034784803b01c6004425980a9121605ac8e092c102c100fe0068f0901c600fc1898f7d01a2037c2a9854f1ef23dec91b890b23821e7c99a80331eda51547b791f11ee21e6ca1483a9074a3d6a006c2b70dfa003402383091ee5011e00680bb1f06018407183f7001a0adc37e80b11ef202ec7c1806101c614c42478457063a03442a784cb1ef624741fd8f32801b0adc05d8f8302ea3dbc389870d01e23dcc0798f7d01623de424785310dfa038c0068f670c4e5dc448e91f508c61714b6a400d82ea3dbc0788f7301e63df40588f79091e14c406982b70dfa017c0ca8f6b00c200ec10184272ee2247448c91f508be1214231800d07f63ddc4ab8f7b008e530c6bf442781763e0c0798f7d032a3dac351978082eb02c40ba8f78856f02c47bc82b71ede109c0bac0f101e63dcc7be862702e9109e0588f79056e3dbc38180bb1f0606547b5806101c6109c22b8f73007e0c4c3398f7d01a23dec298848f0aaa0fec7c0845f221e269a22bc0b101763e0c03080e308ae03442a484591ef9115e05d979c884f02c47bc82b71ede1c0c05d8f8300c2038c1848f730f5a0fde9398f7c861302c47bc80bb1f0606547b5806101c600fc189867306763df40688f7b07ae037c298848f0aaa0fec7c0845f040a1a8c48491f511562474118856302d6505c02391d0856f02ec7c181951ed60184071831d2d46515c73b94450a0e3dc400d8f6d056e03448e8807d0a9205ac2418f7d2efe0c243d697a4861306547b580bb1f0615247be85551f021a8c06f852d010e02c47bc805f0ad2434c48f830111563dcc11883d7297d0ade04380b11ef2017c06980f101e63dcc7be830105ae14c466040b181763e0c15b80b107ee3db41848f6f17a239da184c0bb1f0649f47b982b701e63df43d683f71eda06547b583091242235448e88b501620304bd8855301c60c0c130976d06560ca414b8f7107ae0b541b38f1122d20f5423f847b074a59ba1fbc0b101763e0c93e8f73056e03cc7be80c12f62154c0ca8f6b008a51147b7805d06060c2433d8f67040622cc9e1847f00fe3dec2e2816b0a5e5132184c0b101763e0c93e8f73056e03cc7be87ad2f62154c0ca8f6b061211ec9f584831166269c8778f6686130ff42028f771ef6126cb4d40b181763e0c93e8f730e2a3dbc15b80f31efa06547b5867b1ece3dfc35380b0856f02ec7c1855300c209c607192608177018401d80bb0dfa1c0437f8f6f1ef2515c7b882711efa037c29a87a506123db40228267288a00ac06083f507fa101415b8f771ef6120c48d430981761bfc7bc87011ede1bf418480c117a20a92184c0bb0dfa1bfc7bc82711efa1e9429a80df0e023dbca2b8f71061206547b580e3056e120c2578f771efe1a9c2b489111242152c46a923b2eda3dca15bc07d27ce5d2a138c0f3084d02ee05d82711efa44147bf82b707ee3e647b643f784e23df405d8f79056e3dbc22b8f731eea0c447e342b7896227dc05d8f790a7e09c47be91051eee12241fb845f121a03cc02f81951ed6515c7b883090ace141c43d97b11ee60c3ca2a82a5056e53cc19b4567a8ae3dc483990671ee60bd47b682d717a912c605d878700c200ec38e84b1008a099c01586d90e321fd48d844b18f0e02ec38e82711efa4414b2a9765056f09c47be91051e7a3db405d8f790a7e3ddc24483f708be24148fc80f301c63dc4bbc826324760c3c2a18f7b066e0b5415b42719efe09c44fb80bb1ef2123c3d280df0a7e017c0ca8f6b2e9a247449191f508be118c1fd85c50b8e172c7bd8f811ece18bc2a6887110f509c605d8f7900ae3dcc078848f0f4a037c29f8787032a3dac071871d24763dfcba6891d23ea117c23183fb0b8e25347bd40bb8176030c2a2854b1efa3dec1388f73096211b4888973d1eee148ca0b96551e7a126c6f744b1817615147be87a5032a3dac2a88f810d461b1476042718176152c7bd8089032a3dac2a88f81040a15147be86a30f4a037c29680c3060a320c4fc846d0ace5cf4a0b40bb89623dbc13880ba896312c47c08541032a3dac07197470d4a3dca258c871032a3dac07184b1016e08047b49755262512c635b8f732f6219ec7b394f90a6a3df47bf84b10e711ade07186a586225e6a33dc03b1eea06349024175860614c424787032ee224748fa88b5258502c605881951ed6080c181805d0f5a5ec403084a521a63e0439c88b302ea19de29a912b1f0505d6181805d14c102c60ca8f6b04060c0c02e97b1011202c40058f7b080a152c7bf84a502ea5dc448e944d116a) (q (ReplayFast.packedGroup 6 0x15c7b784cf123a004c8bc8f7c8027251401680071ef217747c08f7f1ee6015c7b78303001a3c242e2801101a6030402c80f71ed60814350821d1ef619e433a8541015e185c7c193c30f2a3932003cf7300ae3dbc181802d0b8a001c42f890323a64ba4381829900261182003c00d1e120044069803b01c6001c0b0816b24e201ca003c00d1e123dcc02b8f6f005a171400880d3017a00ec1b387f7000e3e042eb8f7f092a13d403780731eda00d40a9912f27ea3dda003c303001a3c24008853d00be08147b592492ede02a42be800725fa22ea02fc01101a60ae202bc03b01c6015cbb5816080af00b400880c102ba015c7bc85d90bc213e202bc02d02ba05ac00880d301820034784805710be489cbb44057805a05740b58f730b8a004406980c1001a3c2401d89031eea25ec5a5910901f659447b68f7b244e146437e8463204a14fc7bb8f832bda0dc43aa8f70805b00ec071816902c60044006802d24925e4a016c03b01c605a40b18011001a00b47b980f52f2500b600685590076038c0b1801106425e3c07d401180225ec402f8f79005a082402b8551016a3e0202bc05f1ef20034784820900ae3d9c01680e300ce088a02bc27101be3df4016805f1ef2019c00880571ede0c0c0068f090076038c0b4816306ce05ac13f885f23a646ec14b829b1ee2001437e96b7254203447bd8f77063201c47c1427f84e2037c7be805f1ef2003478480112f6207fc0398f7709060ff423c4271841200b402f8f7900ce003478480e304e23d9c111c20b04463e02138c0df1efa00b402f8f7900ae3dbc008800d1e1217747bf8f81094e1a7c267891d2ee1082606f8f7d005a017c7bc80670022015c7b78303001a3c24bd880e304e23dc41048f77006a127413f8874841309c47b8802d00be3de4033801100ae3dbc181800d1e125ec402c80e307fa0824483827f81123dec2a59402841309c47b8805f1ef2019c07194030412037c7be802d00be3de400880571ede5ec42a9854b1f063dec3d4808904fe11f437e94a084ff171400880571ede0c0cbd8800d1e120164016805f1ef2152c7bd808910f6252c06f8f7d0aa23e04a198f7e84e3037c7be802d00be3de400880571ede0c0c0068f092f6201640439525288e241c37e897910c607fc7bb83fd04124f0c5418f7b1f061d0c3d4878e84130034784801100ae3dbc24184ce83ff00d424e977481bf037c02f8f7900ce1514138419584063daa06fc0df1f05054e01d80e302d605841b98f7481bf017c7bc8545005a00340a98f08805b017c7bc80670022015c7b7800d1e125ec4071852d005a5054a018f7101be3df40ca81ff1f06441c7bb803500d6217c8e9870123e1037e06f8f8100be3de4033867683ff038c02f8f7900ce06547c1853b1ef64794296801100ae3dbcbd8800d1e1200b4a018f710dfa235c8f8912d23a6217c38b419581be3e0402f8f7900ce44aa06fc05f1ef2019c07185330a8214e47be8f831ef60c7c8f2402d80be3de4033800d1e12004402b8f6f0076038c06f816102c60d9c2ec85dd1efe3e0429985410a723df47c18f7b080a479425583191ee246ec8e9885f2c7e4ca40168f771d4656dc88340df80be3de401d80e3070605a42ee8f810a6615047be92c51f05017e01d80e300be02dc0ca80df0b8a058c1c1816882930d9c01d80e302d6052498e405f801a3c2400897b100ae3dbc181870300bd037e0ca806303fe14dc06f8f7a83ff004402b8f6f06065ec415c40df81be3df40068f0901c64794212801100ae3dbc181800d1e125ec49018f8306321c0c7b891f11176474c486885f08c2001cb1f41958022015c7b78303001a3c24bd881950dfa07fc7c1832300bd07fe0068f090022015c7b783032f62109490141959ece004402b8f6f0606003478497b100b206547c187070a7e11744fb90b1215e255c002814b2671065600880571ede0034784870313ee26b4bc040df88aa004402b8f6f0606003478497b101c65d6c22c84910a623e0c06f8f71063203440318f67032a26cc02c8957120e21d48a0885f116a0014039814b052d037e02b8f6f001a3c24008975b1f06115422c831f01be06549778f66832b082cbc040df80ae3dbc13280870a620034784849100220c0cbd880590076038c4ab89072282217c45a85c500e60a5c0b5814b02c63d9a02bc31b00ca038c02b8f7d23ca3dec0ca80df1ef1065602b8f7d00ca038c92a40df80ae3df403280e301be493c7c040df80ae3df4032853700225ec40068f0901c603442a48f830dfe0c144d780b581be3dd202bc06500220c840068f0901c612a406881950baa3de402b8f8303fe15542a782ab1f023dec1b385cd2f1a173c05a96510006243443480a8832b003478484a900221eb40ca8f7908da30ca0cac6fd0a5a003478484a900221eb4bd880e300ae3e0c2aa854f0f2e3e047bd9237121647d448688d5123a21a4bb889a700e61a747b5816b04b60f5c5b8832d1ee20b54311417586025db2008c0111ee5037e97d820b1ecd02ae2bf80ab0b061e0c9a440b1862a24ec17d40a989225dd2038c559093a3f646a383f92eea1e2442f88fb0999011e9998f6a807f0984019977504fe22bc433401180221bf40ba801101c61c043818f831ef20c4c56c40119eea0044063977c802300fc7c180e30022011c7b740118152) (ReplayFast.packedGroup 6 0x14a4019c0ed013d004e40487d70ff900463c18d42801f1dc43c486cd05bd003618f92e0801318647144007903e07f2002c30f12765a1c19940039c2250247098e1e8003003c1b380091ede001c7b380010022000c49d8f6d252a440a001c00f06ce00247b780071ece003478480051ed605cc00080b90022034c7b980fb060a0c040018f831ee23de485a925f0dfa1c4c7bd932323265d62007c0091ede001c7b3800d1e1200147b5817300020044069803b01c6003c7b9830100063dc47bc826f092e01cc005885f23aa3da2007c0091ede00040038f670022003c7b892951eda099c03d400f80123dbc0038f67001a3c240028f6b02e60044069803b01c609bc0058f6923d200cc7b691d905ce59c2005c3a928624f740e586591b1500267ba80071ece003478480051ed605cc00880d300123db49138861115a00041818f7307c60cd416a827c801300041818f7307c60c1c7b882e706690016000801101ea3dcc1808f71060a3e0c1818f6f0172001c7b3800d1e12000c7bc800510be5e1c9174005802203d47b980031ef200041818f6f2f0a19ba001c00106023dc41828f8306063dbcbb190d480030044000979900020034009801101f600247bd8f6b000a3de40038f6701823c240058f6f0006217c44391d3001e15e405980691f05003e89693c30b8a1bf4007899c801314ec29c979480073dac0058f6f000e3d9c0068f0902e6004c00880fb001200040028f7901a601ac01a871700063ddc8838f230dfa17148df91351339002e004801101825da40038f67001a3c240b980131ee6002400880d30182038c913885f117a015c0058f7080af219c46a885f121e004c7b98009000200147bc801101a642d486a86fd1f061e9c19482d50c461cfc3c540138002004406080e301f2592c0a88f7c801300041b397631ede02dc0038f670022034c0068f09282a22e2002c53f0a7a5e52000c0051ede001c7b380110182003478480e3000205cc7ba8f6b06ea47643584001800e3d9c0048195001202bc43388d510be240c0038f6704163e041038f69000a3dbc00080131ee60044924805706f60e0402f8f7900de3db40388f7104de0ea49ee84ad29c501c600880d32f1205d2037c0112492030405e803b04ce00b47bb83390909017e0089249000e3d9c1058f81040e3da40068f090aca4cc417f405780220024057885f117a001c7b382071ed200147b7800100263dcc06980c1001a3c2401d80e300ae3dc4005866e80af50c412293e08017098c92b4009800a3dbc00080071ece0044069800d1e1201648da80030066477c7b6836700ad00060038f670022034c060800d1e1200ec071808701120214056800100123dc47bd8f6900d609bc1d4943110be4f74a7181cb110e1df4314814d1b160fa495b4005800e3d9c00880d301820034784803b01c600147b6826100de217c43288bd23a622ac14b83671eea002c02f8f7324ae3dc403883d707ca3dac1018f851356073404281ac80e3003478480e3000a3db4130801101a60304037885f23a60a5c1b3800b117a017c7b992571ee20a640038f6700e24f84a7682071ed1002e0038f67000a3db4130806f10be474c14b8f750022034c0068f0900b205cc0a48f6b12ae0f94005406f800a3db40068f090066001c7b3801101a601ac03781731ed612a49244005800e003478494150009002e043808500163dc47b486b3052d00160038f670022034c0068f0900b23b7476f805f1ee602a41eb800510be219443380b5115623547b583270656080c7c282310ee2255c32583b7010a521a002c01101a60034784806b015e000400240b587ca3dd2054c05f1ee6001c7b38011001a3c2403880050416080c7c08f6b249202bc42f886923a6248c0548f792eb64c82054c011000e3d9c1018f6b2492082c7c082071ed2030c05e800d1e1200ec99880a9016a3ddcbc484c2816b014c1fe802b04be44bc14c85db0dfa4a82054c011000e3d9c1018f6b249200340548f08815f00440038f6704063dac92480d3001a3c2403980a9894e3dfa002c05f1ee6001c7b3801101a6030c0068f0900b2255c48391b51cbe217c45a80050b8a01cc14c848308b61bf423f8f7880e3001c7b3801101a600347848087010a02b47b88f690d6622e202fc0071ece0044069800d1e1203d47b5820311723dd41b383e30026021c042975e8027001c7b3801101ea3dac10180f91efa034c0068f0900b2255c42f801280af099c008804781820a8a01ac00d1e1200d400880d3001a3c2401d80e303fe01ac9248046805b099c9fa400780220034784800701ea3dacbd081af000e00b402b8f6f0a4a1fcc02f40578022001c07a8f6b005a01c47bc85dd01f23df47bf86a7001a3c242538fb100ae31c42378c2a80af004400380f51ed603e47be802d00e23de47bf86a70bba3ec47c080570b8a034c0068f0900b219c47bd821d052a2faa038c0571206004400380f91efa00b42e2800d1e121244298870308c5017e02b89030022001c07c8f7d005a1714060800d1e12149449d86fd1eda13e490885d904be3de439e940a80af217c008800701ea3dac07c8f7d01a6003478480139efe129c0be8072800f00b4008800d1e123dcc0038f790bba3dfc7c091fd1efe00347848057094e004c7be4057805a001c7bc85dd1f023dfc0068f091ee6))) (q (q (ReplayFast.packedGroup 6 0x22be108928e915b1f343e5815f022d22ae98a9506913b193c0d4858b22ea3eea243c31b090d226e3429290913316449e94897a9d6094c360485390a6522a44ac64b2b01224608b8c62911f56f45d7488d8c9219445d645059f9a25443eb84170ab6180c23186af03b2141243cc229291121d676486071cf921ce2cc868f20321fbc98c85e690e3376c3b38de290cf219c58c8767163d21a610b928e90cf1db43b28b1690c71abc8c7951690a7535c33e9566909f1f243e797b4873b3eec1ce8103111a47c2425c6972819043e087928090931f343e487cf04ea538cb6d871a86f71f343e4837b0e35210e3ca90568433086431c483b8226072209cc66b0abe054a095c12b027200aa2b4c6d70ad1177632a85dc8d6f4b9435b48318c824dea400c4d91e3d1ff632194808427084c976467f8ca619fa389c0250e251086371842084db1b8c1364619908a186212fc57904bd1f0e3c1917e8f7b0bac8cb47938cc22af2017c0d5005d1e3e0c296bc8f1b1fcca9a450b8a86142a3c5c1712cd9069632e81a4899b20f4266433383de0cca3aec77925b51d562c895988ea708548dc474d868a29723a0c5f512651cfe03096128e7b1f5ca9b47398fae1f0a394c34f213d1c5e3b988948e2b1f4c9ac4713803248d2123c24713111c4632689628be32bfcb0c45558cae4b42280c5550be1129e32e949a8467196411944998c9214021a6c34d2b95069642281a4891b0ff420385c0840f013c8cd4103840e040a245c65d0d8e207429044878f8e41320bec17d0916125424684871ea105f60be84a7094212647ab44a7a132129c7a7417d82fa426a384c13f025e318a383c65d0efe15cc382c4370a4114ce42185328d5304ec9cb461b8d52186c2ac84c12e9d1c0e114884a8e03198488c46ff8c925cca35bd0f103551ace0a590108d631fbcac885e3078a2afa353c8d11f7516162c287208d4b198cb7146a3863a442234fc4bf254212f2348c593230d19ee09c843d0b7d19e614f82788cef0cfc8be46758fae4de2339c8450cbe4f62338c6450352290230ec58b28fa187408c92688cdf1b3c9c9462f882229aa111c7d70445189e23787f30b22178a30cc65f2e2d17769e395ed26d9176e1db877110a11766327811b22ae5cc20bec17d2145175e2c995b525551756a75857f0d7917361c49697026e46322dcc4dd103e20743af875d0f9620ac319457d8afa208440f910c8afb18dc31993070f960efc1e593e10ec115ae348921285cb0edc046865121be0b922b4c795264e1d843be90e48acf1fc4a0c42d38dae1b6c16945658512290a2b1c4dd1e6e16840a280510092506a2aac5550bfa280a2aac5550c0218346fb455595ba17cc56f4541907628046fc8af50bfe3952045c08b1a1a3e1a29dc5e9020a33e2154c31b055102ee1c2831b017514e61d893788a670e3c1ae87c910010ba63bc87cf0b2a165c87a82e90b6e0d8a298c1a91f7514be020819683b7250447889a312a2076c355452d868a4f2a292c80b12e9146609981a08a0f1de417444ff90160cfc4c344f58d1e16649c544cf8b26137479b85c0899b1fb434484cb8f3e20e2261c4372dcd12ceba894bd02be5072258c49d16860eb45a0449d87660ebc5a94491876e0ec4651448980ce4572231c7d7277108660e181c9043218ca22ecf8b1ffd0b7622e84631879022e0458d0d1fd20b747f74485881211e223fc01b004a051223ec31b25a911ce060959688c7514422e84171859118609e812d18c5117670a945088b7202cb424459871a0d7222bc5a90249110e027804b03f5109e108825901820f5205ac2af01691096085955687f715142f543f98e8e239c1ce43f78de64b6c369956887070d14a908bce87034dcc14480ae86e70ec49c38f2e86e30a246f04367820e071219cc0492af50cce07480a180920282196c66b044e42ca195c40908f90ca614480e39042038c9dd8362864f16842cf90f486172b4caf28e368007000c7d6830b0e6a1cbc766430b9f5a0c2c76a43238ef653fa185c6e31f5a1ca2184c02905960b4418c8eae860f009400c828e85c7011403f42dfa6e61bda15cd5a124e90ade20684ea85670a349d542b18ece3eba130c13d04c10aae09e93aa853b3c9c1b1429ba8d61bda14cc44311810a5e3679664852b5accb41427f8f6a1ec4327937884fb0e249784271809e01140ce426f868a0e246a2426388de4cda130c2872755097e12686c48447193c111423181860f4c34283c3107a0acc3628d0f0cbe0574129422382364de210eccfd19d2157c66541e393a2078c30686131ca9082633590b283c727440f18e8c83ff15cc88d41e393a2181c72d41af9fee3f440b78f4a835b06b458a8afd0bde2c1a0bdcfd3035e3ef40bd8f20835f05dc0b88f16835b06b45318af4835b1814a5b419581960a920bec48b093a3d620bacee31dca078a0a9c6430ed2131c27f948082a30194016414d81f244520a4d4d91f11038e21984470b72378206fc34b025a4eb205cc3b70eee561a05bc3b70eee023432882e2816b1d94b1440b3886a5b5a057c7810df102b60dc83ab05d607d2054c5f30113162420e864d0b5501ee00c812d2c8901ce3be82c30ebd01c60a195b5275501be143814306c501a6b91864f0c9639b202fc0bd148e03dc9e2852680af54bcb168e6c8077207c40e80358a42) (ReplayFast.packedGroup 6 0x3d2c00a83f50056014c841821b02c205ac43f908e802b040404280151106047c0b5821b02c101667e88005005e526498c901f010a04048c6836506be00c483591fb1f52075449d905128524184132805d00b20d2c13587c90f9e018c0229111114a1cfc984816b07ea423ca598457210500f606b803c80b300dc1a5806305aa0a1c79383f5109a21bc047932b007b035481b926d1e9500c61af834b06ca09ac0029499231a00bc98c901f00c63f4410d816100b20a1c8d88f2720a20fd4018806d01ba03840438f4a806300bc7e88037006200f47d48f4b2106040cac2842900f901b602e82d502d60404042806d1f520bac830826503da00544308883236e047c7a580a7010f482481b406d820207549264059a31a0d7c1a58005043605840b587c90f9e0d947e8802f29324c6480f8101010e5b2c7d49061006e075406c82d9249900160178fd11fee00140368364800b0d947e88fa9006e01647fb80ff005e526400282d506be0d2cb39901f03aa02c483580d9012102c602c9499000a463417880b10241001602c949901b641ac07a8005024308441f3831107aa0d143f8838481b7526406d811384d2458a06dcfa91fa20164017949920c2036c0ea901f2ce6044c1af40db85b203647e880371fee03fc048c08f10de220408f816b252606ba043c02f0096040c04f40599fa23fdc81b802f29320d941af87cf0f9201647d4806d80da423a02cc20302da03fc77e8eff006e076406b811f114e22041eb886f1152023c0488121045e0b5424e8649024a43da017d499005e0d7c1a58171010e0164017819b24f1021e02c835f06961f243e7802f206e0d948c694990e7e08540d39279090605ac8d892cd2502086c06d905120d6171423383d500ba0c0c07090870bc60c5c18f83a720c2424c80f8087282614fc1008854842b12540fa4059805e40dc7e88f4b02f20d7c1a58365293205c406d805882e307d40fe865928e50166a4c918d06ca46c4828802f206e3f447a5817900620d7c1a581cd0096040c0b8906b236e21848e1811f01fe04047fb901f00c608543a993e3261a3c9cb3f929109b2108c051402f80b200ba211d18d23624144175906104ca0b540b8906b03ce40dc070882d11fa424a06dc17101b64a620b8c2ef02470c44b0d4103a932030405f80eb01d2463494d40a780c20464a4c804b039a073c4588f3f203e0bcc1af9697034e20ec214855480db03fc025817100da018445881a71e7e49e4140848309de5a5c1fa8429210600f483785a908462212036c14723f641ac08c8f4b033a03741af803102e203fc0a3804b0f9e1f24135834b024601b442f88611206470c83790830912421c2f485cb2ca227249e2908a80b352640308fd1039a46341b2835f24124a4c7fb816b01fe423c02c8fa911aa00dc16a811f10fa2204443886f0f16023c84880a701b23cc483585cb2cc6421a02cd293211e48247fb80ff00b605ac077887709060d2c135804500c2079c015901f07ea021402c82eb20c2115c84193c50912422c84385cb2ca244dc0814457810a00f4837887d108e46c4132905080b30184022802b07ea0a3c02094b32a7a0c2484182a720c200f4837905104ca4a8a017cf4b10ca3f44018835f06960d94135918d039a018c02c949327c6079c0b585c51f52423c091802f10be218448191c308ae420c9e280530912235c84548659fa23d2c0188365231a0734a4c8ff7035e03fc06d811f110621948d89051236e501c83540db86be0d2c8c68241046a05847fb836501b64a4c7a540db9fa203fc1b2918d039a00c408f888310ca0f9c83591b72362414202cc35f069646347e8805902d6036a02cd49900c63f4480f8101010a00c402c835f06960d9413581cd023e21f447080d301aa03747d4906b00960bbc00294290056414483083f528c523867e88031039a407c080811f110621941af836500da048c84744a1892e421a091c4a10246014c84148d7aca2421a46ac35f06960d948c6949911c223547e88fa9006e1f243e781cd01fe235c81b81fd02da035c1018659024a229c910906b07ae4732470cfa906be0d2c1b287c90f9e4634a4c8fd103ea49b47fb88d7839a4a4c0b58241024a0cd483548d59fee49b424ace170ea5049607f80d9006e047c440886f011e0b64b6590608247125425090870912420a06dc17901b501ae24182d51fa223547a5806b02d605e40d780db82c2083c81b406b85aa120c46a8f4b006201ac0928123039a03fc0808ff72632407a035c2d5090623547a580311102220c437886500d640dc06d8fa901aa023c0e681d52ce6407a06dc2d5090623547a582ef14e241aa035c88310ca0b5424188d51e9600c406d806a91ab069c03f82051f5205ac81b932b03b200dcb67886e91a71f441af810b27e9233e07c8582918717148a88e0f0bf62ba245fd151160e38143088e8c8a4f149c4ec852087bb0f74678876b1da522f63b7898a85830b0413c48bbadde1f2c9c9441b88361ce245cc2270c0e45ea350c18b04ad0dce2c581a91016004c9bc86a106e522de4708fba916b1f5444a488b886e1d7235ad19d1e5d19b63ca93268603591c4a78e0a840b03bc43b41dd867e4314a8794671322266c0b6820501fe53bc47188f9111642dc7dd83d91152021c18081cf03ba038435a866d045d22ce3f7868527ae)) (q (ReplayFast.packedGroup 6 0x266c1a391330756224c47c82ed02fe0f7c0a58a2c90bf1f7c8c08999112605fc0a58dc9144907be06280bd02d6217c12d41af818a02f40b5825b10be031405e816b04a6221c0f7811904b608844428e7f1006279c43281ae911b18343008a54835f1ffc50d8a19006246042c489911336249c47c97310b5e19342088a17035e27fc28e8a20910f018c030817a910b05ac06280bd00c601844418253028205ea441c06300c20522440c06300c2067a43fc14129465b9243ec25910ef04cc1fa486f82760fd2432c7f126d1218632d86bc90bf1a14a08485580ce019436b87952a8d213e2f994e8909b04ec9d8483b8b2610d446047ff8fba1f7c50d47a7875e0ec45a6452f8f9a1f243e7871f140e23121b7c13b071a0dbc1fac0610ffd0dbe09d93a923061f3c2df8053071a0d2c3e493b506de0fd40158433091d114e029930886331d643af83192da1106618b884e80d704ec1c6806b29a6114a035d1830f9e5a541c6918523061f249da8c0b071a461409d93a906de460c3e787c90696014c41d842b17f210641c6918502764ea41b7918d23061f3c3e4834b00a614bc41d879308560a242d287351af2156c2bd806a8a5f04ec9d4805308320e348c187c906961f3c1b787a7107604ec9d480530822460c3e493b50f9e0e348c2842b0f2610cc6bc852f193e35c46cd855b16be516430787d3011a3b9ca1e483b80561cfc3ffc06303391e9e09d93a906de014c91c452f82760e348c686632312591412081fd27c614ba20cc36f083204ec9d4838d230a460c3e7834b13e2014c01584331b220fd46b787c9276a1cd46ca4419871a46148c187cf13e21f249da8d9507ea35bc20c944f0e6a364220cc38d230a27c409d93a923061f3c1fa8d6f083211741a58821005648e4aca8d9088330a64146828700a6012c6bb8d91193a5b9420c8b5d011a3e921fac67b2d2e10ac1fa436f8692460a148c29106dd1e963bf84410cc240223c8c1152c891e2eaf595228e1b1b5413386f48c3f1e943d6907e8a731f3c1b1448f891e187c7a48c7c891f322c7a28c34830b07d40d581ca824b113c225877f2a11047eaa683d4808f0114133802d00fa011c17180c1288a047c3fa8061068a10242e6411f84ce0114016804700fa0304a2281250e1a061408f85390796123a29fc75d2e1514e6022802d04ce0f0c023448f808a01f403083450fea0e9c1718837017e4b643e890cb217a161c1c4882d0ffe5be467288d315c60184022807d068a078c17192d901e6444410281a704f6148ca6381190d8a388c33388230ec61e2c24787910f4e0a2429f87d31e8a36a46af853916c91e2e29186c51c462b8c13d878b051220ec59f83b5108f19d462a483b8a461f4c41d937916aa0eb41da8a0d16ad20ee6128f450e6a39c23c5c0091c462b8c090878b0fa60ed49bc883b184900260048ff490771f4c39b8cd51c4a39e46c182af016d1e2e258878b17022de43e993788f171e2c5cc8b8d15722eb23c8c6c50a46123c3d3879116ca2d9c5068b688f23148c6068791194e283465447a79ba237543358dcc8f231e4439b8db88f2302342ae8fb6891f123c8158d5f16ca06a46d5478b8e6e2cfa247d0a5091e42a20c2c02d008a01f409280c1288a1c341338047040a0b8c3fa80f300c20d141c481e30fa2448485e95f1147d04961338045005a011c03e80c1288a0b8c0308124823f01140168267008e0614171406d8c561534a10402d84ce4d3c036802d04ce0a843fa8045023e04a403b806107a6318c01580d108d24362036c045005a047c133812900c20a8c18e8c632c4200aa016c11f06b600b2004d07520e241f483c907b203a13c4004402d808a4744079802d00da12d222bc535060a1ea43c8411f84ce115c8338045023d172e7688eab1ce2435c7224555898e56b229fcb751b8e35a46dc8ddd1bca0ec438b449d8faa1f5c73944958cb6170a22ed0bd0b81115e8ec845683c75524ad341ad83c606b222bc267008a01841af834505460c7446284691e4d04ae09585be830b0614a6344238b1a36f21b9c3b106e50fd685e9694874f1f44135c5a104d50bc692d859b2a850b66121865f03ed09ae2cf802a84cb1814629422f88165482100c7cb112107fe7c5845d1f1e13f4806406dad7601148e880c1288a1fd413380610e1e11a4751806d06bd06be3c181fe805b06bcb5d8345005a47641af402dad7601148e880c1288a1fd493c88a500c200b408486cf24ba04c4932878305f20f2c16941af84ce06bc9a741ed97062e3c5c28b870e7907562f9860518b106be03084af2362049438687f504ce531c1ac838911a504963fa82670e321b642e6412199162f6c1928c20823f0a9406094c723a1040e2db91288203190c3668789191903fe41e95ef0d81038606684e481b71924adc40d98586451206bc5f3120103564468b8d0c9638f2058c54f2c5d029e0e080918b42045a047c2172621021e05f80cd0b0502164559124808f011c03e406d80c2010cb7d405d8ca219345bc40598b32179a01ed5830c9e19345c74037a7ee3a7a018c031006e2b2c2f98ac4806f17d43068d4080632b0c69686011a6900be2c985a10289005685587a720f500167e8802f2932001498c901f0202018c8c6836506be09ac1a5803120d647eca14893b1f524184828803703aa099402e803d00b2) (ReplayFast.packedGroup 6 0x27aa12ac61300c6018432395170d5e088479240c5910227f41ef89f10ab2031405e806700c601842e289bb0c2612ec0a4817b29b2104412a8119028227ac32388628b8b156443b886f182e27ac302806700c6018425d819d033e104408c822110d50f7e4fe8e7f0d3a21544dd860113f6019c03089bb219a264449384bb082217144eb83df13d610ec3ff45c593761714010806300c2215c1248619070e3f04792866913c6520c0a094af13d522163bf90da9103018403384bd1cfd21f6b1589ee90cb1dcc0ee4857908a47da42ac021071a0e42032c06506c51d1e0a093650f9e5b923a2c14126ca1f3c2de47058f0644fa30ec4350b01186e33585dd876219c22e4c3b11139171e3bf87048a6f196c93a43918042018c030824f033d0da61e1802084bb19a430e42538cce208a109c5f529d105de73485a282d719549d741539e163e740bb808a80cb1f3c2e04039814607d2010c03900ce018443287ed26be054c01084bd04ba2922010c15300ce018c03288650fda1c7ca8386c90f9621549af8a810e3a1e1c2e382130042186c0b5887d0072019c03090cd1322249c4b68731148a29fc1b484bb0e8a10d42ee8a4f098e29b2010c16b0072031405e8023002e008452489d314ce2a1c2e490cd0c023f9c4c8825b04a625b42b9922d0e8a29442638a728427171c0a9806700c6019443283910fda1c7ca8386c910aa4d7c540871d0f0e05ac01c8061042614dc5248a67150e12ec86686012bda2644809905b214a429c4b6814b2d8e1d1c8f991ba8a6f21943f6806700c6019438f950702a6186c0b5886507221fb49af806700ca1c7c0a985c704261564364885515021c743c3803900c2433430087311322265c7b1905b214a29fc4b688570e8a14dc3d7487d8e62273a2e4c22102d6279c4e9822b044a27c44ee883d27a9171e033806510ca20dc38e415380ce018c03288650fda1c7ca8387cb10aa4d7ca6f871d02d600e40308a4d13aa29a454484bb097a1044af681530b9220dca6f816b13aa031405e806300c2404c2e38f6304b6410a2e4d4df02d627544f380c5017a19a42e3963d13e1171ea6f806100ce00e452684bd02d603142b9883d1452196c7d98141112d054e2ac806700c617ec2fa89f114be15cc32d8a5310fa18cc53b8153098e171c2e4900490fb19a4340815314ed21961c889f48a6f14dc82743918722537c4fe43918e5627ea1b4c06700c212ec20884bd14b628a42b9860d02d6031405e806300c227c412d8f252a2d06be3b2898482d705ac1c481ae84bb1cc452241dd9012583a0d7c03913d205ac0ee836907220d6c4f5843b04ba06ba1c8c16b072227f442fc7ff13f50976af0849504b913ee033806129610da61b481dd035e27aa1b4c36902d6064406280bd04b213ec427c5391f650da61b484fb83ba27aa1b4d1870f9e4d920eec9e309f607741b4884f00ce018c09993ab06c61f3c3e4885f0be617a44f6485f8fbe460443286e310bd21964cd88f91322238c4f3952d13ca27cc4f087812afd217e0338065248e27cc39389f4909f0da40ee89fb13ce0c944f082890fff1cc44f946b9813a1e0c17e45cf8ed652aa0eec1dd09f6031c05e833b026605ac1c885a513ce019c03180610332088412189f1139a41d47fa85cf12b253d20eec36913c613ec0ee89ec8c371cc49af8a6483bb1f7c033806300c217ac0ee866900c601844f895bf0266542a27dc36913c6018c03089d70c9e13ec4f8861b0442066408c869d0be65184b98461b93c60da44eb84fb13e2186c2f9869d80ce018c0f789ec8c37279c1da950e89f7279c1da86052a250da61b489fc87eb17ccb4e83df8c9e213a1b4c39102d5077612191a0835f0184031813b033105ae73f806700c212ec401816b03ba275473f81af138e10ec109c9cf0e62274a105c3ad1f7507760ee80c5017a21f444041dd80c2018c0cf83f5027621940ee41af82d639fc40189e700ce018c03081af13aa082c1fa819f023204cc11089df076a193c109858b0b1229dc534867d0bd5084e1ed806700c223cc49383690b61082e40181af02d627540318061041604cc0ce420b900606bc0b589d504ba22020d7c16b137606bc4f885a510ca018403181dd033d07be34285ea83bb39fc06380c507aa44cc03380610046005c25e84bb0ae61ae43788450835f2194302869d13ce084c0d781dd04161ffc0f79181133623e41ef8133293228941d683da87bf05ac4f3806700ca018c030825d13b63f9481a902f1e5a0ed44da921a84171814323806700c617ac1fa86690232523a0eec1af0426181434e89e702d6031405e806700ca018c03089b104b626fc7f29035205e3cb43ef90c52b7e266c29e820b11f2397c1ef41af842618144f3816b044208a427d8881137226fc3ef90c51322249c30d8119293227041d681dd035d186e0b5951d2c56272a27dc06300c227244ed8133032d084e3028647018e031439085891322249c2d6811929320f520f7c7ff2b7d06be323915b230226444cc892711e22554b1589cb1012162c4369627082213ec3b1861b138905ae441816b1cfe200c05e806700c206bc0f78a692822084c25e41ef900622140d78a5f03de052c4328a2283df17d40318ff8835f031405e816b04a6221c0f2811904b6197c110888513ce06bc3ef81ef24ea22348c0885f1332)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x277e334969893bb198438249dbae1e034207fc0ff1071276632286511bd5275e3218b7693ab1fb44cf87d087c3192c11487d3076a1c54a3888f90f5a0f822eec58d0bb9274e4e986510c9637b24e9cb7d0c922dda2e0c5c100ca165c2ca89d1850e0a0401546978a5e0d7a27ec69701a113de81d95f9207d13c6808900309e2403a279c4f709fa13cc2788fa489fb420427e8fa689ef3ea484584f72105132e3f786970995031e06381fa939f5b149e0904493671e6c4d949cd9c122b843008dfe9397164c2ab49c9868e0f2c4da49c78faa3cd24e2c22b1d0619da1ecc99b11f226444718d6f1c1a36b41ec8d1a93831e5487349bf855e21724ddcec72509187630e8d5f0766326a4dcd4932d7126d60a09448935f05044d749b3934a08dc06880ed264926c610b961c935f1f3ca2449ad8cc6461c09a82430d8223a40fb49ab88fe0d8a4d4c1c506ce0c1c9d548e78cbe239a22ec4092045005e00b845c934f005ca8643a7802e0e9a135c01704d5080600b820081ff005c07f41e3802e078a095c01702550bc600b82f08f17005c3c54207802e081a174c01705d11c2600b87088b9b005c2e64673802e19ca1b8c01706e10ca600b832885bf005c16f429d802e0a72193c017064d0e0600b8380884b005c21249a5802e53824cfc01718c5267600b8c9088c3005c23044b3802e12ca071c01701c50e0e00b8382932f005c9fa4995802e4f12006c0170019262600b920a930f005c9b94985802e548a197c017065d25ee00b95d092f3005caef4977802e58124bac0172bd125b600b969692cf005caa84965802e34224b1c0171fbd256600b8d7e8e9b005c3a64957802e469a296c0170a590eee00b83ba92a3005c6d8494f802e3c9a4a6c0171c6915be00b856e9297005c6f04949802e3a8a4a3c017160115b600b856c928b005cae94933802e4dfa492c0171e51248e00b94b29243005ca12491f802e4cfa11bc017046d247600b933c9237005c9674919802e26a2489c01721e9244600b90f881a3005c068490f802e433a015c0170055243600b90bc9213005c8644907875207d2482c2290a39240e36e966e9203195c80c48ff87e24d6a47ed1db0d0a20f466985490ba91616335858491f71f742f9934c91df5cfc5b283b71949239e00b883d1421108688c92e50841238634096a9145618da182c6530609235e896872291ab55bc81148d3875e589a464c64f0c9a2dda462c1a32031230e327864716f923061928f0c917f0ddcabe48b1a60e18da1ecd0b707b20ab41908325296a32e233fc6530d020c142ea87c70cfd22ae32988aa8f6b51743da962691571fc418248a9802e1334ae848a7868a1212448c66b060122366b68d74910f1f7cb134883813a337c0fd84c11191220636b95aa89931decb8441db812a072c083957483af19ac0eb951d233224940e984c883af075c0ed964690fb49742b3487b83521a9a43bc783013a0bea1cec27b055e25f21b5c3ad067e1f7c1b590c50e7a0db4306839c87371b2c263858b083a190c2aa80890e7224ac1cd955c90df537c247486b804a2b5a42fd6f909a21aec2b447ff8f8e508403692e28dbf1aecb7b461d875e0eb465245c5814a51640258506814f0d4c0ac80a68afb0464a4c45358ca61fbc1824457802e09acb45802a87e3005c36f4305802e1a0407f87fa81cb171460687ff07e20d1c1e783cb0c3a1714407880d1022217c3fc857d10d61bf43ca86d72c6a1fec19187d1066a15ec2cc85932d8628fc38a8eed1df63c1c78288f900b6115c29a830501ca1ea41ed88ef1496080c43d486b802e15f442f87ff07e20d1c30e8c790da24164142828d074d15f642f87ff07e20f3c30e87c70f8a20a43f6944b106620d49c5857d18f21de4a7b93bc90c70934734485fa9be30d242ac7952c691ffe4038c308ff71a049f8469d84c20da230ec809185117161df83f08b4b230c45f44fb8f2a5342227c77b22fd0fc64058bf887d71a0441e86c087bf488c38a43918d1e179a1b4c01723ba4e2415f826a81931b5c3ca875b103a5342063d55303f9031640490ea80c710bc46f4061802e04f47da402381ea53ea010c10502c5007eaa28162802f008400b838f1006005e01189fd1376018408c801713e2184c1b489e321e626444cc89271126007c4f69483263e05fc4f582270282275a00fc01713e2008c4dd89fd06d2278c879899912aa1f7c30980610232007c06489ea803f27c4a088669028246a44eb40179cfe27f400b89eb09f6217a00bc021108a018408c8023137627f400f80170b4a051432f824900c60e1c4f187df0ff627bc34086c080c70084011801f00c2005c2d281450492220c4dd4061804626ec031806102f60e4401189fd1376031401083eb07be031c4f543df80c60184a4589ed0c023f02063c02313fa26ec062860d018d0e4601189fd137603144f88613018d03263fd887c818f0084031806102f60fac7e040bd8f72401a033c5890ce9008e4fe80c50042019c03180610046005c05e838d06de0e440cf89f1018e0324227952713d1031e010806700c212f425d8a290a260fc205ec021071a095406280c7017a0cda12ac2890f0252a2064c60f0c0a28f2062ce7f07be27c44fe8881004203141c3838d13c626ec87989911332249c4aa89f10ab2032405e806700c212ec20882550c3a) (q (ReplayFast.packedGroup 6 0x50463580b310ca310a2eec7f903ba0e2c2478731183e0f2462f8ab3219a2644493811d0bb202a459e8c430cbe15cc2ee8c09107a10822eec731219a264449385d9167a18043ec85dd18d51f661d6880b0c82540c43645dd907a13341e88681134915f692e837a87931fe40ee8731183e317c247838b0792314c32d857c87931cc496c8b3d07120d143fa864f0bba302489994990792046409b8129133e1f641508151005a243c25f47d98fea0e1469c814708aa402a2eec5890e624b6459e864f0be60ed440595a9188619742bec4cd07a2276a2a5c10703910e2e3fc838b0e49116eb5b84b887171fe424781dd0e6227f41c58c7518be2acc22d83c30fb1116e11383b5242a43321c5c9fd03ba1cc43e98c7518be0e2c6298389230a04ec60493b11016116c3358c6a88b702cc9d88c4318d61dcc2ee438b83ba152c3ec838b08b5152e2fc87dd03ba1cc42be829f07960e241a283b50fea07743988c090a96286c8c6801d0db24d3408c83a7113e5ce4635454b9812202c32587d30a9633b4a42457d876a17e43ee864b0fa61344a3c8c8688b717e43ee864b0e621f4c8c083f513221b94493845b263e15f460449fd83ba1cc459e8c5f078607743988c7525b22acc2fc8c1f219a08ac4cc8955276631ac4fe813f18a527f60ee873118ea2acc60f822b0bf243344cc8955276631ac4c889270c8e4c7c05486af29d204646218559082229e49c68c0917b2202c4fe47ab8f563a2c3008b128f57184c2fc8b048603093400641dd8ff21c943fc848f06020dfc0ee473b8d0a03fa1bfc46f0d0a54fc2f5837f1a7107763fc81dd0e490d363bb82e483bb0f0c0ee8e930f562c6439d8bb31bb60ed48668225242901c62c993b12a420d340388a23826200aa3d5c3c30ff2123c18083d1099a1cec0ee8bb31bb60ed43fa8e9313b60c1431e865b0cba3aac7388e4510121cf43bb8fed19de215442f41dd83ba31e2111c589044507761e187f50e760c040ee8b3718b6306455687dd076a0894300830518ca202432287aa83bb21bc18083d1099a1fd439d87d3166e316c60c83b50fba0c1463289db0cb619746268c3d0be61dbc9a681dc93b720f44f4890f13b5288630085f315ed1eae90d87ab2c4d281e0a3817e869f0d3cad2473b8ff21cec39240ff907a03fa09fc13f08564f1a39dc3010ff2123c26683d1046e20f432f88e70d821a2c487413f8b261cec1a6813f12a10c061808c6e94070d1409e846114020a7c69c49d18456191c30995bf2c4e19a467693a113a10c061808c7c93cb06ec04848c18cc61644b719397087a10ac097894912891cee2c9834d2dca10f421a842b0056262436b87128dff068c0de8a331d550c0618087f9091e31e437f83c318311bfe96c8aad0c261f4c11586ff18b611bcb7c8a1718f6201c39d83ad0796300a39dd191187a4b2462686470e7625c43d695d68dff4b64556822b0c260d1486689911332266c493895511f21bfc9d9851d187a31945e9809d228623049b28363189a0464323947a91830a1c14086ac86030f2c1804729a2fe3aaa356c26b070518ae2048d38860331bc1808c7d166e1f4c50b8c0310160ec41e188951831133e9d0899e86f71ca4a0c43018ff2123c1e18c6f06020dec26787f90fa60d142a589e51c8218ac3958d970ede37645d888c119d518ae3e98d992186376c5d98cef101608a43bb9228899f1ab4180437b8c7a2e2c325863f086a133c5d14301878631bc3f8830114061344b7c87950dae15a48729401019218ac1bd87d09407280c3fc872b1b2e37645d88eb919d6202c3b883e09407430c6ed8bb31ce23b3411486050fb64d9a2a5c4d12df21e5436b856921ca11a42a582ff2dfa03224f2c661259210d426789e50e5637645d88ea71d1e08a44f349e59766366474989e51d551ab61a2806f18f21344b7c829f121a0bfa180cc4d10ce1ab43be83008d5b1ab443383010ff20d1463c8b370cda1344b7c87952e1a08bc23782ff14363a1c12b8a0309ba30f2501c5a32252045452182eb03a1219eb90864f17510c065018a0718f22cdc50b8d99183e219c75e83011d55219e32b88011436219c2ec951b1d25286e1a294c70712286648c835c860308a430288b90352161458c8301182a3a4a50bc76518f5280e7f68a068d5b1f4c2778b8b14063fb45038e71172a2d646e08d811cca1cac2af8229101639bc8c886ad2ab63fac3348e572ca62bda503cc6f166e18145038d992186202c9ba81190236531c58c4a07940e28464038c7a940f0f8460c4a0389de0d1463c866d10be1344b7c822f053e0bfc2e685a106ea51a2500c4252b7527662cd899c93af041c0a24063921a018a461c8c314022de2464c9d913ae2dea02ec8c900ba37a247fc34704c24e440dc88fe9403230c3258df893ff197436349fd875e56ca4fdd3d10b32179475949f989c61d622f2d4930bd6179423a93c293ef20743ad4883908a5272339c2490ce618623ccc66511051e5e3cb879901a127d63cb8a750a964c9a46bc8d7264d27ce5fc8bc71852309c6188b2d18460cfc32289f1855e27ba13ac27505a105d6046817492df0abc4b749ef898e16340d495630c4127b6029890c93d726a48a649e98d165d024f3c5f90b0927960d48a328413131c10449e3829634824d7c141135e3eca3e0d1650f8245f24f0c1a91611) (ReplayFast.packedGroup 6 0x25041ef8221113e3f045538aab15f22baca4a8af2913f227c5624a03878608c40ea80712de60d149f6858715b2331c18583cb073e0c9c57194c10822280c4c887b694071f4c49389710b562a0a3dbc7d323021c843db8dcb1ac651bc655439f868a4fb4b7987f116d20f2c501430b80e25bcc56c8cc707860cd41a293ed0ff208c40ea87d3073e4e642bd8ab9064e1bc418583d107964d545ae8ad720ca417c834885109361eb470188fb18a52b6603896f30d9e08c40ea87f12a7a5c944a4862307960dd45ae906294eb29d43958ad896e32e1c58c4b018096013c0fe4a7d92ca07f2534cb870f692526367933707fa576a1cfcc1f0e6e3032118c07104620e7c397843b16022bfa1cfc5910d9e4baa118c07116ee2f3c1e18ae112920d141448a6726a614b45b8859d14fa057c534823106b62b7c522811703460f2c56b839f14ea1cac85c439f95c20f7c38a8a9f11d6279457196270f6e1f6c1cf8c0495af0ecc1d68bc294eb2de456b494996ee2f3c038905904620f0c13e8adf148a29d421f842d1292130c3b48ae107962f44375896317fb2a7c1ef83b5075a2ca25e8d0592de2078c97891bd17630dd413c4a7580e21bec40e84c30dee20845d887810daa1b4c82c876904621f4c1e18ae107962b8c13e829b00c212c4b1392290fb629d25e7cb770fe201c4367846f1b7e4cdc14f89230a5a59525bbc72f00e21fe43678dbf14ce2ae613e8ab88463476c1e983d1121e08c43d147698ed21cacb3d8c868ed32ddc76b87691c952ec65c88e972e350c2e2bd88091cba0c2c78249338efe24ca5d4c4412e492e8e34286c2972b201c6434b918d1e4c6a5c2c6d30b2a45625c1c12713c92df62af906896f7030c04f4b798eca1dc46794b778eca1dbc7244afbae2639ac3098afa96e31bb42964b698d9e595414b836323de0e9c8944aa990da2aa462b8c390c9a084a5b2c86d0b56193471b4b5d96ba1cdc5e38c31055e2fe25aed1ed17b12d6e6278b578e56314a5aacb530e56313c2f98c5c96a7314c2f98c5e92371b0448d86c696972d2c623860115492d2e2f9860d154d2d0e306861518492d06b038aa0963330dc3288b30962319345974a5d983a303c6088a5d18252c26083914c948b09943958a4518e109961328c74960710fc82c8923130e53cc13c81ab23792b865708c1e96034e7c0988a6695ff1bdc14d8a658da6299257acaaf0e562aca572c15f14cd2b863958c1a82af055c3794adf95ba1cac6388647189d2b7663a864718a52b6685d8bd895af3b5c3b58cf495a7030406785808e5f1cbc3fc8cce8e5f1cdc3978c828fb30ebc5e241d583aa1f62562c389069e244a016c02d0ded2afe48693ec957b13cc61147f58d9e1fd4b2a8447086657744904ab98d9e1fd437a96552d061dfc6928a42952b559439b8a899446314a543d44322ee1602541cbfb075e2f2a1b8c5dd06e12a0640389712b92579a53fc1192a2929f63688dbe8d3f030c34f4a799246261c379495b8c0a256a095c43b0255055e5348157130d29de2578047266d29d654a822504522c42539cc270bf230aa538cb2d045230aa536d58505f102de5e38b2d016e308a095d5950de61f2c36a812a94d31f345344a6b88824f24b774a698f8a297a533c9130da614b2499c6fb086224ca532c6d50bb9298e0ce82050335297e52f838494c31b4c0424a5f8e1a4d3a12cc0c3019a096252ec80715a9296e8b6810894ab28845818e5694a71934b134a51808e12ea527ccad075e3592526c0a501f5292e3099181133623e411583b507b529263b484c7035232ba522c605189d12c6258838b07620edc64c4a41805200741474a3daa3a23ec7404a378b2217b2519cf390a9a28aa516c2350cb206dca62456b8b3215aa515c5930caa28a610c81070c71289648687d09447191c3268c3a940f190c5c84a038db60a7c15a90e704f127f630985f9154d279e12281f693bf0dd41af49d1876a2d6a4e4c5930fa126f60d48c9293132ffc5fe89e7180124864868988918310f425f80430b85227e1c4889f272900b601684b8913f00b40cb48658326145a17fc4690b460bfa3eccc470bf2312a20fc41f09711c2618385a28dd30184ae046af803a24820b1c34506ee487c0b145dd8286288a1e4c6630f961c242de438b876a12c21bfc7cb0e1e17b213fc8210d8d0776236871c80e31fe439281dd00e21fe41bf848e83bb0f0c03887f703ba1cc43fc87d30716123c63a8c1f167a11bc1da822907922acc12b861304fe314c2c892c918863bcc2f1877313bd09fe3098229076a192c3e9811b26ee382c33485dd04fe1d9cb7c8c868bbb046ca8f918118d626642cc8893140e17b21e4c0710ff2123c23787f702ba5554a8388370e310e2e3fc807103ba1cc43e9848f18ea307c23788c118a64b64559822b07161ec4b7c8c870ece0f241d683cb18110f2632392288717077439887f900e2123c96c8ab304560d14323860508de46044c8899912ba255435785592df2280c4de8c8706c6201c3b386cb04f627443748ffd07661044621938d17b104fe403962680e31fe439283c303ba1cc462f87f9091e0e2c08e8c1f07922acc30085dd18a6196c09f8c090fb22cf403883b518d62024322935d2c4d1f663988ab3027e30243fc89c8827f43344cd88f913261f4c1d6813f167a08941ed413f827e))) (q (ReplayFast.packedGroup 6 0x1dfc8a98a77824a007420083fd0a5e2512534c73715ba27c40d585650e6e280c304801f17b22fcc60487df075e26fa4f8c5650e6e29344f84a5f8b3a244a526c64f0c8e1edc4428bac93e3159439b8a0313e128f6b2a835d06ca0144244852e94071d8c85c950893e31cdc4f889f5967a0edc5ec49f18c121cdc00f8bf30fbe26fe5ca9626911b1fe468b8dfb1a6e32dc0d58325137e22321ecc1ab1a3637b41ec90c493b706ac7628dd51a96339c1ef8d929313202c4038da0824b0494afe804d2ae916ae2d587b4834b1a140d2897a913f227c70d876b197923a600f8be0914f28e478c9574913f1d943b88cba8feb03943da47b78c9e19345c645ab8f7216aa3c6c3b7076a2f12375c33f13e11ba65e38bf9075e27ca2ead1b10f1916861d883af164915963fc848e89ef201c9f944f1875a0ecc64f43df855e0a4a1c5c3b72d410c2e4cf871a856f4ea422c8137046109d65a18aa0846314bc038c475129d007e038801f046210ec3f8824d068a0a14146890d0fa21b4c2ee85be849b10ec57f42318462007c038872f068a0a141468abe846301c400f82310fea1cba0b1c6810ff6194c13593450c6503ee767804103f901e69e09476805f10c4b92401f8fe201c41a2802f107a03ec397801f0da241643ae87d105120a14146843704d60f2c3ff91632579007e13a80fb07862b84038802f0e5e058c03c8231169609348c0899b11f20a241e58ad714ea0a34142883d07a60d143f888210efe1bb43e8801f074e0f449a7838515c60f6c487835b2c4e08845b886c311d2591213ac0fb07862b84038802f0e5e058c03c828904620f2c56b8b4b14ea09340ab8ae32c4e18f493a424d84621f743ed8c5c82af194c93a4079850a0d143f8838900f21bc4377899720ee297a03cc389051a0a141a287f102ae208437680ff0b9a46343e88689080e276c25a84bb00f2121a0b1c0fb0e5e0f0c3f880710ff209f426183cb02c61e04a7996f10aca1f2c369806107a25ed4050c2fb05ee03ac050416381f601c439784c30ed208c413e83cb16960f0c570802f068a1fc43fc87d315ae058c208843f115609d457187d10dd6258c5b88851132629a43908c4682c703ec038872f09861da4118827d07962d2c01783d30fa61bdc14d87cb0da61b5408c8061279e5aa45718b7110a2589c49487dd0fb628f462340fb805e08c43f88071099a03ec3bc866d2df21e543ae912d0ff610dc51340fb879601c4118802f0ff2058c15b83d307a2243c3f896f3099a03441e18335051a54f4126830b0de229dc663834527da0c9c3e98ae324ea18f432f80a5096203ec110838b2452182a185c0710d9e1fc401783d304620f443fc8163056e243c1a293ed064e1bcc410830b0e360e7e41b80fe871712c41ef84b115c61f4c42889930f6d0c2e3678345005a0dd423493b6849b4b6403b824d14990ade038802f04621fc426688a71f2e0adc3bf8821107a20dc2ea42b7868a4fb48f0939882c70e7c55c402f868a1fc403881630e5e00bc36890590eba1f441448285085a10dc19383cb03e7458c0b6d641257a1e6c272402f82c62b7c1e18ae10e5e08c40ea83450fe201c43e9802f05120a141468a7502da0e9c0f983cb15c62b5c428881b140623e447d934d07b62a9c3ed822b1d1107ce038802f0fe20d1411881630e5e05b43e88587051a0a141d3828914ea2b7c1e18ae103aa4b64a6383cb071604645718675188e07cc625416d851a1b4c37686ef02ae4a2c8e880f301865cb20abc38902ad00be0b18adf07862b8439787f9046207541a287f100e209f42618769079600bc13a87d102da1b4c36a856500c22a7c1ef83ad131109d63e586f7085a040c521416d805e08c40b1807104fa0f2c57187d315be1cbc26187690ff20f0c5708ad710a2264c0ea83450fe21f4413a86d30daa0adc0b686eb14864a2c030804323a203cc0778a9f2c4e1c8427b87db1c5900be118816300e209f41e5872f09861da456f83c315c21fe40ea83450fe200bc3e8830b0da61b542b2806117f900be13e834507861f2c2d092f10dee10fc521802f06ea2c0a185c0710fe20d143e886d50da6058c39784c30ed208c43fc827d07862b841688ad702da208437596ad14864a2c030810723ce070a0b6c3c3066a08c4038816304fa1cbc2618adf03aa1f4c37d8411087e258ca2c8a9f04ae3e747798851179624a4a748bcc82c70d1411887f100e24fb40b187790cda5be482c875d13ea08bc8968327086e13920b1c071068a4fb41188ad902c62a547118327073d058e03896f315b2331c1a293ed0b0e0f0c11881d50fe21f4c185839f064e0f4c1e58ae3113e1bc43748ad710a2280c33a88fb0232531c1ef8163154e08845798fc1045605b472690fb09e238aa501c7d310a2264c87b8721179657d472c46e980e208c4185839f113e1bc441083cb07a60d149f68327051a0a14b798ad9198e161c1e181d50fe21f4c5018aeb15e611a448981150dd12bce528933695d708c4038834527da5bcc36781d507861fc405290cb1656095c0e88ac582120512501cae3050a5bcc96c85cd298e12c4234811911da3e5c33a896b0f0e32a46de8db31ac254a46e1489f80e20d149f6823106160e7c19383cb15c60a3414296f315b2331c2c381d50fe21f4ca608a79082210b453b81030222280c56b89a328ba) (q (ReplayFast.packedGroup 6 0x2e406a806b00ba21bc24c836f05261f7c05c889f01ca589c20a88451b0e0efc33f89f289332f1c1db8b2c882b007c3fc886f0d9e1694172c59122b2111c1189736852701ac47441e1811a0edc072855f093250f426084c7082234640b585930caa18e408c81a303c109d651593b0825f309c3008aa081ab2cb43288c2280d701acb7982e480d701ac39b873500ba09d406a85fd025d035613a80d500d61cdc02e801f05ca0a4c05c8bf3198e272c7ed8c4317b2307ca078c6a87470e8c5c6864317490e8e32886451c6d0a4e02e873701aa0b9405c8cc7003e2fcc5ca8c4317b22cf460f865127e509d606a806b0e6e017400f87f9052617f413a89af2312317a149c0d5052504be63e812f18bd0a466218bd9287a2cf2097c6cf0fe616443aa889908661e2a06ac3bf01aa01ac422801f0e6e047402e865b04ea09244d684150d9e04bc0a08bf317b22d746048ab318be54040fb833f075e052c0d183a30fda2394aed88dd052104be12488450cb6522c3aa8853147204bc4e7427581aa0174035865b0e6e007c17286cf17e6321c6218b5d181227d459e833f0ca21fb42668d8718be27bc63588e1011e272206ac7370e6a017463e80b98d9e2ea2035c2e52de60b9402e86cf17521cdc3e9806b093e17f430a84a50c1e3a2c5898ce71d8a38f48c480b880d701ac172805d0d9e2ea46638737003e09d467389db1baa352c76280d509ed09d603582e500ba1b3c5d48737003e12840d580d5198e09d43d8880723022eec6f18e4f133208a44aa8e2e84eb260c3e9827485271cdc00f8bf316ba307c1498c0884eb25c44c890c5192a34446948b510452411a035c2e500ba1b3c5d487370fa609d40d5806b093e12943078ce71d8a38f405cc0b9175901ae13a81ab072e0b9402e86cf17521cdc3e9806b172a31d45a08c4317b227d459e8227208d09d639b8275094218543078b1289431cdc4c482e500ba1b3c5d48cc7003e2fcc63a8c4317b2302432483df875e221a1ecc43306921772172c7370e6a31f2155d3ab226604ec1ca41bfa0ba12847a54155837e055213ac36f00b902e6403943c80bb1594b79805c816f21b4635405d80ba309402e873718a501762b286cf0b5602dc02e82ab04f602e432f8275181a227c072801f11122f1c5f08c230c9a4fca05ccc0d003e06ac5ae80b9111a550205cc1ab0c3a227c07287d305ca55944b8881b2c4e264446687df017225f464742e58356187444f80e509de5c941ec84110c8e1ed2155c05d0b5602dc44f8565003e5954a84841110421dfc17282ab07be09d62f9827487bf18743fa864d1b4e32d46f88d1507be35aa155c34705560e2e3f692f885cb227c07281ab2aca1874304888d0f6901762d580b7113e03943e988ef00ba09ec606838b18662f1c59683250c9e0b9439e8c230cba09d21c5c0e5003e1f4c4618971132202e46158b2d0c0a0f8205ccd1f2a82431202ec0b70b5623bc44f80e50aca5954a8488210efe017405c873d04eb309c092c7f30e7502e63e988ef0ff203944b888f308221ed469b9541196e29c428e40b78b56007c05c80b7024a0e2c32f82490ce60e341ad82e304ea2a840fb94931f810e2e5f087df18622f1c0d58c2b17f2181432383af2e39049605b80b90b56159400f96552a1210443bf8ea1071604941fe8673071a2f8461182750a5e1f7c326918106c629fc4c8438b913e007c0d595650af60b441c5838d184630ac5ae827516f90e2e0728d3d06ca58e408c84630b6624b44cc838b075e4314647438b9ade33fc8798acc816f16ac44f80e50aca007c3e9838b0baa09ec142828d178e2cb42ed8885016e308c5ae82e5068e4524a4c8321020e220c0a245db8b5602e42b285d5165a193c3e980e5178e176c4c9801f17c20a34142889f07161b3c615860521e62a844b6802f184602942bd808d0abe3eda2eac01f0b56227c1c58a3d0ac90e2e072838d178e2f845968aa10fbe0e2a000c11b000102e600f85ab1a3e159405c82850fbe32f444f86cf0baa26fc4f8860d0ce60e3457349f1937e211465e8e1b113e03948c08991124e23c44f88df30c9a589c1d78d73068e45240de81a321ae381a4f8c77f2e4a45fc208886d1c0d26fe65e889f01ca550470681ab0c8e234c6b945d5803e347c14682850fbe03945bf8a4d076e5a8439e8ae71c060e342ea896c817316ac2b295090efe37cc326965522a6104465e889f003e02e45bf8a770c1332f444f80e52a8206ac3da83af1ae502e63268e1b01ca1f4c1db80b90f6a130426385f32a82381c9878e028b57159400f87370c12280c4df85ab050a307c5ca8bd917e6321c1ef93f31812193c320834722922cf40de8c6a8b5727c44df85650e6e280c304801f2caa5424208877f1d4216aa534d473036e1a0494745ab8b562a5432686411c9e33246948db71c6e0f7c5348d7a952b2a543da8859275604642d9811d26f92a567ed898914d306f41a391488b57260c3db87b50f6216aa4f8c9bf0aca1cdc5018609003e307c5ca8add17b24fcc5f9485990b20eb41d98ca090b332c41d78d668b57460442c85aa937f27c430487370aca29a44228a95050a2f645538c09075e26fc3268641188631ac55cc77f22fd2a9e643834724ce452462181a3037a105cb218c6a937f007c39b856517e61f7c5018609137d2a5600f96552a12) (ReplayFast.packedGroup 6 0x46c862951f1322249c2d685b30f72589c3b18fed0dca1ca239ec73d023a2cf4629878f0c1a2aca3c7c64f190e201cb138abf18f91cf600f87f915f6095c1ca8c75183e2cf4114903883df017400f87d3056e07bcb79953d198e056c37e878f14e6176c52e873d1e6a2f2a39ec7d30e7a3cd45e6478f803e017415b81ef0dfa5bcca9e811d14e21edc66387ae8dfb1fccb2e8263063a0a8c38688210e7507be00f805d056e056c0f7873114e6313459b8a171832193c39e829198b61bf45e988f505211bf63e98f3483df007c02e82b702b607bc311cb3d0c9e314a0adc38d049e220c1888623033e0dac0ad890f2cad188e1c68883062201d4563835f08b204a4023899f2c2e01dc2348919066d0dae0cf89cb250107be15b805d14e227cc37e801f0fa6307c31188651036214442d88eb132607bc148878f18a60dac604478f88de233453588528523007c02e846f0a5e228c1ae835f00ea0a043c782f083df01742378a7111ea0a440c681ee852301743e984bd097615642b98411052123d600f805d08de14bc4518075031a064c178828106c5228e02e846f13a612f2432c46f0a5e1fcc3b18fed19da15ccb2b886524b61e3c0c6835e8c47047431187af96a6589a311c76323c23fb215bc05d003e1f4c2ea8a192de654f4663829711462b1c47a87f308de597413187870c460c741518025050a0adcb2a8411124a0d741b185870232064c0c396570bd6156495d83ab114221444b8892912fe16c43d795f5179523d600f805d14320a5c56386cf11ea0e341af845902520a14489846912122b363f687d0920b1f4c42889930e42589c3ef8be691eb017450c81d5114654f4b798cc70baa1f4c56688f510a2201c6398b3b183a24145eb4acd803e264c561c721218a2f9a451c05d143254f4b798297198e175400f87d315861fcc237965d04c608c4311831d0546009414282b72caa1044492836306ba161c2cc8119030e3f6c2f5881b10a24aec4518929075616c46c18e6b17323714b9c8e60852f0a3414b4ac3803e1f74863805d143254f4b7985d5198e589c561880717752b0e0728c869433175400f899b0e6231bc63d8c4d17da181450c499b8baa27cc3ef8c87100e0994b138c8728fe27cc3ef85d500ba007c3b18ced157e313475e899b0c0a43143f9846f1332219429789552a96496c334915b1c1615644389657071a1e3c1af499b93e62afc75e8c4d19da017400f90c71d2643144c8899b124e23e498f8119158621c41c693a906be0a1c563c52f08d2253a561d18b1d792afe3b38c86954f151c2a494d0952b1a141f286c495032cf43958b38891710d405991ad097e12d4726818f091529fe5358ea894ef39342904a739012201c5358c6894e329ac7ed4a6d8f421c6a06bc0d71cb218345824a6b8fda0c12436c86d0c0a184c5614a4f900e019a503c68f2d264f424f5c77f14d526fe5c389bf0ca2191471045d580ba2e2450389eb2a7a1cc42ea4a4d8ae2274c4ed4727803e353c3938d54940f27ac3958a070c8e193c5d54a079cce192c5cb49bf901e20645c38a0703d91ede3db89be947b093c0d04a198fbe5c72501cb370ca230f24fac765188127ce00f8bf293e315c42bc897a8bf3316c2fc8c6e93df31d42fc8c5e93571cc4ba28c4c823f151c2a4811e8637196c6c387ed01fe1a2c48787a1063626ac38e87cb2d924f4a4f5c9eb1732192c73549eb8c8e193c5d649dba6c2476a4e9c57908de1a148ed92c50bd51f763ee87df1a7d273e23794f30d9e55c413149cb834204140cf49bf9c4a19445cc49ad850225424d5c71d0e365b2466c4983a26653749d5496f8fb62fba48bc699251123be25e84bf08d21142474c39504a923961438137275523761a38a192931219629787cb12121c7c140831506c60d7443282fa919b056c10f85ea91871b34a1c48a19016201c60344f189e2293a44fc56b0d1e4a3a446c2690c1d13be3ed84ee90db2b1c3068d3090cf0e544ab4127824e483425f84b5031a27947264853a2660d1c4f547f5811e085c9e7835e8f6b198c8c4878a8f6310f4215894e8f171fcc23785910a764e5a3aac7551a4e193469847558c92191c69147378ad6166457895ce8e6b009c2cd8cf88dd31f3c586467b86ba0d9409e894e8c7301844a7835e8c3b087c10d85ea8acb11bc2cc852f2ada159492d40db81b630ec3258b2e8c2b0d741af83072401183e1a489aa8c13598448442398472067a2fec46d0d35176e58c864f1621098e3f982628bab5c844338e648b571644237867b24b614bc2b2c1591339017602e872e89ef0cfc4b744ef8fba1f7c69d42e597aa30fc6408bef18361ddc27b4001811a0002149c78726e107863ef813e81cb1f4c8c08a811321035653682f68173191cb13405d80ba5bcc437406b88f2033c151405d80ba21bc20a805d10de035432d80b90d9e1fb441e867f01fe1a2c035834701ca1f441b385b7229a5952035c0d5107a01ac02e886f1b0e02e433f86e911d1039632d8fb32a020a4c9d540d581aa01ac477805d003e21bc05c889f01ca1f4c4e989a31142245c0f087df05ca589a250c28512190b96172806b14e50b9600f886f0d9e0b9402e4499888e10cc01541e193a634746478d1f169e34540f08d1a81ab035402e886f082b198c0a095010e8a16f4149c5971225035602e806b10de)))) (q (q (ReplayFast.packedGroup 6 0x20849cd44c3817201743958147017a320440387df098517563ef86130986589c21d864b09422a020a3c765190254f44fa41358fda29b205ec14700ba02f4092c43b2a0a4f4c57f813101cb165448940bd81721cac02e801f017a197c0928243026607dc0d182931902201c0728134854753cc06f892307010a4e32f8243026607dc99282a32a7a1bf4b7980a327c65a3209ac7df16b64314b1389910c82238c6338fbb294e3012092c0bd0cbe02e4395805d003e1fe40938125100e2284640834702ed049e02e81811695049605e80b900ba007c3fc88870baa1cac5ad864d111230fa05ec0b90e56017405e81ef150232045ad88071f9a264486280e5824e2d5205ec05d01ca1f7c05e87b9100e2ac459d8c51023618349c740bd80ba03943ef80bd110d03962ed953d1502193c5ad40bd81721cac02e801f169607845408b5b2d422aba05cc9f30526039409280bd00ba1fe463a8725190e201c05c8763102a3fb46768abf1aa602747388265218a4dbc2c4858b18be546c75540b998ea1f7c05c8135231202cc62f955b188502e663a82650172314a2e9c133071a59e412093a90a5e2b1c23780450096562a149c0e50fbe049405e805d003e1fe40a38123082a174ca9e829715122b1c1498343218e098c351965c8ba70494643880709872b7c5229626824704cc1c6967904824ea412a834906960a3453c881d10420fcc09181fc81cb1f7c09280bd00ba1f4c07284c3133604ec42680b31fb60e8c7f689711322007c8c085ab13dd130e63c80e5824a02f407282b70fa6051c64388071502049463a864b12e226443ef8a452301062612184c2824b049405e81890276522a0c4c0bd0312090c09284c38cbe4f5a0c4c12500ba02f40f7812793b629342358d0f097a062434286c4824b017405e801f0ff2049c09285d30266090c32f932503ee4f8cb4681990e4a01d45638343098657846a99187121a0a04a2944c38ba6017405e8243024e317c62984c3107a129a2e9c0bd024e01743fc872503de04ec426865b01663ecc2c387c70ba603fe33480fe8ba7310c64387d321da31aa092c36f0249049e00f811d00ba02f40a385d30266090c32f841503ee4c9415193e32c02049ca9e96f30145049e05e805d18be2d6c643880715aa310c2b984372e4a1c1c3e68127130d174e05e87d3028e03940f78b5515022d6c64391810c9e201c90741258ff20e3433981ef0e4902f602e801f017a0494311867d0e4e1ed43ee85d28cfb1f7c2e9c623017a0494331805d0282174c7f68ced086a17022e9c05d017a04942e9866302824e5c3d58c5f190e31d440396272ab618fc621843502d631aa311c0bd024a017421d84a182821d1cb72828d0941174e09280bd003e1fe428fc663028226bc3a28495108a0924aba88a71046362c28f45af8cfa1cda19ec681099a20f4aa787a1134906065268cd2824b02f402e801f0ff20cf4629872513e6321c55987df100e18340928c750c8e43cc2d796270ec633b455f809d26de161c2c4858b18be3aac3f9846f228614bc3e8899d08c20a1c1b14125817a197c3fc87250302049462f45af990e201c4f987df1fda294c6214181956618344f9805d017a43144cc8893131e24c44c889270fbe1fe4392801f0b12052c2e885d30cd2115429784c30ae62e841ca835f023216bc84e81808987321c4038fed15aa310a19ec0bd00ba130ca9e862315f62a24149c1472de606ac4c496271312017400f87d30f661f7c3ee8d59192a340c149965c85df0bbc19e4623803e017426180bd0ff2175614b8ac702ed130e5ad89f31566321c30687df100e051c2618adf2c4d130e643880713e62acc3ef860d017a017400f87f9028e589c3268c43086e5c94261877f0da6436c4334407822a0c7448941778d9e1fb43e8831d02ee0e544ab834282ef197c3f6873b049227c48688176863b00a42038908854710fc580813d053504fe02e813f05460a6c09682de854727cc208842d129e0d8c08c86190cd21a1493f8c5e827f197c12489f300ba007c142813f18be27c45d08e690cd21d04635413fa3b6276c34286b1283e343a05ec13f017a039602e843b15fe0a14146890d087616fc9c086d30bb902f609f814700ba039408e80bd152e2e645dd8a810c1a201ca9e87b72c4d02f6072811d027e051c55982a316b6193c306811b2d4202f48c042a381ca04fc0a3805d003e54f415181e101ad0a8e3db811d14e2589a0f0c2632cba0c7415182670c1d039609f8147003e175457d80e516a207845dd40e5827e051c00f80e51a9634cc6ac8ac9100e046c9ba414780ba051c3b48a750512130a0a3d53d2de6331a072c7df15f617540728b5b1566431408d9627017b02f44c840e58fbe2bec2ea813f00ba54f4b798147218a0394b1389911cf21ee44939170828f1f7c0728b1e827f27cc55987df167a051c3728c750c46184c09f46e59566321c3fc872500ba007c3e9865b0f16317c86689912b92310c245c5730915188e4f98c87100e1f7c63a864b0c26589c7f689dd19d916ce32d87631fda15cc21a91ad14ee12d209fc64b149621c409f8de282ff009c27341478e7a188c59e8c53156618344f987df190e201cb508abf02361fe4392805d0b6643149bb88451322266463a89271126089c98f91a90b5a05fc74986690b0e051c3f991ae8b67) (q (ReplayFast.packedGroup 6 0xe542b28a21189a52644c88589145d04ae4c1828104c20d1c1f0812a83131cc407f81250cbe02e402e8bd30766306442282492692129c3c24147803e1cc45f687df0ff21c9409280ff017201743e983ad075e30645e9815b155a147c626860d230226444c788d9028e19dc62d414797da11bc3f982b70b5e3192092c73103de02e207fc12513e603fc092c7f90e4a062402e801f024a13c42e98189024a0e7427887df0172206402e801f0ff2051c63a8c87183e0eb4604834704c204cc4c1827b0502122c1f0826518a6317c8c0858911f6264449e895312ba0da47fe938318d6310c208879886d31964a5393a504420264355866906d113c605c84f109ff2cf41d883bf181113c660f83b516790e760928ebd031202e440c805d003e0e746cc834709e22ecc09981ab04c24eac140848b07c2099462f86ff07561ef40fd81f50cb208842c28eaa89e30d1c40c801f076e0ed46778ddb11ca0dbc1c6826518a6526446e90c5023204a418e8991133a249cb988c5e873b0eb41d88ddb0ba62eca092c731031202e440c805d003e31bc1ce81330ba6306409283ad18060d1c13093ab05020f8462d85f90e4226444cc892711e225543f6848b189a1624a74841109e2319432c81bd074e4e9cb4844f18cd61e648b08c3c891724348c343e188de1fcc4b389092e0d0e7639881ef966e0ec41da81ef180502f605e8b5f076a35920c4c7f90e4a02e40c48ab318ea43cc4c788d912620e7462f966718d60f8460484f109162cf21cec05d017206245598c750c2643cc4c881e1003e11bc29787f909e20e7459e44f1876a0efc60f41e18fe611bc00f87df0fa630241d783b117b22cf43da8c53056e078463542b78a5e1fcc493951d0b16046427f83630d920a04b2d41898172205c408873118de2ab42d990f3131e2364498818918b6599c63283e118060adc59b848b83561a7433487c087c343cc4c788d90ced06263988c6f0b6602e440b881100ba007c3fc846f0a5e062460182b7166e0e760d58261077e04ae1ca834306be0a0409542b78e620f840f7c3bf183106263f9846f0e622ab48798991003e0ebc1d88bd3166e1ed4626818918ca078634787368313007c29789270fbe1f4ca8e858b023213fc1b186c9050224243e8414783562162095c461140104960d584f0817b0eb41d88b6e8173007c05c872b017a2fbc00f80bd073a078402e8125056e02e4395812b028e54f40f7818917ca2f8c56a8be6873b0adc092805d01721cac0958147017a007c3fc87d317ca2fac5f78bf10c8e5bcc14b81ef100e23b40d58bc1158e048c4658bdd17be0e741a14125803e02f40f080b90e5604945f741e1900e2fc2092c01f00ba02e405e812b0e56051c24581250b560a5ca9e87f917ca2f8c563864d120a05dc0f045ab97ca183454e448b803e02f405c872b17de007c05e82b702565bcc245880b100e1a8c0d58d008917007c15b80bd02560174a9e87552de621b405c872b028e1f4c428898b12d22f945f58a9d17e22f8c5e09191217e089c3348b27035623ec5ee8be7055e597423787f30f0e1cdc8718be886db1b3cb3a84e9005a153c38e42b78256017405c872b017a007c15b8bee825702f405c80ff8e62007c5f640bd81721cc405e812b01fe3aa442680b90e6203fc40380bd1d9629fc75d812b1d52195440787bb101a1f7c02e801f162e1e2c3098e910e2a052c42d836c81ff02f4095848b00ba03fc3ef80b90e6204ec0598fed0b5618fcb1346238cd642fa2d5c48b025602f42d580ff01721cc42fc45ab80ba007c3fc85ab0e49122e07f812b017a02e4398805d09164b247f6919525921f4c5c58971132243142d9cc6f0c262ab2245c0ff025602f405c873100ba16cc0a0848b0c4618fe637863f0c92319441d8c3c8b6703fc2d980b9017a1cc4637864b166d16ce07f80bd0172188c245c73113fa31ba07fc12b017a02e4398805d0fa6122c32d884d02761aa463d8c5b18ca02cc7d9858d187a1f1c07f90ec891704ac05e80b9003e1fe42d9851f00ba1cc424545b381721f4c02e812b017a16cc4b889910cb61cc400f8c790f16159655690cd18b5122e2458a02825702f405c8731142202f405c812b135604ac05e80b90e62188c62687310c8e31ba148c6d908d210a42cf96de825704ac05e80b90e62017400f86b105221b9462686410c9a17cc6328c3d18b615cc2b246e5817a02e4398805d003e295423787f30dca16bc62686410c1a2c2a372c7070dc90a46358812b017a02e4398805d003e1bf4626815b0be60a4460c47078c1a313237ec0bd0d6202e43988c4d0e62183455646b1825602f405c86b10c451b9657b864f15251ac6398805d189a193c320864d166e319461e85730679188e05e87df01721cc4b8e8c7a825731e405ec05d003e04ac05e82b7887659543678297050a2b1c4868acc817b0adc095805d017a007cb7986b103de188a358c1ab11411a8e02e801f0c4519f63f683a68c470a5c40388090d9e31a456387ed074e176e142860e898702fc51642b780ba04aca9e80bd056e288c6258649186d0ade00f805d02560a5c56380b90e56051c05e87df0fa625c44c884c3056e04cc1b18285230207542eac2632cb25972261c7d312e22644443895b189643cc552412b81721cac640880700ba051c05e8c710baa2bd4261812b0276) (ReplayFast.packedGroup 6 0x336ca2583a7081a00aa020c0410a3519dea808065088e252a02ac43900a903fe4af80fe8ce30a0414e4371888205aa194c32905120dc49d69501088e253a1a8c351057e19361d5974306cd1926218894e8c8f00bc4898932892b090c099865f0c8e07f205cc49501720a044274647833218fc44480408c7f0a2406f93ad0f9a0d2449180ae8c5f0a2421d83708c3f013c79d4613836a0d7a229c5cb08a5183636797368bf34c0c2f6453d844a14f22f2d44f07b20d722e9c47519f11746142834280471ae401188768b9721fc21983c88b6f10cc4a745b3a71a256400844538fce0504229887e8b5f45b4ab545ab94b605122d0c6571189161632f84a08acb1f243748467129d13f634c84fc8ac71e0437a87cd2cd2258a01cc16727c65a9405f820f007114f65b9822b17590dc6a5d8381015e1f3403743538f025654a7986fb088e0dc20c0c7cf030105561a9815489ff1b3c53044f1907a2e8a257c83d13d10dfe3e2837e894f0eb44e244a18fde1cea210c665084112764a684a0856b1b6c15a448b8cc61d1211dc6870475040e200810289071fbc425445f8cae200220cc0270e2500be369802e874b1f4c24e437d874a1062087c37d021d11562ca8792812b202c338405f812a017a228c64b2cf9108e32b85628017085c0054413868a51a2203c7cb0e990fde3bf83f6815b0d4c05642b1900e0ac206ec0dd24490f8632687168793255c33d43bd80a24b2a1ddd6a52bf605921cecb6b13a20e721dcc46f09710e765b58d628247195c2cc868f02462e442f2901886db103c3e3871e86d34c3cab785ae85e728ac27380cd279e28ca172c7cf011e5aa216cd1ef0573014422842138fda084a15bc06f14ad0a663f98298854710f421594bb0f62252c2db8944853311bc149c59119f109b63cf897a84cb02e49e9425d8ade1b0a109c99f144907be1ad801683c316644ce41cd812a26da0dac7cf0f2606020c4c83d0b261a0443496a883030d242ee8299129d056e36381ac827f20f44594127879e0f3406841238fda11bc2cc8a0681ff108c6dd40b9887a10ac2ee80a9921a3eca02ec05d017202a40938123027e1e0412a8289071a1bd437d87cd082210ec9d6811902b627cc5ad80ff1565056e00f872b17de2bd462780ff8fbe183407f413f81525bcc091412b86b6248cb2a4123824e02a405c805d003e1fe40958147076e0ebc540812302b62acc6048347035659a428f8b5b0c1a04fa0adc127025602e40a383af0e560efc602412b803e01740548297158e54f43678127017204ac0ad8123071a11640c0835f050a45341de812914f2248c015840706ce2074234840f09be2a1c1dd817780ee12e2095c01f00ba02a414b8ac70ff20624095851f02ed04ae0c4801f00ba02a414b8ac7024e02e440c81ab02562a0c4ad81cd218a264449381b5050a59543178362836b01740548189003e0a5c56386cf0cfa06d20e6cbdd075e2f020dac05d017202a4093812b03562a0c4ad801f052e2b1ca9e86cf0baa0734a6081b500561fb408e41b5aa7a1b3c18e81b4839b54f42088aa9125a26645614189824e02e41df81818b422ca41db8bc282570a5ca9e86cf087629ec57f881d10420a1448680170bba0d6c234840f06da137c54384b925265c62093c0a90172017409387812de60a2457086fb076a10fc1518a80824f049c05480b900ba007c095818105262b841d9814797b21cac5ea41278152007c3fc839504aa02e4095801f0ff20e54054805d024e21641a3898329324534b348957025a06f44c3814715c20ecc5ec4147805e10b40e641278ff2007c02e80b90256062428f865f072a02a440c872b024e051c1a3898329324534b348957025a06f44c3842d005e0b940e6c407036b11a41b6840e8313007c3fc8395015209540c0c0b9025606ac0a3cad70fb22fda095c78d164a0ecc59540158c3e0052092c2490cbe55d408381f8823b20843e881090f2100b6487802c81ff2064a8c40a9824a1fe439289f301fe02a4422801f023a02e440c805d02b62acc27f865f0a3e314c30691811322263c49389310256317c0a585892e623e6c2e8811908aa19a4aba852f17420d8c2b992b12dc104ae00f80ff024a047402e80a90ff21c940ad80b9156613fc28f8c530c1a46044c889f3108a078430c8a390d0615e41dd40a9803e03fc092811d017201743fc8725183e0ecc1da83ad167a197c0958133048607dc0d1814718be4f8c0cc8075158e0d0c023818118a617cc47d9181127a26444938c09294e062413680a927b6310a0c4ccef27b6172a0c0d1872bc20f243e384af0e3d051e09280b9183e0ed459e80ff0cbe060402e412b8ff202e40928c1f076a2cf400f872513e603fc08e88190a3e0e545598c530c1a46044c8898f124e24c40958c5f02965cc47cd811908aa1a5a095c01f01fe049408e80b90ff2017460f83b5167a147c6298ab30c1a46044c883b30e4a27cc0f0812b04da33ba092c125039a1cac39880ff0172206402e8483003e1fe45f687250fbe051c601818905aa06d41eb884502b60ee48788aad0a3e242c61e8c4d0c1a46044c8898f124e23c449881ef18b6052c2c482130ba23e6c209853d08bd07be124865f1516186412e8c64836b0d1c3fc8725003e260c09581ef02660b6412180ad264a06d417982b883df316c3fc801f0a3e))) (q (ReplayFast.packedGroup 6 0x539c2d287e900a6212c00147e9901a205c0a18285170a09da2d2c14d1032014c42587e886830d042d24819829a20340a187e9050a1b3c40c47e98fd2123a425c285107710cc13b4819921a45621bec3f306660df417a4817a9ce000a13bc94f04ed205609883590425204621785dc868345441a0480da94616fa207c7c7081d08161c682049003200479d83f10c8e536a299cf3b100105360a6880d102220342994811a0b2123a1a6c7d7069920361df880c901f2ad4559873115592036a73814d091e0a1414491630eba1de436892bd2e76143489f4803952e2a4c3988a9890030fc43ad47f98f2a59023f3d0a109523d4a3eec051158915461c685508c77137c31d4205840a010a3ecc04f225e1f4410386d3051d05360a694e700ba3222225c44b0af60ff47aa47c1804e00740a247bb907e08123dbc77f08624fea0a6c05d02991e46323857a8e870d1c1d3407d985e387a021c365008644e403e80f1253117fe20491310909081610294648aa30d7c087819688f309b4a6885512ded106e7a08f650e863d720f7c05100a60d920e9c14d29ce074c1b78ab50bfe31820e9c14d29ce074c32d841b08f21e440f746098f961f1c30447918ab20dbc1c3880708221e44a5d8165091e11041a98ab518c22cfc5fa8bdb188a052c775943c8f23196c24786f1269111e60a694e703a6196c20d847903dd1d563c295c70a4507be2478aff050a0a340f744798eaa283c1fe84cd08f11d5632d836f1eaa532c17195af00c9106e0e9865b08361d5495996c90b2a16ea3aac36f04ea549c422865b1046123c3788433088e253c1ae441b86de09d40e98845037e106c308c7550952126c7a3441b87fa11e42a8886083a70dbc0e98341868218442fb8b0686832c542ff8e8c84eb532c171836483a70dbc41f81d30e66106c3f682750f3e0d04aec83fd090a0d5c5ce45158efe4b4a13ac36f0e6620fca6883c7077e0d04896855104ea1a6a20dc83f1916106c1a0942d0a291ccea6582e32b5e0d8c3e785be8a2b0f8c00a441badb20d0407980808683549c7aa857b0a2a4b4a0e9c83f06de0d041df873303a6106c84790ad0ac219846ca911929ca525c67440cf819e030c89e94a48a831f3436c86db04ef17741af414d84ee0534a738500829b539c0a68c34882f3a5458d814b1aa1059e72d814b1a6905360b3814d29ce15041c381d3099a29acabe8c551e8a222401e84e9082e1e443d6cbf5029631823c8d00f0d4f31142638c6c882f1d945838aef161e157420b9155098e593a2a0c167029a539c0e984cd14d63d141df88450bb60ef444482d109d2418c4bd908d04a21d0c1f99097106e3ec20e9c72d1909059ea738c8a829b05341c3838f02ce15047028b811bfa383c5748d21044e52b408d959282cf0e3c6458765070e201c64580690a820f941df816718c22cfc2c48c770fae15840e984511815074e3eb8ad115960ec43c9898b2a66073c353416780d22e6c57e8e6d1b0a089c1d88ef12a6505362a0880706821d94399854106820efc401883f078e0f0c3fa83e702ce408481c8ff90f2205345c08dfd15d2074c1114791960e3a341138b9e829b1e442b0908f0f6605342a290888f232c540a58d4c8e6720fc1f9906d227a1ecc3d6908e8683200c5918e9f07860eec1a08d5c84ef09dc1c6888307861e4488880f106ca04dc03e4649855e335a2e4c64f0c822e9a1c9cbb51b3635442e48eac84ef0e4c3db8a3f071a20fc1df841b211e09dc7078baf1b2a3b2485687330fea3afc8108ab903523a9213bc3c3077e0e3451f8f0100d209dc2b0855f10de35d46908df5067e1924a378cbe883720fc55387b284ef0f0c1df883f00d228fc1c68e1f177e357474f8e7d1b4a16243f2833f0fea40840d48eb708363b5413b8ab9211e156c729441b900e1b2c20d47b7871a28fc03480030f1e20fc1df83c304ee423c3db8e0f1d861cb476447b79e021edc2b08d751c0a2e046fe8e1928be348213bc38d0af61ecc3bf8649019e150c2a48277211a425c3a190628f6f3c045df8ed91aba3a7c73e945f1b491ece467953907e51ebe1ae835f009e44723d5cd0f12f11c3e38783848f5320fc26687a593e225e43634799871a220c18883c3099a0f1cbcd87908f27193c40583b10ce91e461c6824f06d51e3eaea86492b851d163a28769a9ce32223aacf4b0946420a1ded44f05120ef41b2474d9ff63fdc3d48ff28e8b537c6f2473dacfe4f0c81142839cc219145cc40179ec21104330877f2a0255a402580170506027c06180ed09da457a37dc6fb1b6a19145b3473b87a61fc432983cb0d021fec458854f09ce238401381c28e532ccc3208b308e4f1fc43fd472187a613341e8856f10c6034238bc6b910ee0c34bda47159722406426c81bb00551c1eb1d87068c930a2c144944f06ba04dc324471382761e921f5c65307d5061e0c383918b321fbc1c8428b85121e0c1b1828b0f9a48aa145c28906c60a743e6828a8e0f1fbc44f46ff835245ca37ed41f0bd51bee328864316d91b9648986c9930e59ba358c6ef2ad512561218133264a07dc9f184952e210106121865f02664c9402081f68d5704ec19446a9902a26fa351c1a904151a763e4834b107a29a234bc28927561a1e09486468cfb0d2c1aa816914c5146e367867c840308043f6846d0f3e1c8a206c41904d6) (q (ReplayFast.packedGroup 6 0x12222c06b06be0d2c1b2886f0807244caca88212a010fee489886e85270fec1ac83490f9204c41b780390bba0a4c1fe885910dd0a4e098829287f701ac1ae881900d60d7409880390b221fbc3ec43e98fe6267c391438783de12220bdc18324dd04960e5947680d705ec035812510a50da6096813d06ae0b7e4c387d085ab0a242b1429b8d8e1b0407c85470afd05ee14d886f007205ec01c838d00d621bc24e838705360b541b1915327561f243748489009a0f940b842d5893a454c09e83570d9257f214dc86f00d60e341c3803905be0a6c124865f108a2a140fb94f113621de416a83e914dd0b569d583630f920da4910429b90de0e3c01c857b05360d54146828505aa0d043ae807c853721bc14d82df80d621bc09682de87d30d6cb70957480d70f8c035430fa75a0a243e696f0800331545ed8001188908b618784f882f70d5437783ba829b1bdcb2a814c82f31a9c644406b87ca05ec035835b06aa0e341c7838700720f5c429828d050a0a243bf93a3005e221416a8a1d0e5e0fa46678497045a05e4b938b7b08f505e681e8fd702f22ad2116d3a30e5e0fa466784a907f6100ca49822c88071cbc7e08ab487f700bc28992f70eba08d611a807c87d33c7455a8c5502362cfa1ecc50f05f21d5cab043bbaad659bc52f422d9fba410483d822d20510e2e7aa92af06830f64255849f094a3d4211ad527285e3f520bdc03902f62a540bd806b10de00e41aa835b051a0a1416a823523b615244ed4235a9161b443bc93992ad505ee1c7838d046a28740bd806b0682000c146857b00fa112c1ec434180d60d5401c886f05bb0a3416dc28505ab1b3c0f84235807216440358355046a1ac4035803906b64e7211ac06b06b60d5401c8235050e4e7422684032cdd08d6502939c82f701ac1aa803902f621bc146875d0fde4be20f8d19f13b200aa0bdc06b06aa00e42c8817b0da255aa0bdc06b00720d540b9838f000505ce36b973680d701ac429888510a601ac01c817306c61f3437a882111f905ce01c806b10a60e3490e84ff0dee361cb044105a22e0fec2bf406b871a00e403588531176183c3bf96e7086211144a7802b06c6041427f86f4829b1f2c3e687c50da613fc1b189bb0a75038e071867681bb03742ad85611885037663a855d187501ae01c8387071e0e3403583630696037450e8b8907ca48146688fc10cd22ad454e8aa315562a843ef964881bb01ac1b187cf0b7a038c437406b87ca48741c6838f070e00e41eb806b143a183cb0493fd029a012405282d501ba0b7427f80ae81bb400c7a9905520e2037481d414d871e0e3450e9609243a00e41eb814d05ba13fc37b414da0063d4c82a90712076285406ed04b060605cc06e406b828652ec01c8591243a0d5c1c7899d000613fcab54039807204bc0358133299501ae0358039025e5a1c1b2835f22220d2c0a683f3000e4a040cd8bb6829b0904a11406b807204bc1c682e3299601fc04081a72756006412281708073539c0978039024a123a01cc3c3046a04bc01c814d082a01ac02982db0de22a14225915302ca2a840a4817b03e20fa211ac12f0072053420a806b00a60b6c28086f1150a112c2bd828922a60e1c1ad8aa102ca3f041a08235048a01743978797100101ae01c812f029a10548a982db0a025a0c82c816500d619cc0f7844b00ba15ec24c406b825e00e40a68563082a01ac4228619114e04f41ab883525f101ae0978039029a41642bd806b141e3d5403e406b825e00e40a684152d063a841c583630f9214bc4a483fd00d50e2e0a68415027a0d5c1c5414d829a11249568141091627b42de40398786123c3ae812f2c4a0b6c28080390ce60eec1e48027005e1e441ec805d09330d045744039891e04bc01c8125907e499a01cc12f091e126c14682892c4a0b6c28084990eba04945378aa1007201741a0449b8dee0a6c36a86d300c104962bd86190a8e15fc0769575024a0b7e09e835b05bd126609783d92a4e5b6495996f32caa009c01796e106b655d43c842db871a090428c403f9e9a423c82490631f56414c16d803e8683381469083410d650f663f3849b09463d7a1a0ce1f1bea157c707414d8cc61994224412f829a0dbc399812e83a71eb455a412f8932216c42781d3029a0dbc1ec838709320e3c437802502ca006ca79844120b21b5437a80a51862207443083410cfe23244e683bf025e35d46908b811c0a37d465f87a70dd5218602e8ae9170238146fa8cbf011a278c7c9484f8932213c42dc28510dd213e012801b05be21ba0e9c3d909320e3c0e98285091d074e1ec838f091e41640e9449990de05341ec884f10b61264029890d06aa0e3c37787d10fda333a24cc14d29761264437485b87b20e3c247814d109e111c2198441121a17740e98fb30af63d5489695d924ed074e02e81d2909f0f641c7814d109e52ec24788598536050c16f4853871e123a427c3d9071e05341ad884f051a123a0e9c3d703a61d12427c90d0b7d18462bd8610909744b4a169276900b201424748198512123a3f4c5230fd107fe0ff8b8f1afa332c71c8817855e06a47f045bb89e6394203ec05d00f916968fd91b287b305342d2835d06ca16ec1ec886e901b57145608ce3192e328c6748cdd13c22d322ddc5a5029a0d743e785bb10421f3437c886e8fd313cc69545a5829a) (ReplayFast.packedGroup 6 0x55aa0d0c8091016363a0cfc7cd0302253a0cece7d1aba2efc75b889d1b4900de73e8d5d006e2efa0cbc1ff09e6052c7184183951e193c3208a908303136c973417d88d247bc528871e829b21d459140f189c21a32077c58111dd038e07187710ede1db466240e381c633bc3bb8e4481c71dcc3ba8cc881032efc73e8eb71b4a2c8c45c8ec880d71dc43ba8ed4807320740be400d977e3a7c5918d5d1b4a3b244f08eb6800b00e4002800d108a081413a808101e62a52006c00d071a001417194cb275601fc00d80810182069c07883630f9e1f2403582cb017e03bc00c81712622007407980c32b5e0e3c42980e30a0e5b9c50e84e71f3a07445a38b45141a2d22035c2f505fa1df4bda400d800a1eec0064043881217a2006c043000b0f0c0028039001a01ac422865f029a53c4437414d90ae0c4432f8249066e03e427841058cf60a041438638801b0034002806b07921b4c00e8027007224442e58105068e27643e887eb02990416035803928b60014035800d0792007401380391222172c08282410156053666787910c8e0e2a082c06b25320014035800d0792007401380391222191c08281331a7a065c1778214820b009c3c8801d000a01ac2e58039015603b61c58cce8157009c3f985d280e31e24461400d80d62012002c005108a01ac01c800d2d065a1c14a8071110602ac3fb834521ba0a2407684130f5e16742f4803f017503b615b8898815700140358071110600e400687f7068a0a54b43968301560e1413380ed269e1b3cb9b8ac481db0034b4180390fee01ac1a2800500e202acb5a8384815700e444196830fee0d1414a87af0b222264a67912f0dde0a3a038c3e7001a0014422806b00720f04055969f0fee0d1414a96872d062b143d7838528aa1b3c1bf80710d060cba055c65b113202ac52c8822801b00140358039108203b440c80ed000a21140358039029a220c1f98251047a05ec082949906be1fd43e787c90f9a535c2f496cb070e120c006940103022214ac6857f0339060642284832362290423d8251108a11e40068576820b01ac002814d110621141f9823d02f60944076803906b2013c2d28181110a0a140c181452c12009c083875d29ae13ac082819d86822af20c1c83b113106066c38614829b0014035814d147a0534af9806b06be0d2c3e687c90f9e03b4a4c9429000a00e48fd88410622023c1f3833729ae02fc07c91db0d0a0694278816110423f2c2f686bb0ebe1e8c23a89131f2a200a0a6c0ed000a01ac01c8359009e57cc18883e7066e05340c0888512220b6c0c18129033e3ec42ef87d8830758243ae89da830325dc30a414d908a196c48d40ed800a2114035836506ba03b486e814d07e60ccc17e817d8efa0df20a6c005108a03b486e806b007221041f380ab091e25dc1de40ed80d60d743e687c90f9e0d9400288450072210407683f3030617a41c386f7091d03b6035835d0f9a1f241b280050072210418883e7066e03e46c3897709e21f7441093fb091d02ae32d829a800b01ac01c945b07860012038c34524ba09bc30a403b8f4e12445b14005815601c4002806b007205f49e180ed00760d941af87cd070e148c025894f08e25c94984809712f503b69e18545220e03b201dc06b029a013c9e1803b07fa48c423d877f050a0a24061852712da207c067403b809e01ac291886f051200ec2d240ed8f66160c40e881f01da14a20bec0ab00d600e423a817d06ca0d7c1a583fa82fb00e40558005029a013c1ac82db10dd0536035835d070e5b9c43740ab80d602ac002835f0696191c43740ab800a01ac01c848f0c8e244409487ef0a7501c6002806b007205340be93c300e202ac1af8387138502ae01c817d278619841b781430262191c055847b15da4bdc06182810a4e207406740ab8cc210bc5208471033a4c5c04b80aa80e3198401c836506ba22ec0a18387030211c4038819d8a42148c40e87830ef61d548d9417d88ea15040c09736829b0014035861306de04c401c85910fde33e2038c83f0f6500fe1a28ac50f5e1c3a002c3c300d600e4a2d806b007e00141af8071070e184466740718916333a002c005007e0a4c035803900e2013c1ac817d033a04a40d086e502990686035803905022bb42048471065e178411c419d828a21bc1de80272be611ea0bec359009e05f409486e510dd05f62bd960902fa333a038c57b00d60d743e6848f0dee333c0f78489037d00fe002806b00721fcc01f836506be24ec3e787cd06960d24224871b0a5e0c4c2a9819d0926068201fc03910de1b3c01f804f06b20a140f8403f80721fcc002806b06ba1f3c116886f052600fc09b8071000a00e403587f310de0d743e7822d0d9e1114391403f869244cc371857b143a582496583bd00925324842803e829b57cc520847a800b15ec035814d046200146674231807201ac0a6835f06ca21bc1468230889300e467c886f08ea0a34015414d8526053422581370892123c1ac81290dca00e2245c57b037d1126035803906ba1f3c3e487cd129e123c37b94a907fa207422483f2889715ecb048341199d05360358039029a04a409b844b06b22674488886e889704dc1ae834912da0d743e780390fe611d494c8449830617a2222c7f3106e178a0a6c0390fe60a4cb04886f0d9e2b14027814c85270a4c222400581ba))))) (q (q (q (ReplayFast.packedGroup 6 0x332c3b78cfc88071c941af83952afa0d8c3748285051a243408b84028dd30f1c0e346e598da31845fa8b3f13c2302a371c80910162ffa370c7710ede2f2236ec3c5284d1b568b196408d930a1414686c7921a16f2361d50114811b062b990fe8bf31fb48ed86850bf11ace2b785228d63102426282da8d3b1fcc32c873708de27ea10bc83d29ae085c44d468da9760a62324c7270e421e5439d464197e22ef43518eb48b6f13fc5ba83b11ad102f605e85b68b6320f426687ed0c910db61c9836d0c8235246c785b11ba5147640d823911f21404497860b142614742b9822113fd1a0e3f285890d961ce21cdc7e50735094e1298ddc8413082456d447d8fda11f438d46778b264ec499d85dc8ce7112426846498d02194c43488e08c7715bc8934639a8ea1d9ca7e46359cf6193c5de4037806e2c8a309c057035a268c11c89371a6a2bf472d8e6d2cce398a308c7d71dd6059e0b38afc8c0714641b145f39d62363c6718eb5064a003a0adc83d0cca1a040ad86c08b63338cb978eb48727361469a8dc719ae39f419b8392829733f40a58edb055e3fc229ec1a100ae08e228cc77b0cca1f3c3e487cd0696067c18c809b09ba031a249c7c108fe124a1b9c37309fe14646b44373834201a4428881b06e6268a0dfcead1d2a06fc3358ebe8a3301a428c8b7488c7180c231453b87de1be2289cb630c9e36121b9c929128223ac29d85f30a7a0dcc28985b08be72e6c5cf931f175d0dce29e85b106e606a41058d4c8b633a1498f8ea48a7b396c73192191cd914ee6c28d89263e3652038c33f035201c21fdc1a110a2206c49488eb07f656c42d840b58a821dc43eb898b12d2019c74c8d89016a3a7215bc2b719650f9e258853b0ab60f9c29e413f8cba04fa2f4c83d060a1a041f587c7112e083431a45e1917e12a408b45df8cbe0d7c34e96448ba7196434784568a8b15141d540cd9452139cb2f80cd279e18d22e4c83d0cfd14c66cf8bb91d6214c46ab45b78342391c6cd8ed5176a3544756887b117916be8918f908b4f1d7c3ac879d284d163e17984c51455163627f8f0f13151606ab787368a4f20f429341ff83fe1e6c4fb4561879a07fc068455d8b3a16ba2adc3652451154e3eb8894859f1f5c2a38afc84a70b3c58d415b8d0220f40f28253115d049632f883d02b61b049e0868b02491526914851d0fae335a2a3c7d71cc639ec0b38e27098e3ba2279c68115e21f3c3e484f28a8b0ea4419876082032c8c5778b1d160e2c3c58a8b210b1a19ac08042b7992e0adc674417f82fe59ca239c26519662dd46898db91b9e35a437d8dd30dd637920bac2571c7609940ba43a39db6394c6ae8e9f19fa2efc1d18eb70dd63692167ce731d2a366cad885f5075a19d2129c7c72d5108266f28db91b9e094c6eb82091ba5054e23982cf02a5150640588071b4514ee58a8895153114e650e8fc08a532b445918ac115962b6cb978b208a4f276c34280cd252114666e98dc70a270dcc6eb450f8f8a20943ac44ff876a0eb45b14433886658220bac175196513ce41e8a692d510f9e79a83e72451136e2af870289673afc7568e95163624d46a844ab9b4a2c8c6f38d5d1d3e129c764417596ea36e412981748037007400d879d0f360b2c272875e8953085c0e340e1a2c60c5c1ea802901c10f9e1f38ac0894b1ddc3b88e5289471a54909416f9e2a3f24795816f1fc510ce21985dc893f0e3cb0a449ba1fe1b0a1f7d1ef07dd126641e87cf0f920c641ff82e509ca5b34066928e80c7050c03185dc892f12ec43744938dc254aa248c3f113f200aa102c2050bb9122e3f88305035a28743478599096512261f8847b0fa200a4894447b87e200ac26287590ebe1e7416542838506193c3208ba488e30f4c34087270ca60f449a288b086c30b941f5830506c2112e3e3930b2d511126872847d0191111e34787ef10e60e4440f821b251d11162c98655028228a2217c6810ca6099c22b44138ef6478215bcca31582129c66e426584ca0adc6594367a2920ff41b3440f87e2272215bc265056d094e56d825316e90ff606582cd2e85088e7698ed5163639cc74a8bb51bba1d942fa83b504450fee73d8cd71b0a34d435f8dc687cf08945a642e1811a0b821bec37d218501963d880648783208429c85bc82e71fcc23786e902e50ede36b93ff21ca1c6a1d0c81b21ee23ac1d08d68873b10ac2ee40d781ae284a1c9c32510b90df639880bc82372d846c1811b159d052e0a58b2280d701ac67e876d19e10d961be8364841f050c107438f888e16da1a0c3411af90e2e1358634870f031c051837f817e072a1bec3af076635a21b6ce7d0c823ada1b2cca3075a32ca1a0cdb91a56332c35f8e50866f39ec3248d8486671b642078718862303cc2c0430991da118ca2e89610b4d0bf65db8f5483031b74184818085b71b641b642b7876a2d3214dce6d1cfa157c713429596b217cc1ce4293ae3e0bda13ac5c91cc619145cd42678ca655da132c3b707662dd2129c227044a375a11ec76f0eda391a107c90d04c9052e6ae814b1d3d05ee107817a833f0d1c4a78309033d08e6ad88674823f25ec1e283c7023e134c291421592f61fd410a42318f0a094a10ac6930c7500360068ec91d3e17ec591420589c628aa0ffc7ef0f36163a0dfc3931ce50696347971b04d65cac2718751129e) (q (ReplayFast.packedGroup 6 0x5fc8c096271322202c3dc89270b5a2fea1b5c6e117b21ddc62141f380c602c404681f300010ade12b8a9f03a63f920f9c72502eb0cd4098813b03e601742a095d509560adc0ba845f122622ea0bac1192dea05d471d83e7064a3bda0f9c205050a4162031c72500c602c40468001023207cc09b812906d6112c02e878f06e5112e3bf81810912244cb94436b80c602c4000811906d612941b9c3730fae31521b5c00103e604a409b8063011a0174368877909125ca414285a706c329e49de41f380c602c4258800102325a940d681f3056e12ac0d086110ee2184a0f9c00100c611fc3e0841b03e61442031c72500020d8445d828500c50d8600080b106c210ec3ae851086c304c409d94cb199e27ac3c88f5510961442070c3eb08960c12058c725011a0004070800506ba013c142820f06c2275c0a280b102165aa21b0c24f11060dac1e283c72be65e6a058c00101c20014046835d050a083c44287c10a221b443bc86d50b4e02c40b640e19112000404680e10a220fac1b0930b064e5aa21a6cc55188a04845ed834d167d03860708001011a0d7414286d10ef2169c09489950eb9038644480e10a22194c2f440e18ef220f49b587790da20234000835d0b4e14dc3e080e087f712cc7568d9b03522ed2126c24d15690aa64fe8c590c022aaa126d5c50dca31da046c08d0e49033639486450c9e3122046c00106b603341548459049a06b441f96a702320fec02e803b0a825754308808d1572184a284c3c7279d0236b5381ad2dea02321fdc35b20b102362528ab503a63bb4046424d80020d6c154824d000902360e98c8b188a31dc5ed8b3f18c2023411385fb1dc24642154c00106b60e5409d80cd20b20242066c00106b622241fd8459055214243e083c7279e0334288c05d09cf00ec27340cd8d02194c06688e10c6e1f1c2a787fa8a1311fc3e08889107a1de49b581f2855300141ad94bb028614dc10789870ef246f4154827887f70004444839503220fac09d86a9025204dc258835b0232416402e95d50726261c3eb83fb08221bda000c00106bd140e6458c850e5a30d21facc5318be0fd459e44e789ce2f6a0f6c1ed191505fe0ea8c7718c217bc62a40ff98fe31846058c4518aa162440595a8812301744508c8918422f6c034876b02350006392800101fe05fc048838d00ba213423940dd98ee308459f8c61024230d406e85f70e05024607f86d10ef20244257c4dd0b4e4162048c00101fe05fc1c6884d012211ce61084731915024654080ff000212bc0bf884d0b8a1b440ea809106c60a141468829074d02463bc86d10de6416421685a71226208c314809103160742257c7790da203fc82c85a727624ef20bfc725107a140c44486530d0220f42e4830507d612bc35e87c7116215c40bf96a88a071de49b544e798da2cfc3228c6d19122cfc6308bf518161bac62241d998da315459f86ff1815046e6448c5517ea302c15787d70b1903fe3928001071a12c41b1811b03b21c4c20d80ff033b3adc0ce960b1d9103fe2398cb30ee203fa239cc7718aa2cfc5ed8c0b02421f5c3b88f0c883701741a0c88b0e5d07661c6827b09620d040ec83a303db32246428bdb1816048400741d986821294ae2838d09621b443bc84030b4e130407f81ed03b2106c5df40ff8342374c6e38b751b9e35a46eb80ff0fae186a0f6c1ed03b307645d78b9b0bde2e7a0ecc4a52b8a06842588c550fae0dcc476898b0ab616a40ec81cf122a24e41148503268638ca0f6c4a52b8a0684258841b174e07b45d78b9f19ee157c33593848837068462a87d72b6208e44c5855b039e24e411486211d490d06146828500ba1b443bc85a708064ef453c875d004e0d02201c7790da2169c3ae95950683289ca36816c82370d8c146828504f600041c684b11112046c02e8ae32baa11cc1d185f301520e4c13a87d711da206c4b588eb068214c49a883118c82368a08dc363111200041c686d10ef2169c29b93bd0eba10b4070c0e102d90006000835e818b0c1c29940158c4a5532000c72500020e541b1883f000a2ae419380c508060054b5b811b029712d425d85430621046e21695ed09ce01c60618ce0802b00041ca8363064e100cabe801500e20d8c193828d107e00143e886d3130e1bb494580911046474459a80c101861e8caa640718f8a1bcc41088350c650056000839506c601c419380c5035a100cabe805d0ed252e414682850dde0e9c41983e307ca2ad47dc841b143e44147e780150296046a201c363051a0f5e14286d10daa20cc1d340c5907e2ae400286810ca64dacb5486330de21de4b5b83c70386009cab98e69252612e2038c395000a05ac21d872480031c941af839506c6100c1eb883f0dba1c8403881ad101a00ec062800080e302040d68b930ed231dc3728070818b0d7c1ca877f1046001421b8363051a02043b88b93035a1b4495e964109825adc2848511096e49648e880bf106622fc0e387d10c2231dc0e88587173e2e9c33580c4800320fc333958d10461de400081008e430e5439280050e1e10dc3ae805c8e1f199c374d36300b90f5e392840306be0e541eb8363110a5634374805d00761d141d186fb800201c654c8b1d15a22b2c5878071158100060008b3e8dd30d7c1ca888506c60a3414280050ef21b543ce942702da009c53c44a5894a) (ReplayFast.packedGroup 6 0x3544756836f0352043c6ee40b98076000441e90dd052e02e42d888a9000a15e412840b9842a02e418dcc0b041f0ec459f40b98172000401d883d21ba0a5cb7983a5042a302c90b8c89167e31b44de8c44833732245fa8c6118aa31b41cd8c448173000401d812f0cb6123c18d87a90172230409d820f158e0e54014819a87470e8c5d38643171d0e8e32886451c710bce61086a318d9005600a913e852f20f486e87ed0dae1df43ca84fb0cda4dac03686de842b00ec000806300b902469e3839d276100e641f94f70b261c043f693b10b1e0bcc1ab803906620852031c6d70efa1e543ad831509a100ee048806300021fb41eb8445083e00ecaea8069052e0f9c167c3a50a8232245fa8c0b18c2315463f86cb067e0fb214bc445083e00ec1eb95d500c6485c14b83a5039e025663b8c61167e02546364297812200043f684a907ae107caea85410076111400280630d9e54f414b844b074602943e8831d09d644a42d1835f02220e340d682cf07ca07445d38baf173e188c5c743e7800a1b3c14b844b0fa20e9c19383e688970a5c5634445800202441eb91bd000a27c43cc957d04a212a420f8bdb1912302c59f81d3102e31b2128ce6904a222a220fc3d700b90f9e22c85da87af024441f800500c600043f686d70f2a13ec10f83c503120dc434d832307ae0f9ca48806d2dfe13421f3c2cb284e183a1ebc38d2e0213421ded64124ee0c54bd943718f2a1b5c1eb4189907e1e5427d86d7000a1334340824f005211a49fe95468123018c0c483bd01210ca651f8e1d1aea0b16157905e812b19ac04a40ff82fe03fa127c6d70fda210c8b182c52da200942d1418980021fb4182818882370174aea854117b6315459f8c210c9e046a0c4c673237a0174194406386e2018c0008189049e001441f836f07ce107c126c24d1569093e0c4806306e2093c4268444871f1b3c1c789c8888b14a421acc7717ea302c63084a71841093e0c4806306e2093c09d84e70e2602cc437424f8a52093663b8c610bf609320c4c0010cb6093c1b8806300021fb48de8189065312a4067c33517b632246058b3f024231b415781a92035018e00083290ce61fb43ca80cf0dae018a1b8c37100b9107ea7b93b1088a1e140a184d9129e19da1f3c297087629ecb2a88210d920a1440a437180020dc43f686d70f2a033c1de8063800a55341e380630d360f5e236854d0ad2551a031c06313910ef6339800086e30174194c83d0dae1e5427d847d0cb6093e41e84cd0f4a0012102c83d09f61e5436b847c819f1de493b888114f644b2000c001040a093c6058c55167e193c1d880ce835f1a1c14540cf819e15046448c8517ea302c6308c5519161b3419f85890fae06ba070c0e106bd0b961ca83bc80030004097872484ef31dc6308c7f19162ad43ea85fb02e9093e102805c825f0ca431786ab051204bc1ca85e48433137432b96ab0c6e1f2c4158322840b00040ebc19f0e49073e0d083a517262d8c6c78d891b3636546c28da50cd617bc3b681d70a7a52240e78012833f0a2482c419b80de0d7408fc28104ed04065d38b0f0be2040471c410f845222da067c0cf1a821f846ab40cf8fc61f9474c408b8f0a53da032cbdb03a6022a031c3490f92175c32a820500c90006392800106960d243e48063000a20fc4918371051a244c1e283c7019e221455c819f021e030c04f811e821f1e8c34d954c819f0f9c1eb837100020d541ac80630696244c00287cf019e066c27340cf821e0f5c1b8800100c61f241aa83c7078a0d2c14680050692248c41f87cf019e1e8c543954d0d36093c41082192d6e12d2127c00506960d2453c419b842a01dc1258550821f0004031837106aa043c1ac82e5049e066a172c3e700760f5c00082e500c600141d187cf06960d2449193d306e256341ac86fb0ed10f9e02e83d78002018c1a580050692248c3ae437180020d2c03180050692248c3e686f682eb31dc6228c0b167e04062af845080c70004031808d04f60a340cf80b0802f0dc400b408d8efe1f3437a406380c609ec04680b180ba07b2046c06300020d2c1a487cd0ef2169c4ca86f280c7018c0009059012214441c7816b06ae05d2031c00105ca1444031828d00020d2c1a487cd0ef2169c29b836080c7000403182e50a21018e3e687790932141a000c72507ae0404000808d00c60d7441f80b102322ae436e83e700ba2e4c01d80b487cf20fc55c835d009e1b44225837302110f5e392810101622e24031808d107e00041ae804f02320f9c01d841f07ae02d60bf8c8b17b602d462a441f8cce208c3bc84e687cf0004046835d009e0f9c02e83d787ae0d721f3c1010162018c41f870e832f1de402e4101811a018c1ae883f000a02c4000836f019e11cc0808515086a290422f84810aea12e2080c001011a018c41f835d06de11cc05880cf000a2a1c0808a410902107a080c3e700c602c441f808d06de033c543800106ba11cc36e96a5026216940278005050a10ec48687d906e61424080845b0889040627481010b76065c3f44473831e5c6222fc83f019e25ea1f3c72500c602341ae86dd000204c40278285130e24343e8805d06e720ccb2041f382fe31dc6228c0b18fe405462a40638e4a07cc03180b1000204641b98472854f1de438682a686e701743688779095e13bc2588b8906d6))) (q (ReplayFast.packedGroup 6 0x1b6418e87d10a5e11a4247412595c6302c6308c55156a31fc2fa819a81230004071801500ba0e5404880ab8792025448880aa8123000400a805d01c6048cae18ae3107a197cb0884cd0b0a55f4a7884e9072614a40488547023204b409e8365141225c411c88f301ae182c09282210a91048e1ca84530282198c4da8105091a14ba071c7250002005402e839504aa038c1e487b7023709ec0f640e3802a00041ca85cb00ba0954057d5d5027d02461ca800114860a342ef4015802a02f43928001002a02443f783950da224443bc8255079202bc18c8029004e00741b040918fde0e542298d8702821a9433189b5020a1df44dc848d07fe208c3e68a3710561d6200ac19d002a024404a40af833e06041e440918e4a00041ca8779079200a4013801d003729e43974015800258443bc8724801b2234a20400180020054002801b001a024441f84cb12f615d403b96568123000400a8005003611bc047800d2592048c040d6f90101006e392800d002a00043f780af071a0f1400283c70ada20fc048877f086e046c00d93fb051a25b43699681080a134c0bb9232815f005441f8001001a0244047800525921c9400d808180ba2cfc605808118a9024627a810e810331dc55a860718ee2ad4636822722f5006e00a8005001a10dc00086d1033e141c0c0828d129e0eea006c015000a000400d8091015e0e940478173001a038ca8d808118aa31dc55a860702ea2ad20d2c2b92e920d8a0bdc6d70f2a15a42bb40e3802a0014000809108de5be402e400d907e1d8c7f680e3104600343334173811e00142379023107e132c1c68a8712f601dc1259701096e0fcc4e581ef06620fa43ca823081cf54fc2f583c7233e0582057c001002a20fc04884cb000a11bc00d836f0c4e05cc3c582990d1a1a644108025060e510419782f901ce0352048c01b0e49023e00291db0d0a0c7c1e3890f152a1b144bb817b0f55006e00a883f000a00043f7801b02361754048808f021e199c41194f10ec602bc09fc541190a2fd46058c8918aa31b40bc8bdb0fc61b343eb858b09ed046e1a4828501221164307410f8fde1664347971b063e1e8c241854f2e0502be000801500361fbc048805d011f20fc00287790da2208c33385992ad60d241a5808f034a248c1468506812300142c8836f273e050c098856505bd006e1e391db063e001434287ef121e2a54362891112ee05ec2f34015802a02448618001037e35746d28bbf1bce04fc764810f034606a44808eb6802b024400a80010036379c05e805c8037024486180150002006c05e805d0a8218e476d8da5177e394c76a87d50d96225476491db1b0e085c3c38e7d14923ada00dc0910002005400d805d1915006e36787ef0f2a02e4b20927700361c8a048c1bf184202bc0df80910002005405e86390a8216dc0eb8c0b02360e94034881b11d62fd417985a10415046e964848e815f06fc6108001002a06fc04880af017a16dc2a0823d167e31fc45a8c76817b1b5c3ca80b90aed02be11e85b723b6361c10b87870f2a00f41d28ae3017a206c4c588eb12d20c4435388da812306fc0e78541002a1b3c2db8b3f19121d9408d953d186a075c0488c77051202bc145864b0cde104408c846318a9075e09f80008237073c0df8c890eca2cfc2a080150d9e16dc0008c450ca2046c0488c77139e0a240578c35093e141462a411b802a00046c396f30235073e0ce8014837f005402e819d89a202e63ca83152e1a112200dc47508ee1e5436b96eb0d765a3cab5881f069650c480c40158036322c00a80b902031c9406dc0cd035e0b9205cc01b01723082066c28906a502e600d85b7002a00046428bf518162cfc622833f0ca21dbc3928781051202e42938c8918ee1b343c483f904520ab417d82f701d60c844d0833b0a4a0c4c77a40b9833e005200dc01503ae017200ac01500ba322c00080150a4e01740484015802a322c00a801b01230cd45ed8c7718162cfc0908c210ee2192c1148525084e3bba00ac01b002a1f4c2588c1f181231d459e880b112a02e41b540158002111c00d8015019a024406d40b986821c92048c001259200ec00140158962006c0a38771002a202c3e9885113260004392803b148a1cac8628bee80771b4424f875c8037006c64580011b0e085c62a87d704ea06845ed8f351841006e39280010072006c10b8d870506202c3e984b1183e31ac5f98b3d0352082c09f88eb06d6206a00dc3410002361c10b87790da220f43429291043602fc3f788af23b61e6c00d803b0afe5cd430e403b817e08ec1ca91d1158a3f2c3958aae8073302400ac72b1809000610a831b000100363f6877d0f2a00543364001842a02e400680690076000401c8063033900e601d96f30001003601d800100c60034080800500720a040484101842a02e4006884d012b10d455a400d8172085401d8001001a04041078094833b18e41674095800200ec10a80b9001a040490b819d2de60e940df876d01290406b7981ce801b02e410a95c50076000409780630c72093440984ff0b6e20fc1b787010e8a003412883b102022ebc5cf8b8f21822a62128cb631b1236546c78ad11afa131c196424d842a000401d8063025e18e405c8c0b04a20e6c1b7824c87371f540d095c5103623ac179cbf505e62cfa080c1011d4909461fd8ebf176a) (q (ReplayFast.packedGroup 6 0x3860358031003a05da06fc1410b8210f42158671005501ae018801d002a000403580910e49007600080150cb21df4a4f913f072a04140148027003a02be22b882b0921024600080150cb200c43c0913f11d100c600a800100620244347856b00c613ec064883f27bd0246018801500020244057806b02ee196441f8d06817b005455d8000815f00c43f687950dae19cc38d87950fda55341e2856900da13e2048c0910062015c0008415002a196406f8c0b156a2f6c63081d318aa32242fa82af237a3fc2035c83d0b6201ac33f40918062015c02e406b93e20cf202bc7ed0f2a0ef2018c72500d6015c41f8001002a196441184c3006210543bc8e3f0832018c0b081ad0c222fd46058c5517b632146308c89067e0ebc2c485ce80d71c940008057002a20fc32c86e880c71fbcb3f868f0b01015e01880570e4a00041ca80150cb20f2404a87ef0d1e1cdc23389fa80af00041ca801500ba1c9401cc7790da20f24a4f84e30b3e143c18c4031802a00043408619000200541ca84f301c100560008015107e00c4b3c813304824ea405c8349254a4f6c933828e806300e400a883f000a0004018866524ce43c493d806300d6066c02b83a5181632245fa8fc517b501ae1e281a7099a1a2c0cb40638002005441f803124ce1c92018c001002a00c4031803900d60b5404881730342302c62a8c7f19123114636858b2b9a107426380af029a2d942aa892b12d64d2c1cc95a8815f107463b8ab50c0e59344c640918002018c16a872480d700c400a883f000a038c000801500c61c94b7982a700d5018e0318001002a00c404880390179018e01c8175000200540188091000a02bc3f686cf08961f442c38063043a332c6748ce319f62adc26393852a2219a466e846f01cd018e00a8005007200c4000809102ea02bc41f86cf00c61e1cae68c0b18aa05e464483af0fae1d220bac015006220fc002817501c61c920bac015000a1d7482c842d0dba05b2092c3bb06c5038e0ba80e281bf4f8c03d8164817b57340d08c0b188a315463b8ab518da2f6c63f86070b160ebcad440918282198c20a80bd018e024405f81cb13cd0246051945301bd00c601c801500022a142c2809100621e043be8124806300540008a850ec6024400285850cbe092401c81a70cd206a46828d2b1a6a352464b8d4100620ebc0c48d5b055e131c3fe8831127e250c08c896b11d607dc3a581a30f7d06a60008039002a092432f80050b0a02440d386690351062600080150b0a0244542877903121c920d4cc55156a31b43a08c60834f27c45d04039802a20fc00080390cca49ec02e419b800200547218004832f24740ed80d08073005441f8001007202e6b3c813304820e349d4834b07e605c402582ee807302e401c805d02eb0054002846f107e132c3f6817b0e6a139201cc039002a02e441f800501c601720b9c83f000a05043da86632602038c3c285c1054610f421589ac81c713ec1b8970481bf012c3a340bd860e52ea01cc039002a00140008a850b0a024405c83c513e213345d0868b128e06243c240b9807231e2048c36f0a3d00e601c885f00b9018e3f694d12c621c6410f85fc807301740318001002a1054153803900d71b44002825501be0a2431f850706ae0b0449140399c460dac01c880b00d631c45ea8c4f17de18141ef406b80720dac71187db16ae1cac4058c7517b218144694063800200540cb8a84802b000400a81330122018c332806b013a4f6c0fd8221034605d4610406b80c6000400a81730fda02e40ce8091034201ac1b280bd074a066c02b898b11a22fd46058c2117b61afc64440bd826619948b78d5308aa06d41b18307018e026c92e899f2bb5018e000801502e61fb405c819d0122018c1d295cd0342322c6058c21188a315463b8c7f075a107407f91c9017a05e2031c0e30122000400a81730fda02e40ce81332312198c03185c1027310446458c4518ee31b463081391911038e0488c210002005404881730fda02e40ce95cd0342038c645419d826620f432f8243264a07dc534834b06c64ac418340b9812230840008015012205cc20a80b92a7a2224099828b0cca066caea805703420e4c3eb855b044226dc0fb81a70ea606620cdc19d02e705cc392417597ea302c1d688b682e700540ba809103422224389805718421c4c0d7817282eb02e439240e398fe271c5ed40b98122308405c8001002a04cc187809101c657340d08173991631545ed81238fae3cd2071c415000102e600080150cbe161424a409180ba0674392841b00ba000400a813301221fb436b879501721c8c35d94910cda0c5c1ea8821136102463928ae10002005402e819f0122038c711836b15ae1b8c3e98971132229148c090c512dd038e24e86ab0805024602e80012c221de41028724802b0054571800100ba0e5407187ed0246024433280ab074a05cc02b8177033602740828027146a166c0ba80c6833718e42948c77184208ac2ad417780ba02520bac3590e2d05ce000801500ba038c04880ab024620f486e8585184201741b683930c722b8c1b283a5072a14742ad81190442290c9529308815700041ca88890155024600080e302461fb400a805d15c60e54504809102e604fc0828c21074a570c294855b045631da0b9c01501c6024400096110f0a1fb41ca8105027f) (ReplayFast.packedGroup 6 0x1c742fe94d080e30d1c93281a508022492032c00500020d1c032864d00d600a630f8001068e193418a87ed22660aac1ca8129026e267c3e891290052102478d836680d71fb400083470d9e00543e882ab0206282c283836680cb001400093ab000246c400a802f04d21344018c3470062452200ac00123621fb41a386cf050a1f44268914907fa432a002c00500ca005400088e502521c943c08289130e1bd2032c001068e005402cd3ad0e49015619d80d480630ff44d44015800a00041a380150c9a04ec156803104ca12941d18bdb18aa2cfc6368c4502421f5c40482e080630d1c326813702760174156803904f614fc208803080734164392401580020d1c9d5958d0e4a0a1400a83fd229a01740e2802709d60cd40bc8bdb167e31140908fa0805f0d1c1d597431351005600093ab04f600bc01c80150ef2199c41186d1275656341a383cf105220b43e892772196508412c8a45009b07445404039805e1de436886f308761cbc06e402f8ef21b440028001107a14dc01c93990ffe0f343ac879b06020f3c41b802e80730004a4c86d127560a1400283470fa21de436886f3106620d4b20927707522654880811703161b12018c7d315c20fd454081470e561e341928c3f21c2319a009c66b002500be48786c4800b00041ca9133000a00761448724800b00041ca9133068e52643268269009e3cec1b386d1000a2b1417487d0800b00041ca913329320d1c326804f1e7609a41b380050ef214fc1ce842d105220cc41192770cce1b0435d8071144d0056636880906990016134804f086614fa000c001002a00c400e868f09ea00140179679009a01aa017c001000a04cc00a801d0d1e2bc4018967f09b2077c2cc87ef0cb2085c383881d005e00e48978715132a4a9404d823f0a56546c2c1403982660d0c69e894f254a062c02c402f802a00c400e84f500ba00042cc87ef0cb2025413d912f0e2a0a1c0f64005802a00c400e81df09ea1a3c3f780010e6e00bc002954d08de4d82017c031002a000400e967f09b213d4347839500ba041433d869d023500760008031002a00bc3f6801d026608cc026803902e64f6c0b4802305020a1c4cf802b01c60a44531404d82660014b3c824105224a944a740398072000400a801d005e1fb402e804d297201540ce85d7029901560008015003a04cc119802f0fda00c4a9e86cf064e19f43e8404d800200c400a801d005e0d0c046848f02660a444a7809b00ea015200ec02f000200c400a8659009a1c1400e839500ba04140558291091d013601787ed000200c400a8039009a001441f8ab905220194183816501220d6c2398207013209b4122814900ba2ad2048c00505220f1441f87ed0cb202443e787cd129e4a94221824508f2269a048c83f15720c1c0028291078a1fb41af8091094644bc39f856d132e12fa048c7ed01321e7c4bd83e5039901960008015005e0134002803900621fb48de8291078a19ec048846106ae1f4404c879f017225ec032863122cd02e634a862d1239019645f86590c6e0f8c0f5805d00c9026641f88390d2618b48b3897a812300141b187cf129e128c952809b087215b4122852309aa0342017c0010062005432c802f0f861c1404e883d228602440998fa327b6008c14082870b6609ac01584d919be18cc214911481230054018802f00021964382839504aa1c92017c0910e4a000400a813300621964323802f069606ec4f28e0107910256000803106860234392409180620054026883f15721c92035c7c90f9e55349a38ccc809b00e40008031002a01741ca809502b613cc1af40398062000400a844f09ba1dec0c0883f0b72086428781bb00720e5409986030a3209a448987bd132e506a01cc44f0b72060401c867b1e761ef40f7941a8063000400a8659012259fc347901900622354064879508c900c60488015000259fc46a8015000202443478af1006202e4383881d2cfe16643f781330466196407884e3009a44bc2e98b01047e259403583170eb61f34906818b0721013600a800101221a3c5788031017259fc2cc87ef042e04cc32c83431a7a253c39e85e700ea472c0fe804d0a1612fa048c001006202e400a809101ce05cc43787250fda0264140828704d600ac4cf84692da5026600080310172005432c809101ce02f439287ed10de04cc1a187cf0f9a14bc424846908da0a7404c8a7d05ea08b409a40bd8002005401880b9012205cc09986590efa02f40b083430cda1e541a484e12e1a124415e809914f905ce32c8027069606ec0828e01170505860738724817b0a0414380bc81cf000401880b9012204cc18740bd8cb21df4057949e817320fc05c4091817a0244073816100ba38fc1b295e3059d058605e809100ba039c000806305a2053619a8c8902fe2f6c60581210589039e00a80010d2200c2070c4432c89024604886730e4902f600080310266005412184f31cd24c94b708342812302f4000801501be018c04840df8cb206ec03d40918da21de400080150cb200c4099823302d25804035925324ee124448993bd087e141a035c79d0f360342031c3490ba100c600a8001006200740318031003a024400080150cb21064070800501be01ac0d680e70a8238fc6058bf5188a31fc6308c5519120cfc20e868281cf00c400e805c81c70a041438355074d)))) (q (q (ReplayFast.packedGroup 6 0xf3c41e8681079a15bc35e4037802a000400282ab0bae1fb4392400b802a00a402e800b04f600dc002805b00cd01ae00a872480cf05fc01e405b8f0a055a020c3950c2900f66448c4518fe31546309357011100de0028015001600a42eb88290115002e014805d04ca00541ee800127560464155803d000a44cc1ca819107d6002a01ac84d072900a600a8057002a0014000834722664eac1ca8129026e0fc401487250fda405ca484029862a010200ac00500020d1c00a8289051a00a48a681c1122600dc32b877f09b210c401a403780020d1c0028015064e0a341448029229a07044c387d1006e016c41086f1106a18ccab7805d02960372031cc8918aa2cfc6108c77100e154a02dc015051200a402e800500020d1c8a681c1006e0a341428a7901b900de0148015051200040028347229a07044898327107a1a04329863309be53ac09340298002001400a8327068e1de436887d10052195c93d84dd0a1d00a60008015051a0a14002842f0ef20d1c19386d10fa200a401b828902fe01366228c8b167e308463b812109b500de00a8289066a00041468285000a1de41a383270da21f440528373058e146c8d883cf006e0d6c397804d025229e2026d2c70ef200a42178617072e05144eb81ad04ae03f4419883524ee138406880d31f563fe4829906d204240e484b90950106016c1018303239e06c201bc001002a0a341428005068e146c397949905120a3405282850ef20d1c19386d10fa200a4217851b006e0704ad186a103aa013201bc28d050a1de453c40298caa53dc05788272aed0056000913327560e540948137130e5bc400a401b99f633745278cd6802b00049d5801500024eac899839520b20174132800503220fac08c82ab1712331c005cc89100e00a2002c00500020d1c1a1801b00c60a041308037079e002c332809d1f3e16cc03396770ada123a033d4b5079a54c2005c00500020d1c1a1801b00c6019c02e803704f60f3c005811902660504963835b035a3fe4b608a3b02ce1c4420b400b800a00041a383430036018c01b828104c246c4a4c839510de1c943f6800b075606e4015899f08d21c7a005c3cf2cee1ef400580ad037225940c5820080171fb4015899f08d21c8c3cf896501a2002c0fa4067850200041308347272223fc0dc883300560fc4262807280c700dc0008347000a006c1a181ab00af46c4020c4d10e4900de0008005107a006c01b84210826017463f40378002001432f883d00360d1c1a1803704c20a049588f9f00561c943f6813e806f000400296110cbe20f400d834706860c1c5208785006e050409e806122523cec1f8914f225e15140f28835093500de00080410009006e0008347000a0d0c14483cf003622240d586d1079a00dc5d486d10efe499c33286470de63e7c9df882d24ed00de3bf84370ada5d3c8d284d701a1006e0008347000a59a40318057025a01844c3801b0fda023200dc001068e0014b348057025a018c1a181410512019c0d58779003600da033c001068e00141a1805702820a24b08877900ba57dc504806597b6315464581231841015e0008347000a0d0c14480670356015c032964102da4af441984c480cb000400283470686018cb34828900ca019c035803680e31f5c14d8ef8806f12946228bdb18aa322c6368c2118ee00dc0bf83b30fae202485f406b855a00041a3800506860a2403381ab0da21de4031966900ca09ec27781d523022644463892715c2051c379897d082202dc5ad4067800200141a3834305120106a4c80410729019633186c312a100a662a8c6102fe019a009c129026e00aa002c001002600140358071005221543c1835100ba57dc8f0806f00c9023618e87d0805301c40358001068e004c014864c80e31c94035c01300020d1c03887ed011a01aa038c00500e20004009801506b6222434396a5056d01c6002800101b6004c1a3864d002a09a41a08366802b44cc34383948027004c0009499072a001400a885500ba01c2048c79f03b901c63c191e110aa57dc34b803100cb3084ae2817f19162cfc63f8c77006e0ed443c40318166123a00ac7ed00024eac8d88347002a00bc1838a4104d200c43bd86d70f2a1f4446b80b30b45004e0028101002500de6368c610cd631da009c725006e00049d58005068e2224142806500ba452413281a3002605fc62a8b3f18da31844488c768027004c6594065800a1b4403297248027379c6e78dd31b8e375c3b8801280cb001421b83410a0500de0009499072a00143898724800b00041a380050fda0194038808d06a201bc16c864d062a024401b86b1123100de000834700e21934032809105ce0d6c027800510aa01741a8806f0fda023415d96a5028a0adc00083cf2d4a0d1c3f682d9091e243c25a93052a9e19a401b81d30e990246000800500ca0d1c3f6807106a2193418a9133072a04a409b802b133e102438f406f868e01bc0988212811b1e0414486cf025e042429d407180020014032885500ba0d1c9d693ab050e46c4a4c83950fda0234038809110de0254236812700ee31b49d58287068e4eb4477855902f205fc630951118ed025643783950fda182438f871d133e1e843cf815501a201dc25d4091899a0f3c1e680d1091e243c03b88ee811b4eac1438281121a16fc9d58281050e02a442a813880eb) (q (ReplayFast.packedGroup 6 0x1cec0414035804a001404c80410f0602140008035012a001402092b5000200d404583450fe21f4436b933b27de023cb43827b082206b41d2801f18aa16dc03486390a820c241114099800200d4020808b068a4cec002828f008a014c0008095891e12fc1e983d10ad9023e41e88ab07a60f4426690dd09da0a3c02580530d65019e0d68257153e019c816903105ae40ca02acfc1101d010601a8001068a1fc43e8808b0dae3fb40208001068a022c01a8005004a015413d87f10fa21b5cb4388ab00af2b8c01e8057011a007c6448c5507c23112046c2950b6d015e52a822280ab0d149f7933b2d0e46349d88fb30b7e16f4029844d1042207c1478057010a1e849818517097a015407c82f8811700d43924085a4f2021201ec01f0079021645282f8810712a403bc01f019d019e5e58b25179a2a6c2ec8bda80c702fcb064057a9a217841e991310d35010e56995308083007c13b403580020d143f887d10da61b449f680050dde0a3401a82e3005f474406180f3005d00de02e814c806b4a2c1958234805f28c425a402980ba033a012c001079600041a2836304d251040128001068a0d8c176828704d24eb43de96870052243401782970cda095c0d6822f0056045408881d110063f0402384d0805f00041a28059004900a60128001068a1fc43e882bd05a60162012c0010796044c00240158fe20e7a002c0012d0e290a000c001068e00143f78015004a0efc099920d068600a41d581b9079a00bc13093ad0502259c2cd8409008600dc8e5818d09fa024c6c5948d2a6234bc437402f80020d1c0028015004a04cc906802f0356020c1df8057068500a60028015004a00041a3920d077e0d0c09987ef04d200a413082eb12ce009c2cd8041008500a600a8001000a00941a3920d005e59dc1df834304d204cc3f7802903561f2c2cd859d010626143de8045006a01068e58906806b06644b28d0f10dd00be32f824727ad00a61a3920d02661fbc3e8916923b659dc0d586d10f7a241c11f84fd2e2900960028001002a0d1c1df8343072a00941448105146a1c92012c001002a0d1c01283bf068601041ca812d000a58ec3f787d90f96166c4888029035607fc4218724805300142c28014804b00d400a8001000a1fbc020813d057e10941a38061081204b467c4015800a1fbc0008347005e00542cc868f077e018c1d581c1005200940c385e308122372012c8e527560a040124029868e0e54a499133293217b42048206804b1fbc1a380a708ba00aa00ac001068e001401780632e860eac32681c5003200949d6953b002a1574178848e802b000403183bf068e1934a4c8395075600bcba180050fde432c3e883cd2a76005442a80290bce066427e89a101d20362031c02f000a00041a382bf00c6019c4728129002610944ea966f0da61c92033c00100c60d1c943802f057e0c5400287ef077e0e548998289050e10943e88725224a20dc9e6848e80c70104017800127560a1c1a393ad057e00140318a3503e200ac3e5815924b6123a031c001068e0164017404180020104a4c402f800a1fbc000834700ce018c1d5802f0b32070403b81870fb244ca03bc001068e00143f7802f0b321f4403183ab03820efc045805d002a4ec403982b3130d00be00083bf011601741a38063002a0014326802f2b8a57dc9d581250dde4e7402e806480530714013953b0fde00a4042807709f9022e000834700c60f3400287ef0116166427c87d109a201aa045c3470c9a00bc041c6d10249018e00083bf002a020c02e914b04ca5754155806281070c54002808301131b5c3ca8576810700041a3800512060b2403387ef01061f2c2ce8985026e0acc9d58997008a21bc25f84bb08d650d409380f70331020e00080050fde0d1c037c7d100d71b443924067800a1fbc0008347006a0efc1d5839522665264027864d020e275c2c987d8806b00143f78001006a01061df8394806b0d1c8999499009e09a42128f3b0fa21f643688b08802b00143f78001068e1a141e78015006a2394182802907561a148ed883d0fde0b0c15f8037090610244ed870b130900de37e85e2806b00540028001011e361c1a383950f5e0b94899949905020a1c21289d7028a17e49c8855c802b005429a8004802b000400283cf0d0a1fbc1a38015075600a6865953b0bcd00560008005079e0d1c41e83cd011e361c34291db075245a4ab580150052097c4878561024e1b148a68d0f031644ca014c00500020d1c8ed91692ad60014250865d1042361c9cc886e802b0e544888040800b00041df800480170aa455a8c610bf631da002c001068e00140058343037a1964a2583ab229e110c1d3826b0716155c66d882f0eae1adc206400b800a00041a3800b006e0a04143826b002a195c3e1806b13aa20bcabb4015806e0054014805d010609ec033800b006e0a0400a8001006a52640378724806b00d400240838002002c01b8287000a0a041358015068e1a0413389d50e4900de0058015000a000489993ab072a04dc09483cd006e1e0c3e188290e4a267c3a182bf00b749ac17d8097067500de000801505564eac0029133072a04a409b8193001621bc39293ab068e1fb44cf89d505b21d0c15f83ab052609e495d881d2d125342005c02900ba00540028001001600dc02d807387ba0994031405b8cae) (ReplayFast.packedGroup 6 0x54aa028c01b00025a0c001800b002a11fc268944100d20004005801508fe000c26894412d060cd403380012d060cd4258800b002a000c00d84d1107a0f4c8f080210ec61dfc1d280510c16140406b892f11560c942b98ae321ee27fc0c1910b031e054a028c0030002002c1e9801b279e19741e8883d002a11fc26894412d0600a4340825d00020f4c00d865d002a5a0c005800309a211fca2093cf23c21d8c3bf80290d0222c426096a90b0e1c9c3c384b10232088402e854100a218d4289822311b625cc47c83db16ea1e4c6e340518002005400184d12d0601742a0806480830dd4978401b80020d148eb801a804b1b5c04587d080370004b418003001600543f8801b008201445c48057004a017407f40578f021b3c3ee86f880a30004005801508fe0104a20801b2d06000c08c883d07a60f4439d96f315c61aa41d28fed00a2182c280808d121e43dc9148321044209fc17b405180ae3fb43548ae3003e094c0bc86e703b101062688002804b0df42db401b80025a0c001800b002a11fc08c84b1066a5bd48b184d1198e00940d6801a804b11fc8b180408007005400580010fe20d14001804f06b605143d7810b0175000e005801508fe0004b418003004a1c940cf944100d100ce17d809700b100960009683066a000c005801508fe009416880670fe20d1423891e10efe124a012c0030002002c00a87c10fe20d14211912900dd000e000802525e25a0c005801508fe1f043f8834500060144a20806b25be010c01982b9097e21ba035c2f705ea1e0402485aa80a311fc3f8873b2882124c019c7810141000e00092f12d06002c3e087f10efa00cc25682fb061a4b7ca988003007b1b443ee85068067002c3e080010fe249e419c8049158a1b44001c2b9097e000a012c00b2dea0004b4183350962005423f81190fe2009400c810b020e5b2c0198cc700520c14245801b97123e7402e801a806700043f8800b004a01ac08440258e4a00040058015028a0144b41833508fe1f0400b82d100ce0f4c45581c3005100560058001068a050c019803d0d5e009401980150cc21c140008345001600f4357878323c219dc066814302621fc44cf8921053e19e416082ad003e0c2c2db95c5191231fc3c382b0802b00041a2800b007a1abc0198143002a00961ad811e802b0004b418015068a002c01e86af028604c401983830b26267c490829f058203347f68119003e16dc71d8209004a223c1128229155500560008345001600f4357814302620e0c4cf8921053e16d43f880150e3501a63c1926b05f603ac02cc3d10675015693c92df05e900f60198035819a1c92019c00b028600043f88345006600d401e80550f9601641ad857c80b300041a2800b006a1abc01e8059237a01543e586790bb9016601a803d00021fc43ca83b680ab00041a288df2676204201ec001068a002c01a86af0fe200f43e5859310be46f42ee829f0cf20d6c1bd403d806a0004005814302620e0a01ac0330e4900be017928a8067002c09880332dde039445d40338016050c09880010fe20d14019840f0b1d00ce005813100021fc41a280330fa21654489800b026200041a287f100661f442ca8103002e46f4978837504f21772019ca65001500960d092290faa2ed475686b51b35005e4898506801700041e580012d0e005c005878323c2095c1a2836305020a1c0128085231a4eb401a87f1121a06b439280550f9604441bc871f081200aa018c4bb091d005e01e80012d0e009401a800b00b21f2c264801700620174039401780b200f401280350f96002c264801700025a1c002828d2a7a0b8c50e82570fe20d140348115022214e454681d1013e00cc061848505fa007c57440698c8e002a02cc725001600d43e5804d064e00d43e5800b009a0a3401e8059035a00043f8834500d2191c0138115022201b404f80330182030c0318a310f4613b441c881f0b8e0bf403e406d8efe0004379968704ae074421b95af0a72007c54c406980160094b2092bd105a49ec286875c80b3002cb6b80b30882000a01ec00b006a1f2c01280012d0e0d1441e88ab07a6197444b8689007a13241e8976700b201a443583631482023a034c035001620f400083d32d0e197444b8689004a1f2c01e84c907a25d9c01880598efe15bc31d891f13fd00f600088ab001600d401e8889014901363bf86f4807b002c01a80b30132000a005c001068a002c1b1827b275a009401a8059011601a402681ad007901360008345001600d4026805880d300041a2800b06c609ec9d68025006a016404596871156015c026c36305020a1c2cb821280170134012803500b2022c00096870016026c12b81ad000a5634183806903a20f4c0e1406980ba2cfa005c0012d0e01b4005806880b300041a28059009a1c9204ac8f70001013601a804d064e0012026c025006a029c04a809b00025a1c0d6805d0099029e95e840b02d9025601a85970b2a1f2c4898094813700044558035013601b4052c00514821c22036c09b000200d43e583d3107a0094b43865b112e01b405287850a6d029641b876081370004b438035115620f42548025013600a203fc0010fe20d1497c832b00fe08d204dc7ff257902663e5865b0b8602543788536812b0f0437a408b819201b4a4840838f960d141bd8487054901a600f804c8083))) (q (q (ReplayFast.packedGroup 6 0xbc6df88ad02be068c0f4800f23a203cc024805d06c901265718cc7066a0174090807121ee0e8497f8cb2801f017419a812102de2c745608ad11646003c590402f8002000c96c87f1082a0104023881f0cb220840268049004e006c1a29669005e01fa024c0030002003414483c30fe210541a2966900364b6437792f90fa236fc08a83d1009207d493c80a32dc21a7a026c0010006003414287f1068a59a44c389970de5012668585ae808f000c000800d05120a143f883452cd2038401f8115021a1f443768823008e20bc8924047801a00041a287f1000659a41448285007e038408a87d10dde0f0c02092d9036603ec0138415005e15ec0764041801a0a14144800300021fc41a2966925b2197cb0883d30dda1f4408e803f06b61284010c021010500fe0058036803700041e5801a807b03dc25f403b8cca49ec3bd9687003a4b643f8834500764f6c04e80c703f606cc08a825b0fa2291c07a80f707b2004201dc6650ef60c1c063804b105a0312003d2791d9e001a00dc0030002003400d872480731f443ff85a6806f0384063804b070d006e00e92d90fe20d14b348289050a1b441e1801b074e1f44013812d022a458c1e995c10cca05b200ed2d90fe20d1432f961108261df43bc8307003a04f41ad925d0942506200ec3d30cbe20f407094730d021c9c3ce89b2801b00041e58725001a158c00140159c7e517457e829b1cda371c781959c801b1c940009683001a00e4001834506c604f4096811926ca0d743f8801506d2261c2cc804d00ba0d9471f80b4802b0004001834506c604f40968987007200040068003068a4d9496c804d003a017400a401d800600041a29365001a388c01c8cc70fe21f442c38ae32d060d8c08c805d06ca211a00acc77156a181c62a400d801a1c92009c7f10e4e0e9c3a78bb0801b000c32f84a100021fc400196110ef20d141b1812d07a204f48de835d06ea57fc0b18369130e040c37b400380020f2c0008003068a00740068a351436000c00e800d000209bc0ae829f0712004c00a8271051d004e0008345003a000c00693ed080e09f2006c01d0002000c00a800d0026531c140828702521ab2009c015003a00040018013053e00dc52085cc804b1b5c2648024806f00540098001003a0a7c0068345051a146a009c0010fe2000c00e8015001a004c1e1864909a2452c01b40138276175c1c7816a801b005400e800100061fc41a2800d298e0a041448287027604a400980470076054424b403b85fe17fa009c001298e04a414382810fe20d144cf862b00250036000800307a6071c00a801d078600ec872800d026e49743fc80768077005400e800300021fc41a2800d027604dc01a9129020608bc20482da806b0d14019d3ed255500a636780050de5007600e89810029007639280010fe20d140018389001a04dc1a783c304aa005413d82850162006e3bc847a802b000413e8002801b00041a295590005002e4c383a6800b1bbc1f7400380020f2c0058001068a000c0028015003a0a1c006835b0fe2006c5628145007e1ebc3e593a10bf21a3c040401b853e006a00ac00100060014005800d002a468c00ec0010082002a00dc345146a177200ac7f1068a1b3c3068ac50fba0a34b2a400d801600041a289de801700340028001068a006c005835b0f5e566a005c00d00160a1c002800300020d1400e846f002a533434784ce802b000c002801d08de0004005800d05020a1c044801b002a020200ec00b1032003200ac345146a20f486e873b0029006e0018005001a002c1408001068a28d42ee800100060d14002800d00160a241438281146a00543478627091d002e00680050006002c00d830724020034001800500360224a5c830700020f0c0278089039200a200dc001068a003400282dd0005002e00087f1068a18342c892ab0286002a006c01b000a000c247846f204600740008003000a00ccb418a43003602240068035091d0036b4192f10c1e0d141e8800d243a17e4212804905f60bd4410814f2a6213c2019c095000600041a28033299a1a3c978921d224900d6237808080670254000801d000a000c0449683007900760008003000a0d14a6786db146a177404a401b800600041a280050c1a1b3c3f880950fba5952002c01b1302007400d800508fe4d3a00ec01b000600041a294cf04e64d3a00dc051003a1c9400d803508fe00ec02880012d061fc43c0805700a6510401940578f0211fca2080a080a711fca20806a806b00d4028c01b000600043f8834500a20d6c1c2815f0f5e16443ec4051800600ec02980510e49014e439881f021d014601d801b00a200041e1803c80a3000400d8003068a2994a67403d8a9611fc16880288077006c392800300021fc401d803c802b00ac00a81e28037006c392404f872200c61bb918c80370014000800300362b941c8401b800200140018a670a5a005645683d3038d002e029939c800700041e5800b00021fc41a280150006006c027835b158a00fc3d786cf2b360f4c1e880470062123c2b684bc80631f04ba480308037000c00a800b00021fc41a2968300360144150805729c601643c1805a80b300043f8800b002a000c00d8051068a015ca719683006e0004455800b00020f4c9e7801b068a1fc400a800300ae0144a7196830051015e3e086d70846) (ReplayFast.packedGroup 6 0x83412d80c100be03d48a18115296a00ecbda4005800600040068345000a28d400b8009027a118403089d5053e002c533801480170004006829f1cea27042bb4009800a005c00083450786000c0038665001e4b648c68009299a1a3c1bb9124800b001c006800100064b643f88345000a002c096813d08c21ab44ea829f28320d6c73a89c1064646f2005c00100064b641a287f1000a004c00783c3148600341e89427004a007c0a640058006001c000800d068a00140968141027a2754435800b0c8e0a3a005c001001a000c0028141068a04b409e89d5225208bc3f8846107de001c96c835d001649e495380f30a45002e0018007000a04b409e8141001a00041a289d50fe21184005912908120fbc24b400b8efe14ea002c0010786000c0038665001e4b645218005060e00261e98040800b000c00092d9001e001c33283c314860cd400687f1068a10549f6953d050a0b8c0028027022a43440fd95c11a16444c065824f090a0b347aa801f02420ca465f4005aa7a1dfc20a866525b20d140208913000a021c1178520800f001c0048003001604b400c80010006003c0048007001605041a2800d025a04f4b7986ad08c20a0414f82c11fda04641e1801f03e63082005c0010786003400192d90fe2463452180e3050e267c36b8418800f001c00680030016118400080092de60d1451a8061053e0052005c001068a000c0068009000e0f0cb798a3525b2290c1438281005616740af925b10dd001e004800d0002000c3f8834500160a24140800708c200840304007801e000400192d900360024005828705120f0c006918d0052123c00e837507a601d4048881f000e03bc47780f71b1500768c68281050e0a241e192d9068a1e7c3d087952db6007405f91d101dd00761449265050e0344049801d10425234042804311dd0076ae08d8b022a496400e4029800200241408287051200343f88345133e00ac010c17d10dd006e004800b05020a1c00181410cc61b1a005c0010012003400192d90fe20d141ae936506c604b409e846113aa0fbc43585a30702102400583752a8d002e3ca96db00aa125a004c0030012037c005801980060034000834503c25334347813d00624492005c00300024b6400480df001a0d140058019003604f41ad887c8037000400192d9068a1fc40048013001e006400680df078619640058a412e92123c07081b701f6006c580803d04b5006e00080030012003406f800b00360ad4356401b8f2a1e14416949e803300041a280030012003406f8363027a118400c86ac80171fc41a2966927da1b3c0058327003319e44e082b480274d9420a85d680130024009801780020f0c006800325b21fc41a28019025a16740198a42802700040068345001228d4001801300361184030829f002a0a7c1a28a350fe2244c13186791a4a005c8de401b801e00041e1800d068a002451a800300264b648c68a43006e299cba4881f099651cc272817b0036245c02383d106ea03442bb899f009607d407b80208037003400480010786000c96c8a4314ce0d1451a947300265d243d0801b009607d41088975008a0034010c3b9091d006e006800900020f0c00192d91486299c4cf925d002b567c247400980020d140018013001a0024096813d08c227542c3886b0b4600041a287f1081200341178003002604b41f78333023200041e18335001e0d14001801325b206b4711800d0f2a5b6c5718cc700ba0d940908675066e417a004c0010786003c006800325b21fc4521801b003200d408a807b103e00243f8883900c60f4c0518cc2801300048c68375001a1e7c00083450fe20f0c00192d914860c1c3678019023a00d408a807b103e00e46638ae30222161c009800f035a0f4c34d8009298234e42089735003e0d9400a4009804e13ac19a91530af65764004805d0241006e00083c300064b6452183450fe2004c007800d006e207c00d8a412e92168c24792ab0e7e012c00e883900c60f4c12d8170803b4c0c25d401b800600041e192d9148600dc41083450fe2004c014800c802705043319365082a0c1c01b400f80020f2c001800f107a437400684cd00020f441e98237128e39a4487867e801f003c00684cd00020f441e980030036004c183801d039615bc19e40138002000cb08800d068a0d741b1812d027a00844cf80128043000400183d3068a0d8c096800d001e006c26683d128e600768b580d08037584400d801d0f09006eb08834526ca1e141e887f10dae1e5401287d123b61c9c43582ca801f003400196110cbe000496c87f1068a59a420a86cf0f02222408e801b050a1bc401f835b0a3628043c084cd07a20f4c2b3800f0d9e0bfc016401b800658443bc80010fe21e048de8889068a59a400686cf023a0d741b186790256000c00083452c221fc43c0800d0d9e2224b34811d099a0f44007c83d0cfe51cc11b807911cd003600083cb0e4a000c006800125b20084017800324ce000400682890786222433287f1003609ec96c834500920f4c00395c1022a04340dd87d10dde0fdc0f3800e8093191c0174047a4f23b3c0c2402f805e1c92020c1cb2b8100be006800100064b640178021825a0d6c14282890fe20d1453387d90ace0654010402f8002003414483c30082006c0018415068a59a413d92d9008e208431e8659009a)) (q (ReplayFast.packedGroup 2 0xf2c00180070cca003400087f1068a0f0c002809d001204b409e89d5001e008c35c8877001607e4186833b03c20dfa007c12d068a0a040308997045e337a005c09d0cca008c35c887703f20c34a98938d002218c40814009800e000c002809d0f0600041e18665001e4b643f8834514864eb49ed81fb0502) (ReplayFast.packedGroup 0 0x14df0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43709 : (runProg 6 (evenMask 217) (s43709,get4 s43709 0) p43709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h69 h84 h90 h94 h95 h108 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s43709 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3120 u108 108) u122 122),Z7267,(R u1 Z4 1)⟩,⟨(R u7 Z707 7),Z4202,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R (R Z5108 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2252,Z5673,Z2252,Z2252⟩⟩,⟨⟨(R Z192 u84 84),Z3415,(R Z7742 u28 28),(R Z192 u84 84)⟩,⟨(R u90 Z895 90),(R Z4682 u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1817,(R (R Z5183 u20 20) u84 84),Z1817,Z1817⟩,⟨(R u127 Z2430 127),Z5791,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u1 Z392 1),Z3641,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1132 7),Z4869,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1948,Z5427,Z1948,Z1948⟩,⟨(R u52 Z2620 52),(R (R Z6553 u28 28) u108 108),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R Z570 u28 28),Z3829,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u95 Z1385 95),Z5000,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R Z2080 u120 120),Z5545,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z2816 126),Z6898,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u126 Z3207 126),(R (R Z7358 u28 28) u108 108),(R u65 Z26 65)⟩,⟨Z758,(R Z4358 u120 120),Z758,Z758⟩,⟨Z1732,(R (R Z5125 u20 20) u84 84),Z1732,Z1732⟩,⟨Z2320,Z5709,Z2320,Z2320⟩⟩,⟨⟨(R Z295 u69 69),Z3456,(R Z7808 u108 108),(R Z295 u69 69)⟩,⟨Z961,(R (R Z4756 u20 20) u84 84),Z961,Z961⟩,⟨Z1833,(R Z5232 u120 120),Z1833,Z1833⟩,⟨Z2461,Z5819,Z2461,Z2461⟩⟩,⟨⟨Z462,Z3694,Z462,Z462⟩,⟨Z1182,Z4899,Z1182,Z1182⟩,⟨Z1971,Z5452,Z1971,Z1971⟩,⟨(R Z2664 u116 116),(R Z6754 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R Z598 u108 108),Z3873,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1471 u31 31),Z5029,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u121 Z2128 121),(R Z5581 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 Z2869 127),Z6986,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u126 Z3302 126),(R Z7479 u108 108),(R u65 Z62 65)⟩,⟨Z796,Z4482,Z796,Z796⟩,⟨Z1755,(R (R Z5144 u20 20) u84 84),Z1755,Z1755⟩,⟨(R u62 Z2354 62),Z5738,(R u62 Z2354 62),(R u62 Z2354 62)⟩⟩,⟨⟨(R u71 Z321 71),Z3521,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1056,Z4782,Z1056,Z1056⟩,⟨Z1871,Z5259,Z1871,Z1871⟩,⟨(R Z2503 u108 108),(R Z5844 u120 120),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u90 Z485 90),Z3739,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u57 Z1250 57),Z4923,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u7 Z1997 7),Z5479,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2729,(R Z6825 u108 108),Z2729,Z2729⟩⟩,⟨⟨Z644,Z3994,Z644,Z644⟩,⟨(R u95 Z1585 95),(R (R Z5058 u20 20) u84 84),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R Z2187 u122 122),Z5611,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2947 57),(R Z7049 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3352,(R Z7647 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z814 1),Z4590,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R (R Z5163 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u126 Z2391 126),(R Z5765 u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 Z342 7),Z3589,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1100,Z4841,Z1100,Z1100⟩,⟨Z1911,(R Z5289 u120 120),Z1911,Z1911⟩,⟨Z2556,Z6033,Z2556,Z2556⟩⟩,⟨⟨Z540,Z3780,Z540,Z540⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z4976 u120 120),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2047,Z5511,Z2047,Z2047⟩,⟨(R Z2771 u125 125),Z6875,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z677,(R (R Z4122 u20 20) u84 84),Z677,Z677⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5090 u20 20) u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2235,Z5645,Z2235,Z2235⟩,⟨(R u57 Z3032 57),Z7176,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u62 (R u57 Z3130 57) 62),(R Z7274 u108 108),(R u1 Z12 1)⟩,⟨(R u7 Z720 7),Z4222,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z5112 u20 20) u84 84) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2256,Z5685,Z2256,Z2256⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3424,(R (R Z7750 u28 28) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u90 Z908 90),Z4714,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u52 Z1821 52),(R (R Z5188 u20 20) u84 84),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u127 Z2435 127),Z5797,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u65 Z421 65),Z3647,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1145 7),Z4876,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1952,Z5433,Z1952,Z1952⟩,⟨Z2633,Z6713,Z2633,Z2633⟩⟩,⟨⟨Z577,Z3837,Z577,Z577⟩,⟨(R u90 Z1423 90),Z5005,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u57 Z2086 57),Z5557,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2826,Z6906,Z2826,Z2826⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u127 (R u95 Z3244 95) 127),(R Z7388 u108 108),(R u65 Z33 65)⟩,⟨Z774,Z4422,Z774,Z774⟩,⟨Z1739,(R (R Z5130 u20 20) u84 84),Z1739,Z1739⟩,⟨Z2330,Z5717,Z2330,Z2330⟩⟩,⟨⟨(R u7 Z305 7),Z3471,(R Z7843 u108 108),(R u7 Z305 7)⟩,⟨(R Z968 u84 84),(R (R Z4760 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u52 Z1837 52),Z5237,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2475 u64 64),Z5824,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u90 Z469 90),Z3710,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R Z1205 u20 20),(R (R Z4907 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1975,(R Z5461 u120 120),Z1975,Z1975⟩,⟨(R u52 Z2669 52),(R Z6775 u108 108),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z609,Z3877,Z609,Z609⟩,⟨(R u95 Z1487 95),Z5036,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2151,Z5588,Z2151,Z2151⟩,⟨Z2888,(R Z6996 u28 28),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3318,(R (R Z7527 u28 28) u108 108),(R u65 Z66 65)⟩,⟨Z800,(R Z4502 u120 120),Z800,Z800⟩,⟨Z1759,(R (R Z5149 u20 20) u84 84),Z1759,Z1759⟩,⟨(R u62 Z2362 62),Z5743,(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨(R u71 Z329 71),Z3530,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1067,(R Z4810 u120 120),Z1067,Z1067⟩,⟨Z1885,(R Z5265 u120 120),Z1885,Z1885⟩,⟨Z2507,(R Z5850 u120 120),Z2507,Z2507⟩⟩,⟨⟨Z499,Z3754,Z499,Z499⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4927,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u71 Z2013 71),Z5486,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2743,(R Z6841 u28 28),Z2743,Z2743⟩⟩,⟨⟨(R Z650 u69 69),Z4014,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u95 Z1591 95),(R (R Z5062 u20 20) u84 84),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨Z2196,Z5617,Z2196,Z2196⟩,⟨(R u121 Z2957 121),Z7071,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨Z141,Z3359,(R Z7678 u108 108),Z141⟩,⟨(R u65 Z843 65),Z4614,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1794,(R (R Z5168 u20 20) u84 84),Z1794,Z1794⟩,⟨Z2401,Z5770,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z362 71),Z3595,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1105,Z4847,Z1105,Z1105⟩,⟨(R Z1921 u69 69),Z5296,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2585,Z6209,Z2585,Z2585⟩⟩,⟨⟨Z545,Z3800,Z545,Z545⟩,⟨(R (R Z1362 u28 28) u31 31),Z4981,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2055,Z5519,Z2055,Z2055⟩,⟨(R u62 Z2780 62),Z6885,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z682,(R (R Z4142 u20 20) u84 84),Z682,Z682⟩,⟨(R u95 Z1642 95),(R (R Z5094 u20 20) u84 84),(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨(R Z2239 u108 108),Z5653,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u121 Z3046 121),Z7203,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u62 Z3183 62),(R Z7283 u108 108),(R u1 Z16 1)⟩,⟨(R u95 (R u71 Z739 71) 95),(R Z4242 u120 120),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1712,(R (R Z5117 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2260,Z5693,Z2260,Z2260⟩⟩,⟨⟨Z269,Z3430,(R Z7760 u28 28),Z269⟩,⟨Z917,Z4743,Z917,Z917⟩,⟨Z1825,Z5212,Z1825,Z1825⟩,⟨Z2440,Z5803,Z2440,Z2440⟩⟩,⟨⟨(R u65 Z428 65),Z3663,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z4884,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z1959,(R Z5440 u120 120),Z1959,Z1959⟩,⟨Z2656,Z6724,Z2656,Z2656⟩⟩,⟨⟨Z584,Z3859,Z584,Z584⟩,⟨(R u90 Z1436 90),Z5013,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u121 Z2112 121),Z5566,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2850 u63 63),Z6912,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3254 127),(R Z7430 u108 108),(R u1 Z37 1)⟩,⟨Z783,Z4442,Z783,Z783⟩,⟨Z1744,(R (R Z5134 u20 20) u84 84),Z1744,Z1744⟩,⟨Z2339,Z5723,Z2339,Z2339⟩⟩,⟨⟨(R u7 Z310 7),Z3498,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1038,(R (R Z4764 u20 20) u84 84),Z1038,Z1038⟩,⟨Z1851,(R Z5244 u120 120),Z1851,Z1851⟩,⟨Z2482,Z5830,Z2482,Z2482⟩⟩,⟨⟨(R u90 Z476 90),Z3716,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1222,(R (R Z4911 u20 20) u84 84),Z1222,Z1222⟩,⟨(R u7 Z1984 7),Z5466,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u52 Z2677 52),(R Z6789 u108 108),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z625,Z3895,Z625,Z625⟩,⟨(R u62 Z1510 62),Z5042,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2161,Z5596,Z2161,Z2161⟩,⟨(R u57 Z2938 57),Z7017,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3323,(R Z7592 u28 28),(R u65 Z70 65)⟩,⟨Z804,(R Z4542 u120 120),Z804,Z804⟩,⟨Z1763,(R (R Z5153 u20 20) u84 84),Z1763,Z1763⟩,⟨(R u62 Z2368 62),Z5748,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3546,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1074 u69 69),Z4824,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1897,Z5270,Z1897,Z1897⟩,⟨(R u121 Z2538 121),(R Z5857 u120 120),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z517,Z3759,Z517,Z517⟩,⟨(R u121 Z1279 121),(R Z4963 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2021 71),Z5497,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2757,Z6858,Z2757,Z2757⟩⟩,⟨⟨Z654,Z4030,Z654,Z654⟩,⟨(R u127 (R u95 Z1597 95) 127),(R (R Z5066 u20 20) u84 84),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2212,(R Z5629 u120 120),Z2212,Z2212⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7132 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3382,(R Z7708 u108 108),(R Z165 u20 20)⟩,⟨(R u65 Z851 65),(R Z4637 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1802,(R (R Z5173 u20 20) u84 84),Z1802,Z1802⟩,⟨(R Z2422 u63 63),(R Z5776 u120 120),(R Z2422 u63 63),(R Z2422 u63 63)⟩⟩,⟨⟨(R u71 Z366 71),Z3614,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1115,Z4859,Z1115,Z1115⟩,⟨Z1925,Z5301,Z1925,Z1925⟩,⟨Z2605,(R Z6333 u108 108),Z2605,Z2605⟩⟩,⟨⟨Z550,Z3806,Z550,Z550⟩,⟨(R (R Z1366 u28 28) u31 31),Z4986,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2061,Z5526,Z2061,Z2061⟩,⟨(R u62 Z2787 62),Z6889,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z691,(R (R Z4162 u20 20) u84 84),Z691,Z691⟩,⟨Z1652,(R (R Z5098 u20 20) u84 84),Z1652,Z1652⟩,⟨Z2244,Z5659,Z2244,Z2244⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7234 u108 108),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u62 Z3193 62),(R Z7303 u108 108),(R u65 Z21 65)⟩,⟨(R u71 Z746 71),Z4330,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1724,(R (R Z5121 u20 20) u84 84),Z1724,Z1724⟩,⟨Z2310,Z5700,Z2310,Z2310⟩⟩,⟨⟨Z290,Z3445,Z7798,Z290⟩,⟨(R Z940 u20 20),Z4749,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1829,Z5222,Z1829,Z1829⟩,⟨(R u127 Z2446 127),Z5809,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨Z440,Z3689,Z440,Z440⟩,⟨(R u71 Z1171 71),(R Z4891 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1965,Z5446,Z1965,Z1965⟩,⟨(R Z2660 u116 116),Z6741,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z594 u108 108),Z3863,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1455,(R Z5018 u120 120),Z1455,Z1455⟩,⟨(R u121 Z2121 121),(R Z5574 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2864,(R Z6936 u28 28),Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 (R Z3258 u125 125) 127),(R (R Z7449 u28 28) u108 108),(R u1 Z41 1)⟩,⟨Z790,Z4462,Z790,Z790⟩,⟨Z1751,(R (R Z5140 u20 20) u84 84),Z1751,Z1751⟩,⟨(R Z2346 u125 125),Z5730,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z3505,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1049,Z4775,Z1049,Z1049⟩,⟨(R Z1867 u116 116),Z5251,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2495,Z5838,Z2495,Z2495⟩⟩,⟨⟨Z481,Z3733,Z481,Z481⟩,⟨(R Z1232 u120 120),(R (R Z4916 u20 20) u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1992 7),Z5474,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6811,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨Z631,Z3974,Z631,Z631⟩,⟨(R Z1521 u26 26),Z5049,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2180,Z5606,Z2180,Z2180⟩,⟨(R u57 Z2943 57),Z7041,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3337,(R Z7614 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z808,Z4562,Z808,Z808⟩,⟨Z1771,(R (R Z5158 u20 20) u84 84),Z1771,Z1771⟩,⟨(R u126 Z2384 126),(R Z5758 u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 Z337 7),Z3572,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,(R Z4835 u120 120),Z1079,Z1079⟩,⟨Z1902,Z5277,Z1902,Z1902⟩,⟨(R u121 Z2547 121),(R Z5866 u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z523,Z3764,Z523,Z523⟩,⟨(R u90 Z1322 90),Z4969,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2030,(R Z5503 u120 120),Z2030,Z2030⟩,⟨(R Z2766 u125 125),(R Z6865 u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z663,Z4082,Z663,Z663⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z5070 u20 20) u84 84) u120 120),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2230,Z5638,Z2230,Z2230⟩,⟨Z3018,Z7158,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3388,(R Z7719 u108 108),(R Z188 u84 84)⟩,⟨Z859,(R Z4662 u120 120),Z859,Z859⟩,⟨Z1813,(R (R Z5178 u20 20) u84 84),Z1813,Z1813⟩,⟨(R Z2426 u63 63),(R Z5783 u120 120),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 Z370 71),Z3619,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1126 u94 94),Z4864,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1934,(R Z5307 u120 120),Z1934,Z1934⟩,⟨(R Z2611 u122 122),Z6513,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z557,Z3823,Z557,Z557⟩,⟨Z1375,Z4992,Z1375,Z1375⟩,⟨Z2074,Z5536,Z2074,Z2074⟩,⟨(R u126 Z2803 126),Z6894,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4177 u20 20) u84 84) u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1666 1),(R (R Z5103 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2248,Z5665,Z2248,Z2248⟩,⟨Z3071,(R (R Z7253 u28 28) u108 108),Z3071,Z3071⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z7268 u108 108),(R u1 Z5 1)⟩,⟨(R u7 Z710 7),Z4206,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R (R Z5109 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2253,(R Z5677 u120 120),Z2253,Z2253⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3417,(R Z7743 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z897,(R Z4698 u120 120),Z897,Z897⟩,⟨Z1818,(R (R (R Z5184 u20 20) u84 84) u120 120),Z1818,Z1818⟩,⟨Z2432,(R Z5793 u120 120),Z2432,Z2432⟩⟩,⟨⟨(R u1 Z398 1),Z3642,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),Z4870,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1949,(R Z5428 u120 120),Z1949,Z1949⟩,⟨(R u52 Z2623 52),(R Z6673 u108 108),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z573,Z3830,Z573,Z573⟩,⟨(R u95 Z1386 95),Z5002,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R Z2081 u120 120),(R Z5548 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z2818 126),Z6900,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7370,(R u65 Z27 65)⟩,⟨Z768,Z4362,Z768,Z768⟩,⟨Z1734,(R (R Z5127 u20 20) u84 84),Z1734,Z1734⟩,⟨Z2321,Z5710,Z2321,Z2321⟩⟩,⟨⟨(R Z296 u69 69),Z3458,(R Z7823 u108 108),(R Z296 u69 69)⟩,⟨(R Z964 u84 84),(R (R Z4757 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u52 Z1834 52),Z5233,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2463,(R Z5820 u120 120),Z2463,Z2463⟩⟩,⟨⟨(R Z464 u26 26),Z3696,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1196,(R Z4901 u120 120),Z1196,Z1196⟩,⟨Z1972,Z5454,Z1972,Z1972⟩,⟨Z2665,Z6757,Z2665,Z2665⟩⟩,⟨⟨Z599,Z3874,Z599,Z599⟩,⟨Z1472,Z5030,Z1472,Z1472⟩,⟨Z2131,Z5582,Z2131,Z2131⟩,⟨(R Z2874 u120 120),(R Z6988 u108 108),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u126 Z3303 126),(R Z7483 u108 108),(R u65 Z63 65)⟩,⟨Z797,Z4486,Z797,Z797⟩,⟨Z1756,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1756,Z1756⟩,⟨(R u62 Z2356 62),Z5739,(R u62 Z2356 62),(R u62 Z2356 62)⟩⟩,⟨⟨(R u71 Z322 71),Z3524,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1058,Z4803,Z1058,Z1058⟩,⟨Z1874,Z5260,Z1874,Z1874⟩,⟨Z2504,Z5845,Z2504,Z2504⟩⟩,⟨⟨(R u90 Z486 90),Z3741,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u57 Z1251 57),Z4924,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u71 Z2007 71),Z5481,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2735,Z6832,Z2735,Z2735⟩⟩,⟨⟨(R Z646 u69 69),Z4002,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u127 (R u95 Z1586 95) 127),(R (R Z5059 u20 20) u84 84),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R (R Z2188 u108 108) u122 122),Z5613,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u57 Z2948 57),Z7052,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3353,(R (R Z7648 u28 28) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z817 1),Z4594,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,(R (R Z5165 u20 20) u84 84),Z1790,Z1790⟩,⟨(R u126 Z2393 126),Z5766,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 Z343 7),Z3591,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1101,Z4842,Z1101,Z1101⟩,⟨Z1914,Z5290,Z1914,Z1914⟩,⟨Z2560,Z6041,Z2560,Z2560⟩⟩,⟨⟨Z541,Z3782,Z541,Z541⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z4977,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2052,Z5512,Z2052,Z2052⟩,⟨Z2772,(R Z6878 u108 108),Z2772,Z2772⟩⟩,⟨⟨Z678,(R (R Z4130 u20 20) u84 84),Z678,Z678⟩,⟨(R u95 Z1637 95),(R (R Z5091 u20 20) u84 84),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R Z2236 u108 108),(R Z5647 u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u57 Z3033 57),Z7191,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u62 (R u57 Z3131 57) 62),Z7275,(R u1 Z13 1)⟩,⟨(R u7 Z723 7),Z4226,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),(R (R Z5113 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2257,Z5689,Z2257,Z2257⟩⟩,⟨⟨Z247,Z3425,(R Z7754 u28 28),Z247⟩,⟨Z909,(R Z4722 u120 120),Z909,Z909⟩,⟨Z1822,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1822,Z1822⟩,⟨(R u127 Z2437 127),(R Z5799 u120 120),(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u65 Z422 65),Z3649,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),Z4877,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1954,Z5434,Z1954,Z1954⟩,⟨Z2651,Z6717,Z2651,Z2651⟩⟩,⟨⟨Z578,Z3840,Z578,Z578⟩,⟨Z1426,Z5006,Z1426,Z1426⟩,⟨(R u57 Z2089 57),Z5562,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2847 u63 63),Z6909,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u127 Z3245 127),(R Z7392 u108 108),(R (R u65 Z34 65) u69 69)⟩,⟨Z777,Z4430,Z777,Z777⟩,⟨Z1740,(R (R Z5131 u20 20) u84 84),Z1740,Z1740⟩,⟨Z2332,Z5718,Z2332,Z2332⟩⟩,⟨⟨(R u7 Z306 7),Z3472,(R Z7845 u108 108),(R u7 Z306 7)⟩,⟨Z969,(R (R Z4761 u20 20) u84 84),Z969,Z969⟩,⟨(R u52 Z1838 52),Z5238,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R Z2477 u64 64),(R Z5825 u120 120),(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z470,Z3712,Z470,Z470⟩,⟨(R Z1207 u20 20),(R (R Z4908 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1976,Z5462,Z1976,Z1976⟩,⟨(R u52 Z2671 52),Z6782,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z620,Z3878,Z620,Z620⟩,⟨(R (R Z1498 u94 94) u125 125),Z5037,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2157,Z5590,Z2157,Z2157⟩,⟨(R u52 Z2891 52),(R (R Z6997 u28 28) u108 108),(R u52 Z2891 52),(R u52 Z2891 52)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3319,(R Z7542 u108 108),(R u65 Z67 65)⟩,⟨Z801,(R Z4503 u120 120),Z801,Z801⟩,⟨Z1760,(R (R Z5150 u20 20) u84 84),Z1760,Z1760⟩,⟨(R u62 Z2364 62),(R Z5744 u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨(R u71 Z330 71),Z3531,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1070 u69 69),Z4811,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1893,Z5266,Z1893,Z1893⟩,⟨(R u57 Z2512 57),Z5853,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z503,Z3756,Z503,Z503⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4934 u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u71 Z2016 71),(R Z5491 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2744,(R Z6843 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R Z651 u69 69),Z4018,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u127 (R u95 Z1592 95) 127),(R (R Z5063 u20 20) u84 84),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2198,Z5621,Z2198,Z2198⟩,⟨(R u121 Z2961 121),(R Z7072 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3372,(R Z7692 u28 28),(R Z162 u20 20)⟩,⟨(R u65 Z845 65),Z4622,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1796,(R (R (R Z5169 u20 20) u84 84) u120 120),Z1796,Z1796⟩,⟨Z2402,(R Z5771 u120 120),Z2402,Z2402⟩⟩,⟨⟨(R u71 Z363 71),Z3596,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1108,Z4849,Z1108,Z1108⟩,⟨(R Z1922 u69 69),Z5298,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2592,(R Z6217 u108 108),Z2592,Z2592⟩⟩,⟨⟨Z546,Z3801,Z546,Z546⟩,⟨(R (R Z1363 u28 28) u31 31),Z4982,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2056,Z5521,Z2056,Z2056⟩,⟨(R u62 Z2781 62),Z6886,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z683,(R (R Z4150 u20 20) u84 84),Z683,Z683⟩,⟨Z1649,(R (R Z5095 u20 20) u84 84),Z1649,Z1649⟩,⟨(R Z2240 u108 108),Z5655,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u121 Z3047 121),Z7204,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u62 Z3190 62),(R Z7287 u108 108),(R u1 Z17 1)⟩,⟨(R u71 Z740 71),(R Z4243 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1717,(R (R Z5118 u20 20) u84 84),Z1717,Z1717⟩,⟨Z2261,(R Z5695 u120 120),Z2261,Z2261⟩⟩,⟨⟨Z287,Z3437,(R Z7762 u28 28),Z287⟩,⟨Z928,Z4745,Z928,Z928⟩,⟨(R u52 Z1826 52),Z5214,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u127 Z2441 127),(R Z5804 u120 120),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u65 Z430 65),Z3670,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1165 71),(R Z4886 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1961,Z5441,Z1961,Z1961⟩,⟨Z2657,(R Z6727 u108 108),Z2657,Z2657⟩⟩,⟨⟨Z586,Z3860,Z586,Z586⟩,⟨Z1439,Z5014,Z1439,Z1439⟩,⟨(R u121 Z2115 121),(R Z5569 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2851 u63 63),(R Z6913 u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 (R u95 Z3255 95) 127),(R Z7440 u108 108),(R u1 Z38 1)⟩,⟨Z785,Z4450,Z785,Z785⟩,⟨Z1746,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1746,Z1746⟩,⟨(R Z2342 u125 125),Z5725,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u7 Z312 7),Z3500,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1041,(R (R (R Z4765 u20 20) u84 84) u120 120),Z1041,Z1041⟩,⟨Z1857,Z5245,Z1857,Z1857⟩,⟨Z2488,(R Z5832 u120 120),Z2488,Z2488⟩⟩,⟨⟨(R u90 Z478 90),Z3718,(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R Z1229 u84 84),(R (R Z4913 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1986 7),(R Z5470 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u52 Z2678 52),Z6794,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z626,(R (R Z3903 u20 20) u84 84),Z626,Z626⟩,⟨(R u62 Z1515 62),(R Z5044 u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2162,Z5598,Z2162,Z2162⟩,⟨(R u57 Z2939 57),(R Z7018 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3326,(R (R Z7593 u28 28) u108 108),(R u65 Z71 65)⟩,⟨Z805,Z4546,Z805,Z805⟩,⟨Z1764,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1764,Z1764⟩,⟨(R u126 Z2377 126),(R Z5750 u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z334,Z3547,Z334,Z334⟩,⟨(R Z1075 u69 69),Z4828,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1898,Z5273,Z1898,Z1898⟩,⟨(R u121 Z2541 121),Z5858,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z519,Z3760,Z519,Z519⟩,⟨(R u121 Z1280 121),Z4966,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2022 71),Z5499,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2758,(R Z6859 u108 108),Z2758,Z2758⟩⟩,⟨⟨Z655,(R Z4038 u120 120),Z655,Z655⟩,⟨(R u127 (R u95 Z1598 95) 127),(R (R Z5067 u20 20) u84 84),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2213,Z5630,Z2213,Z2213⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7133 u28 28) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3384,Z7713,(R Z166 u20 20)⟩,⟨(R u65 Z853 65),(R Z4638 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1803,(R (R Z5174 u20 20) u84 84),Z1803,Z1803⟩,⟨Z2423,Z5777,Z2423,Z2423⟩⟩,⟨⟨(R u71 Z367 71),Z3615,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1121,Z4860,Z1121,Z1121⟩,⟨Z1928,Z5303,Z1928,Z1928⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6335 u108 108),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨Z551,Z3809,Z551,Z551⟩,⟨Z1370,(R Z4988 u120 120),Z1370,Z1370⟩,⟨Z2067,(R Z5529 u120 120),Z2067,Z2067⟩,⟨(R u62 Z2789 62),Z6890,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z693,(R (R Z4166 u20 20) u84 84),Z693,Z693⟩,⟨(R Z1658 u94 94),(R (R (R Z5099 u20 20) u84 84) u120 120),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2245,(R Z5660 u120 120),Z2245,Z2245⟩,⟨(R u121 Z3058 121),(R Z7238 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u62 Z3194 62) u64 64),Z7332,(R u65 Z22 65)⟩,⟨(R u95 (R u71 Z748 71) 95),Z4334,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1726,(R (R Z5122 u20 20) u84 84),Z1726,Z1726⟩,⟨Z2316,(R Z5702 u120 120),Z2316,Z2316⟩⟩,⟨⟨Z291,Z3446,(R Z7799 u108 108),Z291⟩,⟨(R Z942 u20 20),(R (R Z4751 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u52 Z1830 52),Z5223,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2449,(R Z5811 u120 120),Z2449,Z2449⟩⟩,⟨⟨Z453,Z3690,Z453,Z453⟩,⟨(R u95 (R u71 Z1172 71) 95),Z4892,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z1966,Z5447,Z1966,Z1966⟩,⟨(R Z2661 u116 116),Z6743,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z595 u108 108),Z3864,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1464,Z5019,Z1464,Z1464⟩,⟨(R u121 Z2123 121),Z5575,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 Z2865 127),(R Z6942 u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 (R u126 Z3291 126) 127),(R Z7464 u108 108),(R u1 Z43 1)⟩,⟨Z791,Z4470,Z791,Z791⟩,⟨Z1752,(R (R Z5141 u20 20) u84 84),Z1752,Z1752⟩,⟨(R Z2347 u125 125),Z5732,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z3506,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1051,Z4777,Z1051,Z1051⟩,⟨(R (R Z1868 u108 108) u116 116),Z5254,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2500,Z5839,Z2500,Z2500⟩⟩,⟨⟨(R u90 Z482 90),Z3735,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z4917 u20 20) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u7 Z1993 7),Z5476,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u52 (R Z2690 u20 20) 52),(R Z6814 u108 108),(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩⟩,⟨⟨Z632,(R (R Z3978 u20 20) u84 84),Z632,Z632⟩,⟨(R u95 Z1581 95),(R Z5051 u120 120),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R (R Z2183 u108 108) u122 122),Z5608,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u57 Z2944 57),Z7042,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3339,(R Z7627 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z809,Z4566,Z809,Z809⟩,⟨Z1773,(R (R Z5159 u20 20) u84 84),Z1773,Z1773⟩,⟨(R u126 Z2386 126),Z5759,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 Z339 7),Z3574,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1082,Z4836,Z1082,Z1082⟩,⟨Z1903,(R Z5282 u120 120),Z1903,Z1903⟩,⟨(R u121 Z2548 121),(R Z5869 u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z526,Z3775,Z526,Z526⟩,⟨(R u90 Z1328 90),Z4970,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2041,Z5504,Z2041,Z2041⟩,⟨(R Z2767 u125 125),Z6866,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z664,Z4086,Z664,Z664⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z5071 u20 20) u84 84),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2232,(R Z5640 u120 120),Z2232,Z2232⟩,⟨(R u57 Z3020 57),(R Z7159 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨Z189,Z3390,(R Z7723 u108 108),Z189⟩,⟨Z864,Z4666,Z864,Z864⟩,⟨Z1814,(R (R Z5179 u20 20) u84 84),Z1814,Z1814⟩,⟨(R Z2427 u63 63),Z5784,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z386,Z3620,Z386,Z386⟩,⟨(R Z1127 u94 94),(R Z4865 u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1936,Z5308,Z1936,Z1936⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6519 u108 108),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨Z561,Z3824,Z561,Z561⟩,⟨(R u95 Z1378 95),Z4994,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R Z2077 u120 120),(R Z5539 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z2806 126),Z6895,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4178 u20 20) u84 84) u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1672 1),(R (R Z5105 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2249,Z5668,Z2249,Z2249⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7256 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3123 u108 108) u116 116) u122 122),Z7272,(R u1 Z6 1)⟩,⟨(R u7 Z714 7),Z4214,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R (R Z5110 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2254,Z5678,Z2254,Z2254⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3420,(R (R Z7744 u28 28) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u90 Z899 90),Z4702,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1819,(R (R Z5185 u20 20) u84 84),Z1819,Z1819⟩,⟨(R u127 Z2433 127),Z5794,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u65 Z415 65),Z3644,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1139 7),(R Z4873 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1950,Z5429,Z1950,Z1950⟩,⟨Z2629,(R Z6675 u108 108),Z2629,Z2629⟩⟩,⟨⟨Z574,Z3833,Z574,Z574⟩,⟨Z1391,Z5003,Z1391,Z1391⟩,⟨(R Z2082 u120 120),Z5549,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z2821 u120 120),Z6903,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3242 127),Z7378,(R u65 Z31 65)⟩,⟨Z770,Z4386,Z770,Z770⟩,⟨Z1735,(R (R Z5128 u20 20) u84 84),Z1735,Z1735⟩,⟨Z2323,(R Z5714 u120 120),Z2323,Z2323⟩⟩,⟨⟨(R Z298 u69 69),Z3469,(R Z7827 u108 108),(R Z298 u69 69)⟩,⟨(R Z966 u84 84),(R (R Z4758 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u52 Z1835 52),Z5235,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2465,Z5821,Z2465,Z2465⟩⟩,⟨⟨(R Z466 u26 26),Z3707,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1197,(R (R Z4904 u20 20) u84 84),Z1197,Z1197⟩,⟨Z1973,Z5456,Z1973,Z1973⟩,⟨(R u52 Z2667 52),(R Z6760 u108 108),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z602,Z3875,Z602,Z602⟩,⟨(R u95 Z1484 95),(R Z5033 u120 120),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2136,(R Z5584 u120 120),Z2136,Z2136⟩,⟨(R u52 Z2884 52),(R Z6993 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u126 Z3306 126),(R Z7508 u108 108),(R u65 Z64 65)⟩,⟨Z798,Z4490,Z798,Z798⟩,⟨Z1757,(R (R Z5146 u20 20) u84 84),Z1757,Z1757⟩,⟨(R u62 Z2358 62),(R Z5740 u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩⟩,⟨⟨(R u71 Z327 71),Z3527,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1062,Z4804,Z1062,Z1062⟩,⟨Z1877,Z5262,Z1877,Z1877⟩,⟨(R Z2505 u108 108),(R Z5847 u120 120),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z488,Z3750,Z488,Z488⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4925,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u71 Z2010 71),Z5484,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2740,(R Z6835 u108 108),Z2740,Z2740⟩⟩,⟨⟨(R Z647 u69 69),Z4006,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u127 (R u95 Z1588 95) 127),(R (R Z5060 u20 20) u84 84),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2189,(R Z5614 u120 120),Z2189,Z2189⟩,⟨(R u121 Z2955 121),(R Z7058 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3355,(R Z7663 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z823 1),Z4598,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,(R (R Z5166 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u126 Z2394 126),Z5768,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 Z344 7),Z3593,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1102,Z4844,Z1102,Z1102⟩,⟨(R Z1919 u69 69),Z5294,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u52 Z2572 52),Z6043,(R u52 Z2572 52),(R u52 Z2572 52)⟩⟩,⟨⟨Z543,Z3795,Z543,Z543⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z4979,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2053,Z5515,Z2053,Z2053⟩,⟨(R u62 Z2774 62),(R Z6880 u108 108),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z679,(R (R Z4134 u20 20) u84 84),Z679,Z679⟩,⟨(R u95 Z1638 95),(R (R Z5092 u20 20) u84 84),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R Z2237 u108 108),Z5648,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u57 Z3034 57),(R Z7192 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u62 Z3181 62),Z7278,(R u1 Z14 1)⟩,⟨(R u71 Z733 71),Z4238,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),(R (R Z5115 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2258,(R Z5690 u120 120),Z2258,Z2258⟩⟩,⟨⟨Z267,Z3427,(R (R Z7755 u28 28) u108 108),Z267⟩,⟨(R u90 Z910 90),(R (R Z4733 u20 20) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1823,Z5209,Z1823,Z1823⟩,⟨Z2438,Z5800,Z2438,Z2438⟩⟩,⟨⟨(R u65 Z424 65),Z3651,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1158 71),(R Z4880 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1955,Z5435,Z1955,Z1955⟩,⟨Z2652,Z6719,Z2652,Z2652⟩⟩,⟨⟨Z580,Z3854,Z580,Z580⟩,⟨(R u90 Z1432 90),(R Z5009 u120 120),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u57 Z2095 57),(R Z5563 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2848,Z6910,Z2848,Z2848⟩⟩⟩,⟨⟨⟨Z35,(R u127 (R u95 Z3246 95) 127),(R Z7407 u108 108),Z35⟩,⟨Z779,Z4434,Z779,Z779⟩,⟨Z1741,(R (R Z5132 u20 20) u84 84),Z1741,Z1741⟩,⟨Z2334,Z5720,Z2334,Z2334⟩⟩,⟨⟨(R u7 Z308 7),Z3489,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1023,(R (R Z4762 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1845,Z5241,Z1845,Z1845⟩,⟨(R Z2478 u64 64),Z5826,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u90 Z472 90),Z3713,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1208 u20 20),(R (R Z4909 u20 20) u84 84),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z1977,Z5464,Z1977,Z1977⟩,⟨(R u52 Z2672 52),(R Z6783 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z621,Z3879,Z621,Z621⟩,⟨(R u62 Z1504 62),(R Z5039 u120 120),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2159,Z5591,Z2159,Z2159⟩,⟨(R u52 Z2897 52),Z7009,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3321,Z7547,(R u65 Z68 65)⟩,⟨Z802,Z4506,Z802,Z802⟩,⟨Z1761,(R (R Z5151 u20 20) u84 84),Z1761,Z1761⟩,⟨(R u62 Z2365 62),Z5745,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨(R u71 Z331 71),Z3534,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1072 u69 69),Z4814,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1894,Z5268,Z1894,Z1894⟩,⟨(R u57 Z2518 57),(R Z5854 u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z514,Z3757,Z514,Z514⟩,⟨(R u121 Z1276 121),Z4935,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2018 71),Z5492,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2748,(R (R Z6844 u28 28) u108 108),Z2748,Z2748⟩⟩,⟨⟨Z652,Z4022,Z652,Z652⟩,⟨(R u127 (R u95 Z1594 95) 127),(R (R Z5064 u20 20) u84 84),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨Z2200,(R Z5622 u120 120),Z2200,Z2200⟩,⟨(R u121 Z2962 121),(R Z7078 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨Z163,Z3373,(R (R Z7693 u28 28) u108 108),Z163⟩,⟨(R u65 Z847 65),Z4626,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1797,(R (R Z5170 u20 20) u84 84),Z1797,Z1797⟩,⟨Z2403,Z5772,Z2403,Z2403⟩⟩,⟨⟨(R u71 Z364 71),Z3603,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1109,(R Z4856 u120 120),Z1109,Z1109⟩,⟨(R Z1923 u69 69),Z5299,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2593,(R Z6219 u108 108),Z2593,Z2593⟩⟩,⟨⟨Z547,Z3803,Z547,Z547⟩,⟨(R (R Z1364 u28 28) u31 31),Z4983,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2057,Z5522,Z2057,Z2057⟩,⟨(R u62 Z2783 62),Z6887,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z687,(R (R Z4154 u20 20) u84 84),Z687,Z687⟩,⟨Z1650,(R (R Z5096 u20 20) u84 84),Z1650,Z1650⟩,⟨Z2241,Z5656,Z2241,Z2241⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7220,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u62 Z3191 62),(R Z7289 u108 108),(R u1 Z18 1)⟩,⟨(R u71 Z742 71),Z4246,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1720,(R (R Z5119 u20 20) u84 84),Z1720,Z1720⟩,⟨Z2262,Z5696,Z2262,Z2262⟩⟩,⟨⟨Z288,Z3439,(R (R Z7763 u28 28) u108 108),Z288⟩,⟨Z935,Z4746,Z935,Z935⟩,⟨Z1827,(R Z5219 u120 120),Z1827,Z1827⟩,⟨(R u127 Z2443 127),Z5805,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u65 Z431 65),Z3675,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1167 71),Z4887,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1962,Z5443,Z1962,Z1962⟩,⟨Z2658,Z6737,Z2658,Z2658⟩⟩,⟨⟨Z589,Z3861,Z589,Z589⟩,⟨(R Z1445 u84 84),Z5015,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u121 Z2117 121),Z5570,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 Z2862 127),(R Z6922 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 (R u95 Z3256 95) 127),(R Z7446 u28 28),(R u1 Z39 1)⟩,⟨Z787,Z4454,Z787,Z787⟩,⟨Z1749,(R (R Z5136 u20 20) u84 84),Z1749,Z1749⟩,⟨(R Z2344 u125 125),Z5728,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z3501,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1044,(R (R Z4766 u20 20) u84 84),Z1044,Z1044⟩,⟨(R (R Z1865 u108 108) u116 116),Z5247,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2489,Z5833,Z2489,Z2489⟩⟩,⟨⟨Z479,Z3719,Z479,Z479⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z4914 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u7 Z1987 7),Z5471,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u52 Z2680 52),Z6795,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z628,Z3939,Z628,Z628⟩,⟨(R u62 Z1516 62),Z5045,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2169,Z5600,Z2169,Z2169⟩,⟨(R u57 Z2940 57),Z7019,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨Z87,Z3328,(R Z7608 u108 108),Z87⟩,⟨Z806,Z4554,Z806,Z806⟩,⟨Z1765,(R (R Z5155 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u126 Z2380 126),Z5754,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 Z335 7),Z3550,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,Z4829,Z1076,Z1076⟩,⟨Z1899,(R Z5274 u120 120),Z1899,Z1899⟩,⟨(R u121 Z2542 121),(R Z5860 u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z520,Z3762,Z520,Z520⟩,⟨(R u90 Z1316 90),Z4967,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u71 Z2023 71),(R Z5500 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2761,Z6863,Z2761,Z2761⟩⟩,⟨⟨Z657,Z4042,Z657,Z657⟩,⟨(R u95 Z1600 95),(R (R Z5068 u20 20) u84 84),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2226,(R Z5635 u120 120),Z2226,Z2226⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7153,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨Z182,Z3385,(R Z7714 u108 108),Z182⟩,⟨(R u65 Z854 65),(R Z4639 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,(R (R (R Z5175 u20 20) u84 84) u120 120),Z1805,Z1805⟩,⟨(R Z2424 u63 63),(R Z5780 u120 120),(R Z2424 u63 63),(R Z2424 u63 63)⟩⟩,⟨⟨(R u71 Z368 71),Z3616,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1123 u94 94),Z4861,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1930,(R Z5304 u120 120),Z1930,Z1930⟩,⟨(R (R Z2608 u116 116) u122 122),Z6345,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨Z553,Z3818,Z553,Z553⟩,⟨(R u95 Z1372 95),Z4989,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2069,Z5530,Z2069,Z2069⟩,⟨(R u62 Z2790 62),(R Z6891 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4170 u20 20) u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1659,(R (R Z5100 u20 20) u84 84),Z1659,Z1659⟩,⟨Z2246,Z5661,Z2246,Z2246⟩,⟨(R u121 Z3059 121),(R Z7244 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z3201 126),(R Z7349 u108 108),(R u65 Z23 65)⟩,⟨(R u71 Z749 71),Z4338,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1729,(R (R Z5123 u20 20) u84 84),Z1729,Z1729⟩,⟨Z2318,Z5703,Z2318,Z2318⟩⟩,⟨⟨Z293,Z3449,Z7800,Z293⟩,⟨Z943,(R (R Z4753 u20 20) u84 84),Z943,Z943⟩,⟨Z1831,Z5228,Z1831,Z1831⟩,⟨Z2454,Z5812,Z2454,Z2454⟩⟩,⟨⟨Z458,Z3691,Z458,Z458⟩,⟨(R u71 Z1174 71),Z4896,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1968,Z5450,Z1968,Z1968⟩,⟨(R Z2662 u116 116),(R Z6744 u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z596 u108 108),Z3866,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1469 u31 31),(R Z5026 u120 120),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u121 Z2125 121),(R Z5578 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 Z2866 127),(R Z6955 u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 (R u126 Z3293 126) 127),(R Z7470 u108 108),(R u1 Z44 1)⟩,⟨Z794,Z4474,Z794,Z794⟩,⟨Z1753,(R (R Z5142 u20 20) u84 84),Z1753,Z1753⟩,⟨Z2348,(R Z5735 u120 120),Z2348,Z2348⟩⟩,⟨⟨(R u71 Z319 71),Z3517,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1053,Z4780,Z1053,Z1053⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5255 u120 120),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2501 u108 108),(R Z5840 u120 120),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u90 Z483 90),Z3737,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z4918 u20 20) u84 84) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u7 Z1995 7),Z5477,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6818,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨Z635,Z3982,Z635,Z635⟩,⟨(R u95 Z1582 95),Z5052,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R (R Z2185 u108 108) u122 122),Z5609,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u57 Z2945 57),(R Z7043 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3341,Z7636,(R u7 (R u1 Z100 1) 7)⟩,⟨Z810,(R Z4578 u120 120),Z810,Z810⟩,⟨Z1787,(R (R Z5160 u20 20) u84 84),Z1787,Z1787⟩,⟨(R u126 Z2388 126),Z5761,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 Z340 7),Z3575,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1088,Z4839,Z1088,Z1088⟩,⟨Z1905,Z5283,Z1905,Z1905⟩,⟨(R u121 Z2550 121),Z6029,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z529,Z3776,Z529,Z529⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z4972,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2042,(R Z5506 u120 120),Z2042,Z2042⟩,⟨(R Z2769 u125 125),(R Z6870 u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z675,(R Z4110 u120 120),Z675,Z675⟩,⟨(R (R Z1630 u31 31) u64 64),(R (R Z5088 u20 20) u84 84),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨Z2233,Z5641,Z2233,Z2233⟩,⟨(R u57 Z3021 57),(R Z7163 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3412,(R Z7727 u108 108),(R Z190 u84 84)⟩,⟨(R (R Z885 u20 20) u26 26),Z4667,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1815,(R (R (R Z5180 u20 20) u84 84) u120 120),Z1815,Z1815⟩,⟨Z2428,(R Z5786 u120 120),Z2428,Z2428⟩⟩,⟨⟨Z387,Z3633,Z387,Z387⟩,⟨(R Z1128 u94 94),Z4866,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1937,(R Z5310 u120 120),Z1937,Z1937⟩,⟨Z2613,(R Z6549 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z564,Z3825,Z564,Z564⟩,⟨(R u95 Z1379 95),Z4995,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2078,Z5540,Z2078,Z2078⟩,⟨(R u126 Z2807 126),Z6896,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4182 u20 20) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1689 65),(R (R Z5106 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2250,Z5670,Z2250,Z2250⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),Z7265,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u62 (R u57 Z3129 57) 62),Z7273,(R u1 Z7 1)⟩,⟨(R u7 Z716 7),Z4218,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R (R Z5111 u20 20) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2255,(R Z5684 u120 120),Z2255,Z2255⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3422,(R Z7749 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u90 Z907 90),(R Z4710 u120 120),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1820,(R (R (R Z5187 u20 20) u84 84) u120 120),Z1820,Z1820⟩,⟨Z2434,Z5796,Z2434,Z2434⟩⟩,⟨⟨(R u65 Z418 65),Z3645,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),Z4874,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1951,Z5432,Z1951,Z1951⟩,⟨Z2632,(R Z6699 u108 108),Z2632,Z2632⟩⟩,⟨⟨Z575,Z3835,Z575,Z575⟩,⟨(R u90 Z1421 90),Z5004,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2083,(R Z5556 u120 120),Z2083,Z2083⟩,⟨Z2825,Z6905,Z2825,Z2825⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3243 127),(R Z7379 u108 108),(R u65 Z32 65)⟩,⟨Z771,(R Z4410 u120 120),Z771,Z771⟩,⟨Z1736,(R (R Z5129 u20 20) u84 84),Z1736,Z1736⟩,⟨Z2325,Z5715,Z2325,Z2325⟩⟩,⟨⟨(R u7 Z304 7),Z3470,(R Z7837 u108 108),(R u7 Z304 7)⟩,⟨(R Z967 u84 84),(R (R Z4759 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1836,Z5236,Z1836,Z1836⟩,⟨Z2472,Z5823,Z2472,Z2472⟩⟩,⟨⟨Z467,Z3708,Z467,Z467⟩,⟨(R Z1203 u20 20),(R (R Z4906 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1974,Z5457,Z1974,Z1974⟩,⟨(R u52 Z2668 52),Z6772,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z605,Z3876,Z605,Z605⟩,⟨(R u95 Z1485 95),Z5034,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2145,Z5587,Z2145,Z2145⟩,⟨(R u52 Z2885 52),(R Z6995 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3317,(R Z7518 u108 108),(R u65 Z65 65)⟩,⟨Z799,Z4498,Z799,Z799⟩,⟨Z1758,(R (R Z5148 u20 20) u84 84),Z1758,Z1758⟩,⟨(R u62 Z2360 62),Z5741,(R u62 Z2360 62),(R u62 Z2360 62)⟩⟩,⟨⟨(R u71 Z328 71),Z3528,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1064,Z4806,Z1064,Z1064⟩,⟨Z1879,Z5264,Z1879,Z1879⟩,⟨(R Z2506 u108 108),Z5848,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨Z493,Z3752,Z493,Z493⟩,⟨(R u121 (R u90 Z1268 90) 121),Z4926,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u71 Z2012 71),(R Z5485 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2741,(R Z6840 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R Z649 u69 69),Z4010,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u127 (R u95 Z1589 95) 127),(R (R Z5061 u20 20) u84 84),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨Z2194,Z5615,Z2194,Z2194⟩,⟨(R u121 Z2956 121),(R Z7064 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3357,Z7668,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z840 65),(R Z4610 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1793,(R (R Z5167 u20 20) u84 84),Z1793,Z1793⟩,⟨Z2396,Z5769,Z2396,Z2396⟩⟩,⟨⟨(R u71 Z361 71),Z3594,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1103,(R Z4846 u120 120),Z1103,Z1103⟩,⟨(R Z1920 u69 69),(R Z5295 u120 120),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u52 Z2576 52),(R Z6087 u108 108),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z544,Z3799,Z544,Z544⟩,⟨Z1341,Z4980,Z1341,Z1341⟩,⟨Z2054,(R Z5518 u120 120),Z2054,Z2054⟩,⟨(R u62 Z2777 62),Z6884,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z680,(R (R Z4138 u20 20) u84 84),Z680,Z680⟩,⟨(R u95 Z1640 95),(R (R Z5093 u20 20) u84 84),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R Z2238 u108 108),(R Z5650 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7198 u108 108),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u62 Z3182 62),(R Z7279 u108 108),(R u1 Z15 1)⟩,⟨(R u71 Z736 71),(R Z4241 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1706,(R (R Z5116 u20 20) u84 84),Z1706,Z1706⟩,⟨Z2259,Z5691,Z2259,Z2259⟩⟩,⟨⟨Z268,Z3428,(R (R Z7759 u28 28) u108 108),Z268⟩,⟨(R Z913 u84 84),Z4741,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u52 Z1824 52),Z5210,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u127 Z2439 127),Z5802,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u65 Z427 65),Z3661,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1161 71),Z4881,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1957,Z5439,Z1957,Z1957⟩,⟨Z2655,Z6720,Z2655,Z2655⟩⟩,⟨⟨Z583,Z3858,Z583,Z583⟩,⟨(R u90 Z1433 90),Z5010,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u57 Z2102 57),Z5564,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2849 u63 63),Z6911,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 (R u95 Z3247 95) 127),(R Z7413 u28 28),(R u1 Z36 1)⟩,⟨Z780,Z4438,Z780,Z780⟩,⟨Z1743,(R (R Z5133 u20 20) u84 84),Z1743,Z1743⟩,⟨Z2336,(R Z5722 u120 120),Z2336,Z2336⟩⟩,⟨⟨(R u7 Z309 7),Z3495,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1032,(R (R Z4763 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1848,Z5242,Z1848,Z1848⟩,⟨(R Z2480 u64 64),(R Z5829 u120 120),(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨Z473,Z3715,Z473,Z473⟩,⟨Z1210,(R (R Z4910 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u7 Z1981 7),Z5465,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u52 Z2674 52),Z6786,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z624,Z3881,Z624,Z624⟩,⟨(R u62 Z1509 62),Z5040,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2160,(R Z5595 u120 120),Z2160,Z2160⟩,⟨(R Z2902 u64 64),(R Z7012 u108 108),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3322,(R Z7548 u108 108),(R u65 Z69 65)⟩,⟨Z803,Z4530,Z803,Z803⟩,⟨Z1762,(R (R Z5152 u20 20) u84 84),Z1762,Z1762⟩,⟨(R u62 Z2367 62),(R Z5747 u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨(R u71 Z332 71),Z3545,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1073 u69 69),(R Z4823 u120 120),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1895,Z5269,Z1895,Z1895⟩,⟨(R u121 Z2535 121),Z5855,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z515,Z3758,Z515,Z515⟩,⟨(R u121 Z1277 121),Z4954,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2019 71),(R Z5496 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2749,Z6856,Z2749,Z2749⟩⟩,⟨⟨Z653,Z4026,Z653,Z653⟩,⟨(R u127 (R u95 Z1595 95) 127),(R (R Z5065 u20 20) u84 84),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2207,Z5623,Z2207,Z2207⟩,⟨(R u121 Z2963 121),(R Z7114 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3375,Z7705,(R Z164 u20 20)⟩,⟨(R u65 Z849 65),Z4634,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1799,(R (R Z5172 u20 20) u84 84),Z1799,Z1799⟩,⟨Z2408,Z5774,Z2408,Z2408⟩⟩,⟨⟨(R u71 Z365 71),Z3613,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1114,Z4857,Z1114,Z1114⟩,⟨Z1924,(R Z5300 u120 120),Z1924,Z1924⟩,⟨Z2596,Z6305,Z2596,Z2596⟩⟩,⟨⟨Z548,Z3805,Z548,Z548⟩,⟨(R Z1365 u28 28),Z4985,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2058,Z5525,Z2058,Z2058⟩,⟨(R u62 Z2786 62),Z6888,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z689,(R (R Z4158 u20 20) u84 84),Z689,Z689⟩,⟨Z1651,(R (R Z5097 u20 20) u84 84),Z1651,Z1651⟩,⟨Z2243,Z5657,Z2243,Z2243⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7227,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u62 Z3192 62),(R Z7297 u28 28),(R u65 Z19 65)⟩,⟨(R u95 (R u71 Z745 71) 95),Z4326,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1723,(R (R Z5120 u20 20) u84 84),Z1723,Z1723⟩,⟨Z2295,(R Z5699 u120 120),Z2295,Z2295⟩⟩,⟨⟨Z289,Z3443,(R (R Z7765 u28 28) u108 108),Z289⟩,⟨(R Z938 u20 20),(R Z4748 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u52 Z1828 52),Z5220,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u127 Z2444 127),(R Z5808 u120 120),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨Z436,Z3677,Z436,Z436⟩,⟨(R u95 (R u71 Z1169 71) 95),Z4890,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z1963,Z5444,Z1963,Z1963⟩,⟨Z2659,(R Z6738 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z593,Z3862,Z593,Z593⟩,⟨Z1447,Z5016,Z1447,Z1447⟩,⟨(R u121 Z2119 121),Z5572,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2863,(R Z6928 u108 108),Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 (R u95 Z3257 95) 127),(R Z7448 u28 28),(R u1 Z40 1)⟩,⟨Z788,(R Z4458 u120 120),Z788,Z788⟩,⟨Z1750,(R (R Z5138 u20 20) u84 84),Z1750,Z1750⟩,⟨(R Z2345 u125 125),(R Z5729 u120 120),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z3503,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1046,Z4774,Z1046,Z1046⟩,⟨(R Z1866 u108 108),Z5248,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2490,(R Z5835 u120 120),Z2490,Z2490⟩⟩,⟨⟨(R u90 Z480 90),Z3722,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4915 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u7 Z1990 7),Z5473,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u52 Z2683 52),Z6799,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z629,Z3947,Z629,Z629⟩,⟨(R u62 Z1520 62),(R Z5048 u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2171,(R Z5605 u120 120),Z2171,Z2171⟩,⟨(R u57 Z2941 57),(R Z7027 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨Z88,Z3335,Z7613,Z88⟩,⟨Z807,Z4558,Z807,Z807⟩,⟨Z1770,(R (R Z5157 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u126 Z2382 126),Z5755,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 Z336 7),Z3551,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,Z4834,Z1077,Z1077⟩,⟨Z1900,Z5275,Z1900,Z1900⟩,⟨(R u121 Z2544 121),(R Z5863 u120 120),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z522,Z3763,Z522,Z522⟩,⟨(R u90 Z1317 90),Z4968,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2024,Z5501,Z2024,Z2024⟩,⟨Z2764,Z6864,Z2764,Z2764⟩⟩,⟨⟨Z658,(R (R Z4050 u20 20) u84 84),Z658,Z658⟩,⟨Z1606,(R (R Z5069 u20 20) u84 84),Z1606,Z1606⟩,⟨Z2228,Z5636,Z2228,Z2228⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7154 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨Z185,Z3386,Z7718,Z185⟩,⟨(R u65 Z856 65),Z4642,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1808,(R (R Z5176 u20 20) u84 84),Z1808,Z1808⟩,⟨(R Z2425 u63 63),Z5781,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u71 Z369 71),Z3618,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1124 u94 94),Z4862,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1931,Z5305,Z1931,Z1931⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6493 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z555,Z3821,Z555,Z555⟩,⟨(R u95 Z1373 95),Z4991,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2071,Z5535,Z2071,Z2071⟩,⟨(R u62 Z2792 62),Z6893,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4171 u20 20) u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1663 1),(R (R Z5102 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2247,Z5663,Z2247,Z2247⟩,⟨(R u121 Z3060 121),(R Z7252 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 Z3202 126),(R Z7357 u28 28),(R u65 Z25 65)⟩,⟨(R u95 (R u71 Z751 71) 95),Z4354,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1730,(R (R (R Z5124 u20 20) u84 84) u120 120),Z1730,Z1730⟩,⟨Z2319,(R Z5705 u120 120),Z2319,Z2319⟩⟩,⟨⟨(R Z294 u69 69),Z3454,(R Z7804 u108 108),(R Z294 u69 69)⟩,⟨Z958,(R (R Z4755 u20 20) u84 84),Z958,Z958⟩,⟨(R u52 Z1832 52),Z5229,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2459,(R Z5814 u120 120),Z2459,Z2459⟩⟩,⟨⟨(R Z461 u26 26),Z3692,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z4898 u120 120),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z1969,(R Z5451 u120 120),Z1969,Z1969⟩,⟨(R Z2663 u116 116),Z6753,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z597 u108 108),Z3868,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1470 u31 31),Z5027,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u121 Z2126 121),Z5579,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 Z2868 127),(R Z6978 u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 (R u126 Z3294 126) 127),(R Z7475 u108 108),(R u1 Z45 1)⟩,⟨Z795,Z4478,Z795,Z795⟩,⟨Z1754,(R (R Z5143 u20 20) u84 84),Z1754,Z1754⟩,⟨(R u62 Z2351 62),Z5736,(R u62 Z2351 62),(R u62 Z2351 62)⟩⟩,⟨⟨(R u71 Z320 71),Z3519,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1054,(R Z4781 u120 120),Z1054,Z1054⟩,⟨(R (R Z1870 u108 108) u116 116),Z5256,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2502 u108 108),Z5841,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z484,Z3738,Z484,Z484⟩,⟨(R u57 Z1248 57),(R (R Z4919 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1996 7),(R Z5478 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2719,Z6822,Z2719,Z2719⟩⟩,⟨⟨Z637,Z3990,Z637,Z637⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5054 u120 120),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5610,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u57 Z2946 57),Z7047,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3351,(R Z7639 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z811,Z4582,Z811,Z811⟩,⟨Z1788,(R (R (R Z5162 u20 20) u84 84) u120 120),Z1788,Z1788⟩,⟨(R u126 Z2390 126),Z5764,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u7 Z341 7),Z3579,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1098,Z4840,Z1098,Z1098⟩,⟨Z1908,Z5288,Z1908,Z1908⟩,⟨(R u121 Z2551 121),Z6031,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z535,Z3778,Z535,Z535⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z4973,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2044,Z5509,Z2044,Z2044⟩,⟨(R Z2770 u125 125),(R Z6874 u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z676,Z4114,Z676,Z676⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z5089 u20 20) u84 84),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2234,(R Z5644 u120 120),Z2234,Z2234⟩,⟨(R u57 Z3022 57),(R Z7169 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3413,(R Z7729 u108 108),(R Z191 u84 84)⟩,⟨(R Z887 u20 20),Z4678,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1816,(R (R Z5181 u20 20) u84 84),Z1816,Z1816⟩,⟨Z2429,Z5789,Z2429,Z2429⟩⟩,⟨⟨(R u1 Z389 1),Z3635,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1129,Z4868,Z1129,Z1129⟩,⟨Z1945,Z5419,Z1945,Z1945⟩,⟨(R u52 Z2619 52),(R Z6551 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R Z569 u28 28),Z3827,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u95 Z1384 95),(R Z4999 u120 120),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R Z2079 u120 120),Z5544,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z2815 126),(R Z6897 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z705,Z4194,Z705,Z705⟩,⟨(R u65 Z1692 65),(R (R Z5107 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2251,Z5672,Z2251,Z2251⟩,⟨(R (R Z3119 u116 116) u122 122),Z7266,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43709 ok43709)
