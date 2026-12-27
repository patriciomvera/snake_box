import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s27928 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 900822189115768890) (lf 7305658338692754096160) (lf 90117)) (node (lf 106113677861009) (lf 8265006121918684200988) (lf 106113677861009) (lf 106113677861009)) (node (lf 1044949476249747652) (lf 954875276826345526) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 3260687) (lf 1026940569861783642) (lf 3260687) (lf 3260687))) (node (node (lf 352267) (lf 125351037157383) (lf 7305703380186586021930) (lf 352267)) (node (lf 8633913990596238000266) (lf 1080958476085461032) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843418185) (lf 954865383637680186) (lf 62127843418185) (lf 62127843418185)) (node (lf 3227973) (lf 93467615510536) (lf 3227973) (lf 3227973))) (node (node (lf 46731190509587) (lf 7084324427007554584600) (lf 46731190509587) (lf 46731190509587)) (node (lf 3959873587) (lf 1080983764853276712) (lf 3959873587) (lf 3959873587)) (node (lf 53332690034767) (lf 1008911877701107776) (lf 53332690034767) (lf 53332690034767)) (node (lf 3416479) (lf 7674737324360576057356) (lf 3416479) (lf 3416479))) (node (node (lf 120409073868947) (lf 1026904284770107416) (lf 120409073868947) (lf 120409073868947)) (node (lf 6644342851) (lf 918828888829296684) (lf 6644342851) (lf 6644342851)) (node (lf 925773) (lf 981896877006602316) (lf 925773) (lf 925773)) (node (lf 112159514787880) (lf 90170020102166) (lf 112159514787880) (lf 112159514787880)))) (node (node (node (lf 1335435) (lf 105562176667712) (lf 114359947362336) (lf 1335435)) (node (lf 11476983971) (lf 8633995046589074866204) (lf 11476983971) (lf 11476983971)) (node (lf 8043708269824413548682) (lf 119852807929910) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3195163) (lf 1080989262411513956) (lf 3195163) (lf 3195163))) (node (node (lf 7527046286980775231620) (lf 1026943869403299936) (lf 7674737344151785357360) (lf 7527046286980775231620)) (node (lf 96768634470540) (lf 102260353220648) (lf 96768634470540) (lf 96768634470540)) (node (lf 132506252353737) (lf 8855446063959214129210) (lf 132506252353737) (lf 132506252353737)) (node (lf 3473749) (lf 5534689831825006821388) (lf 3473749) (lf 3473749))) (node (node (lf 1237015) (lf 1080947480969265176) (lf 1237015) (lf 1237015)) (node (lf 12886417560) (lf 837764092583657516) (lf 12886417560) (lf 12886417560)) (node (lf 193520556818464) (lf 8633995070778330677320) (lf 193520556818464) (lf 193520556818464)) (node (lf 83571944112152) (lf 7305604288900155785236) (lf 83571944112152) (lf 83571944112152))) (node (node (lf 10805813403) (lf 954848888546983964) (lf 10805813403) (lf 10805813403)) (node (lf 97926681079912863791333380) (lf 1080958476085805100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943823) (lf 1008922871206690900) (lf 16040943823) (lf 16040943823)) (node (lf 94567060127788) (lf 107762206408726) (lf 94567060127788) (lf 94567060127788)))) (node (node (node (lf 13221568645) (lf 1026930675263766600) (lf 107763145932836) (lf 13221568645)) (node (lf 30239724216359) (lf 8412697168098940895260) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724082829) (lf 8053899318) (lf 114912724082829) (lf 114912724082829)) (node (lf 3162411) (lf 5903624711100845686792) (lf 3162411) (lf 3162411))) (node (node (lf 7600842271574581133446) (lf 8053899275) (lf 1900728) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 954873077803057192) (lf 11745452199) (lf 11745452199)) (node (lf 186922681647124) (lf 900825486644019264) (lf 186922681647124) (lf 186922681647124)) (node (lf 3514795) (lf 6272586616372495335436) (lf 3514795) (lf 3514795))) (node (node (lf 18143619768329) (lf 8265042148516679974936) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356211743) (lf 8264979109117012951084) (lf 35738356211743) (lf 35738356211743)) (node (lf 128108474179749) (lf 8412724213885960978504) (lf 128108474179749) (lf 128108474179749)) (node (lf 837755296490422279) (lf 7231916391796985692180) (lf 837755296490422279) (lf 837755296490422279))) (node (node (lf 6375596055) (lf 8412490002516081475612) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167502018) (lf 1053936877919060012) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 3080313) (lf 8855464092651374805076) (lf 3080313) (lf 3080313)) (node (lf 1008900883859898412) (lf 7305631313796454940698) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 1122313) (lf 1053954472319729740) (lf 936849888703545382) (lf 1122313)) (node (lf 1333091880732508168) (lf 85769960865820) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 6375989319) (lf 8855337977568157040698) (lf 6375989319) (lf 6375989319)) (node (lf 3391803) (lf 6272613635771236352008) (lf 3391803) (lf 3391803))) (node (node (lf 10805715081) (lf 774702701744554008) (lf 122058944790596) (lf 10805715081)) (node (lf 91880723694654925561987088) (lf 112158239719464) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698504347) (lf 981890277923536960) (lf 14698504347) (lf 14698504347)) (node (lf 3359091) (lf 6272640659568023879692) (lf 3359091) (lf 3359091))) (node (node (lf 828746454143238280) (lf 8634031073187070640152) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 175926223028256) (lf 864785694508711980) (lf 175926223028256) (lf 175926223028256)) (node (lf 1925227) (lf 954875278034370636) (lf 1925227) (lf 1925227)) (node (lf 85768752300043) (lf 122055723565076) (lf 85768752300043) (lf 85768752300043))) (node (node (lf 53330676293661) (lf 85769960472604) (lf 53330676293661) (lf 53330676293661)) (node (lf 927851487757353094) (lf 918839882200645686) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 3514795) (lf 123153356161110) (lf 3514795) (lf 3514795)) (node (lf 119855827861558) (lf 12349292570) (lf 119855827861558) (lf 119855827861558))))) (node (node (node (node (lf 548875) (lf 954865384644313146) (lf 7305703374689027883040) (lf 548875)) (node (lf 7084274890716363292816) (lf 8855301932278463594524) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1044949476249747592) (lf 1026932871938015286) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 3227925) (lf 1053962167626055770) (lf 3227925) (lf 3227925))) (node (node (lf 1400971) (lf 128651921014870) (lf 127555698245674) (lf 1400971)) (node (lf 26941055131661) (lf 112155286749224) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750363153) (lf 102261427191866) (lf 53331750363153) (lf 53331750363153)) (node (lf 3227975) (lf 104462731952136) (lf 3227975) (lf 3227975))) (node (node (lf 83418980732527781374738436) (lf 8043555118842196099096) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959840787) (lf 1053965465221333032) (lf 3959840787) (lf 3959840787)) (node (lf 52232909938767) (lf 1026926276210622528) (lf 52232909938767) (lf 52232909938767)) (node (lf 9060139019) (lf 15570403340) (lf 9060139019) (lf 9060139019))) (node (node (lf 8043618171440365453450) (lf 1053925882802782232) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13624729795) (lf 954857684774584364) (lf 13624729795) (lf 13624729795)) (node (lf 630829) (lf 8855446073854818779212) (lf 630829) (lf 630829)) (node (lf 119856096297000) (lf 1044926383081701398) (lf 119856096297000) (lf 119856096297000)))) (node (node (node (lf 7158066364012550996100) (lf 1026926274868150283) (lf 828753601907441700) (lf 7158066364012550996100)) (node (lf 55528088969221) (lf 8043735265026314502172) (lf 55528088969221) (lf 55528088969221)) (node (lf 8634058124478159274122) (lf 8053768246) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3440925) (lf 1080989262948466788) (lf 3440925) (lf 3440925))) (node (node (lf 1302673) (lf 1053965467167572064) (lf 114361021104176) (lf 1302673)) (node (lf 3288719399) (lf 1053944574500093992) (lf 3288719399) (lf 3288719399)) (node (lf 8855446076609906966728) (lf 8855464078357723643962) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3424599) (lf 828743704692031500) (lf 3424599) (lf 3424599))) (node (node (lf 84022336846697872777953286) (lf 8412553050711841521688) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1414164371814629402) (lf 954857684640120876) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025113761) (lf 8265096218100487585864) (lf 123710025113761) (lf 123710025113761)) (node (lf 83569729011723) (lf 828750302298767380) (lf 83569729011723) (lf 83569729011723))) (node (node (lf 10805813389) (lf 1053928081825529884) (lf 10805813389) (lf 10805813389)) (node (lf 125907571876035) (lf 8634058105779951190060) (lf 125907571876035) (lf 125907571876035)) (node (lf 7583965233) (lf 116556286312532) (lf 7583965233) (lf 7583965233)) (node (lf 900814492534374444) (lf 7674755344256643710998) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 11074183301) (lf 1080973870792310856) (lf 15570599972) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 981870488727535644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027432133) (lf 7379562422871689527354) (lf 14027432133) (lf 14027432133)) (node (lf 3309867) (lf 6272568599774962565128) (lf 3309867) (lf 3309867))) (node (node (lf 3288473613) (lf 702645107438092312) (lf 107764890763326) (lf 3288473613)) (node (lf 16040452263) (lf 1026930672914726952) (lf 16040452263) (lf 16040452263)) (node (lf 14295793812) (lf 8412634137495366893632) (lf 14295793812) (lf 14295793812)) (node (lf 3359079) (lf 7231817308207136849932) (lf 3359079) (lf 3359079))) (node (node (lf 1261025489527685128) (lf 8855337958876459368472) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11732412989545260630046) (lf 8855274919476792344620) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369535652) (lf 1026930673049174088) (lf 15369535652) (lf 15369535652)) (node (lf 900805696441352220) (lf 12349243412) (lf 900805696441352220) (lf 900805696441352220))) (node (node (lf 12819112095) (lf 774704905868115996) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172895966150788) (lf 1053936878858616876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1958079) (lf 116556286443604) (lf 1958079) (lf 1958079)) (node (lf 1053936880133685292) (lf 6493992588950267789338) (lf 1053936880133685292) (lf 1053936880133685292)))) (node (node (node (lf 79790579942186610048679940) (lf 112159515148364) (lf 7453367402570055188518) (lf 79790579942186610048679940)) (node (lf 90067113590792198824411146) (lf 94561624227880) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 8043699252721969889338) (lf 14027448519) (lf 14027448519)) (node (lf 3162431) (lf 6272631650169745866760) (lf 3162431) (lf 3162431))) (node (node (lf 14027071633) (lf 900803493189976088) (lf 8781560015069509140550) (lf 14027071633)) (node (lf 106114751783085) (lf 1026937269984591912) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794261) (lf 1053947873035206720) (lf 1794261) (lf 1794261)) (node (lf 3506547) (lf 6494019602851450667020) (lf 3506547) (lf 3506547))) (node (node (lf 32437673631771) (lf 1026904284635775000) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691389105) (lf 8043681230626878980140) (lf 106115691389105) (lf 106115691389105)) (node (lf 61030076604459) (lf 981896874993303628) (lf 61030076604459) (lf 61030076604459)) (node (lf 1080949681804935196) (lf 6125012669280108625942) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 87046200935750735069642768) (lf 8043618171436002656284) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1646665) (lf 1008911876090232886) (lf 1646665) (lf 1646665)) (node (lf 3211529) (lf 125352379449430) (lf 3211529) (lf 3211529)) (node (lf 125351036895243) (lf 107762474844186) (lf 125351036895243) (lf 125351036895243))))) (node (node (node (node (lf 1138821) (lf 1053944574500093959) (lf 127555698163744) (lf 1138821)) (node (lf 8265006124671624741008) (lf 8412616103305648078876) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 99740291179273090748661770) (lf 112158239719478) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3227927) (lf 8855464099248444571744) (lf 3227927) (lf 3227927))) (node (node (lf 80999653353768227677749252) (lf 1008926172358901850) (lf 111062083518506) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 123151745204264) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573321) (lf 8265123232001670463546) (lf 123709085573321) (lf 123709085573321)) (node (lf 3195211) (lf 1044943974328483848) (lf 3195211) (lf 3195211))) (node (node (lf 14295408787) (lf 8633850929201975492632) (lf 14295408787) (lf 14295408787)) (node (lf 1343636) (lf 1053967664244621352) (lf 1343636) (lf 1343636)) (node (lf 15101321423) (lf 1053947873974894656) (lf 15101321423) (lf 15101321423)) (node (lf 83571943735320) (lf 828744804740546580) (lf 83571943735320) (lf 83571943735320))) (node (node (lf 18143888236557) (lf 1053925883742339096) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734143692867) (lf 954857685848326188) (lf 46734143692867) (lf 46734143692867)) (node (lf 110620845065368920025317422) (lf 8855464088253328293964) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 9328967720) (lf 1044931880639922198) (lf 9328967720) (lf 9328967720)))) (node (node (node (lf 4630585349) (lf 1053947873035026443) (lf 7010528450110397169700) (lf 4630585349)) (node (lf 11611185315) (lf 8855392004271011168284) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921869) (lf 119854821228598) (lf 44535388921869) (lf 44535388921869)) (node (lf 3244321) (lf 5460866824533992112136) (lf 3244321) (lf 3244321))) (node (node (lf 1433739) (lf 123154631426144) (lf 909831590682116158) (lf 1433739)) (node (lf 4228243499) (lf 954868679756480552) (lf 4228243499) (lf 4228243499)) (node (lf 8855446076609906933904) (lf 8855491099955487916090) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3440987) (lf 5682272791614206427148) (lf 3440987) (lf 3440987))) (node (node (lf 711652314142883974) (lf 7379562404179991855128) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12752216234) (lf 1053936877918666796) (lf 12752216234) (lf 12752216234)) (node (lf 7181475939) (lf 954873080219074632) (lf 7181475939) (lf 7181475939)) (node (lf 83571944390680) (lf 87970862596116) (lf 83571944390680) (lf 83571944390680))) (node (node (lf 2214846491) (lf 6862963500321660567580) (lf 2214846491) (lf 2214846491)) (node (lf 117111747322053) (lf 1008900881376870444) (lf 117111747322053) (lf 117111747322053)) (node (lf 132507191877809) (lf 981901275053113428) (lf 132507191877809) (lf 132507191877809)) (node (lf 918828891312324652) (lf 15570485270) (lf 918828891312324652) (lf 918828891312324652)))) (node (node (node (lf 73735) (lf 981896878281670732) (lf 7674611237864660615206) (lf 73735)) (node (lf 95668720124038) (lf 8855446047466539712540) (lf 95668720124038) (lf 95668720124038)) (node (lf 936861435992506508) (lf 8633941019886220738618) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3244337) (lf 5903651732698609958920) (lf 3244337) (lf 3244337))) (node (node (lf 5435957257) (lf 7379400274593406222360) (lf 114361960628286) (lf 5435957257)) (node (lf 35737416605737) (lf 954875276826345512) (lf 35737416605737) (lf 35737416605737)) (node (lf 1540278906820018198) (lf 918839885153534016) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 3162479) (lf 6272613637970259607564) (lf 3162479) (lf 3162479))) (node (node (lf 101715631349911) (lf 8265060162915189489688) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953575599) (lf 7822284272944942678060) (lf 12953575599) (lf 12953575599)) (node (lf 1612345298024710182) (lf 1080973869248725064) (lf 1612345298024710182) (lf 1612345298024710182)) (node (lf 954848891969896476) (lf 1044942875622146068) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 14966579355) (lf 918820090991263772) (lf 14966579355) (lf 14966579355)) (node (lf 47833655337027) (lf 954865381221548086) (lf 47833655337027) (lf 47833655337027)) (node (lf 3162371) (lf 1026940568519524438) (lf 3162371) (lf 3162371)) (node (lf 94567329103916) (lf 7231871359099246788634) (lf 94567329103916) (lf 94567329103916)))) (node (node (node (lf 684626317392527492) (lf 116555078336523) (lf 7674737338654227218470) (lf 684626317392527492)) (node (lf 102815948431523) (lf 918828887084204072) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 8633995063081749282874) (lf 14966972619) (lf 14966972619)) (node (lf 3375425) (lf 828753600028393480) (lf 3375425) (lf 3375425))) (node (node (lf 1812111379) (lf 981868287690604568) (lf 15570878534) (lf 1812111379)) (node (lf 132504104607917) (lf 119852807929896) (lf 132504104607917) (lf 132504104607917)) (node (lf 1843405) (lf 8412697187890150195264) (lf 1843405) (lf 1843405)) (node (lf 3408249) (lf 828759097855049740) (lf 3408249) (lf 3408249))) (node (node (lf 85232590831888008332066826) (lf 8412697165899917639704) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 869299194036617376) (lf 8633977040986658373676) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 130857655943338) (lf 1053954470104973388) (lf 130857655943338) (lf 130857655943338)) (node (lf 9060139048) (lf 7674539171474529533974) (lf 9060139048) (lf 9060139048))) (node (node (lf 106113677910169) (lf 8633913981795782049820) (lf 106113677910169) (lf 106113677910169)) (node (lf 44535120437257) (lf 105561169854518) (lf 44535120437257) (lf 44535120437257)) (node (lf 3178765) (lf 128650914381910) (lf 3178765) (lf 3178765)) (node (lf 128649974431751) (lf 6125057710773940551712) (lf 128649974431751) (lf 128649974431751))))) (node (node (node (node (lf 1204359) (lf 900825487650652224) (lf 107762877497376) (lf 1204359)) (node (lf 2886000675) (lf 7822338307344378200092) (lf 2886000675) (lf 2886000675)) (node (lf 129207314784459) (lf 1026937269984591926) (lf 129207314784459) (lf 129207314784459)) (node (lf 3424537) (lf 123153356210272) (lf 3424537) (lf 3424537))) (node (node (lf 112711552966797) (lf 119853613269003) (lf 12349472816) (lf 112711552966797)) (node (lf 95119232770189) (lf 864793387331960872) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178579145) (lf 981886981401952314) (lf 132505178579145) (lf 132505178579145)) (node (lf 3178833) (lf 1044949471886704648) (lf 3178833) (lf 3178833))) (node (node (lf 10537312389) (lf 900803493190090776) (lf 10537312389) (lf 10537312389)) (node (lf 1396149973036711974) (lf 8053899304) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 1008928926708908190) (lf 8043699260418551283784) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 864774700399067160) (lf 6272586620770541846548) (lf 864774700399067160) (lf 864774700399067160))) (node (node (lf 1279039888305635340) (lf 837755296490520604) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55530505183301) (lf 1008900880974135340) (lf 55530505183301) (lf 55530505183301)) (node (lf 132507192090831) (lf 112158239932492) (lf 132507192090831) (lf 132507192090831)) (node (lf 131950724382760) (lf 104463671476246) (lf 131950724382760) (lf 131950724382760)))) (node (node (node (lf 4630683653) (lf 954873081225707592) (lf 828759099465662500) (lf 4630683653)) (node (lf 15369347237) (lf 85768752775196) (lf 15369347237) (lf 15369347237)) (node (lf 44535388872717) (lf 123153356161078) (lf 44535388872717) (lf 44535388872717)) (node (lf 3211559) (lf 7453115184498247565320) (lf 3211559) (lf 3211559))) (node (node (lf 1695879) (lf 128651921014886) (lf 13557497930) (lf 1695879)) (node (lf 11879702699) (lf 1026926274868150312) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 7822320312737077985344) (lf 6107619411) (lf 6107619411)) (node (lf 3375457) (lf 7674521151578461880332) (lf 3375457) (lf 3375457))) (node (node (lf 86871553228934) (lf 7527172385566955733016) (lf 86871553228934) (lf 86871553228934)) (node (lf 1564735) (lf 7527109346167288709164) (lf 1564735) (lf 1564735)) (node (lf 106993846205060452603936802) (lf 8412697192288196706376) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 774704906874748956) (lf 6494019607249497178132) (lf 774704906874748956) (lf 774704906874748956))) (node (node (lf 2080595991) (lf 7822194192156302082076) (lf 2080595991) (lf 2080595991)) (node (lf 125907571875973) (lf 1026915279886385196) (lf 125907571875973) (lf 125907571875973)) (node (lf 132507124760752) (lf 8855446078252865290324) (lf 132507124760752) (lf 132507124760752)) (node (lf 94567060389932) (lf 6493974574551758274586) (lf 94567060389932) (lf 94567060389932)))) (node (node (node (lf 1122439) (lf 112159246565452) (lf 828759099599880230) (lf 1122439)) (node (lf 26940786647049) (lf 8855464061865049227292) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449747535) (lf 7822320309438543102010) (lf 7449747535) (lf 7449747535)) (node (lf 3473719) (lf 7010456377123196321800) (lf 3473719) (lf 3473719))) (node (node (lf 9731940489) (lf 702645111598841880) (lf 1044943978355015748) (lf 9731940489)) (node (lf 62125695672337) (lf 1026932871938015272) (lf 62125695672337) (lf 62125695672337)) (node (lf 1558297154224275482) (lf 954868680964603968) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309935) (lf 7305631306099873546252) (lf 3309935) (lf 3309935))) (node (node (lf 101715094446217) (lf 918817894920978456) (lf 101715094446217) (lf 101715094446217)) (node (lf 864796144299262110) (lf 8412580083304722071596) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131957033566408) (lf 1080973869785677896) (lf 131957033566408) (lf 131957033566408)) (node (lf 1008892087498440732) (lf 1044943975133790228) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 1318945) (lf 1008892084880850972) (lf 1318945) (lf 1318945)) (node (lf 56630687883331) (lf 1026922976333217846) (lf 56630687883331) (lf 56630687883331)) (node (lf 3293443) (lf 119854821228630) (lf 3293443) (lf 3293443)) (node (lf 112159246352438) (lf 828755800259641370) (lf 112159246352438) (lf 112159246352438)))) (node (node (node (lf 900803498022609030) (lf 116557293224020) (lf 114360350015526) (lf 900803498022609030)) (node (lf 129205167055019) (lf 1008900880973791272) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092566125297862) (lf 8412670162993851039802) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3522881) (lf 91268592222216) (lf 3522881) (lf 3522881))) (node (node (lf 10403094675) (lf 1053925882802274328) (lf 122059750096976) (lf 10403094675)) (node (lf 1080969475564880044) (lf 131948912230440) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1679517) (lf 8412724209487914467392) (lf 1679517) (lf 1679517)) (node (lf 3506553) (lf 12349177868) (lf 3506553) (lf 3506553))) (node (node (lf 102814874558611) (lf 8412724187497681911832) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115221553312) (lf 918828887755554860) (lf 106115221553312) (lf 106115221553312)) (node (lf 876645) (lf 8412697194487219961932) (lf 876645) (lf 876645)) (node (lf 105562176487464) (lf 87970996813846) (lf 105562176487464) (lf 105562176487464))) (node (node (lf 106113677893785) (lf 7527136358968959959068) (lf 106113677893785) (lf 106113677893785)) (node (lf 128106595147913) (lf 1026930672914726966) (lf 128106595147913) (lf 128106595147913)) (node (lf 3293453) (lf 1008926171352268890) (lf 3293453) (lf 3293453)) (node (lf 131950455947318) (lf 90170691190816) (lf 131950455947318) (lf 131950455947318)))))) (node (node (node (node (node (lf 155653) (lf 900822189384204346) (lf 91270202834976) (lf 155653)) (node (lf 123705863905425) (lf 8412580074508629049372) (lf 123705863905425) (lf 123705863905425)) (node (lf 936859236700815496) (lf 112155958018102) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 3293455) (lf 1080983764853375066) (lf 3293455) (lf 3293455))) (node (node (lf 614411) (lf 125353386082390) (lf 96768432144426) (lf 614411)) (node (lf 8633913991695749628042) (lf 94566053412904) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388905489) (lf 981886979388653626) (lf 44535388905489) (lf 44535388905489)) (node (lf 3293509) (lf 96766150443016) (lf 3293509) (lf 3293509))) (node (node (lf 46731190542357) (lf 7379472332187444281368) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691405347) (lf 119854821228584) (lf 3691405347) (lf 3691405347)) (node (lf 53332690034719) (lf 1026926275002662976) (lf 53332690034719) (lf 53332690034719)) (node (lf 3383707) (lf 108861046964236) (lf 3383707) (lf 3383707))) (node (node (lf 6862900449933387776138) (lf 8634103130781108699160) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 8633995055385167888428) (lf 5033746499) (lf 5033746499)) (node (lf 925741) (lf 8412724216084984234060) (lf 925741) (lf 925741)) (node (lf 116557292929064) (lf 6272640665065582018582) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 1335443) (lf 981890280943468608) (lf 122056528871456) (lf 1335443)) (node (lf 93469629776035) (lf 8855355975473992138780) (lf 93469629776035) (lf 93469629776035)) (node (lf 8634004080183119200394) (lf 125351037157430) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3244315) (lf 125352379465828) (lf 3244315) (lf 3244315))) (node (node (lf 81605370723245044590002182) (lf 123154362843232) (lf 108863462883376) (lf 81605370723245044590002182)) (node (lf 95119165653132) (lf 981886979388424232) (lf 95119165653132) (lf 95119165653132)) (node (lf 123709085524113) (lf 1008908579166224442) (lf 123709085524113) (lf 123709085524113)) (node (lf 3490133) (lf 5682263784414951669772) (lf 3490133) (lf 3490133))) (node (node (lf 30238247673875) (lf 83570937217048) (lf 30238247673875) (lf 30238247673875)) (node (lf 1531963) (lf 864785690750533676) (lf 1531963) (lf 1531963)) (node (lf 193520556703776) (lf 8855355999663247949896) (lf 193520556703776) (lf 193520556703776)) (node (lf 981868290710913048) (lf 84672327663636) (lf 981868290710913048) (lf 981868290710913048))) (node (node (lf 10537361557) (lf 981870486713860124) (lf 10537361557) (lf 10537361557)) (node (lf 97926681115941660810297348) (lf 94566053756972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943791) (lf 1026937269984608340) (lf 16040943791) (lf 16040943791)) (node (lf 94561624227851) (lf 7674737329858134196246) (lf 94561624227851) (lf 94561624227851)))) (node (node (node (lf 10000375941) (lf 109960223309896) (lf 7674737337554715590692) (lf 10000375941)) (node (lf 56628540153895) (lf 981870487519576092) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758980293) (lf 1080992560946430006) (lf 13758980293) (lf 13758980293)) (node (lf 3195179) (lf 828743704423596040) (lf 3195179) (lf 3195179))) (node (node (lf 1187857) (lf 128652189565034) (lf 15973417070) (lf 1187857)) (node (lf 12819226795) (lf 109956934729768) (lf 12819226795) (lf 12819226795)) (node (lf 1531270608053633044) (lf 7822338327135587500096) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3539297) (lf 6493947545257412608012) (lf 3539297) (lf 3539297))) (node (node (lf 18143619751945) (lf 8412616101106624823320) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576148527) (lf 8412553061706957799468) (lf 34638576148527) (lf 34638576148527)) (node (lf 15571132612) (lf 8634085142770878251080) (lf 15571132612) (lf 15571132612)) (node (lf 837755301658050588) (lf 7305703368091958116372) (lf 837755301658050588) (lf 837755301658050588))) (node (node (lf 6375858207) (lf 774704904660156444) (lf 6375858207) (lf 6375858207)) (node (lf 7822338331541218279556) (lf 1080958476085936172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 3080313) (lf 1026937271326900308) (lf 3080313) (lf 3080313)) (node (lf 1026915279751708679) (lf 87971265249306) (lf 1026915279751708679) (lf 1026915279751708679)))) (node (node (node (lf 40133852209157) (lf 1080976069815566412) (lf 12349390886) (lf 40133852209157)) (node (lf 1333091880732491784) (lf 8855491083462813499420) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449731143) (lf 900822188109135930) (lf 7449731143) (lf 7449731143)) (node (lf 3440955) (lf 6493974564656153624584) (lf 3440955) (lf 3440955))) (node (node (lf 11879456905) (lf 83566507917336) (lf 15570862148) (lf 11879456905)) (node (lf 91882494582086001678942224) (lf 116554004594728) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610245001371) (lf 1008911876090413120) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391859) (lf 7231871351402665394188) (lf 3391859) (lf 3391859))) (node (node (lf 828750302635278472) (lf 8855392002071987912728) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1441187619047604256) (lf 7527172396562072010796) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7449960523) (lf 8634031101774372962380) (lf 7449960523) (lf 7449960523)) (node (lf 1053928083772227612) (lf 15570468884) (lf 1053928083772227612) (lf 1053928083772227612))) (node (node (lf 53330676293657) (lf 7379535384781250838556) (lf 53330676293657) (lf 53330676293657)) (node (lf 109964519030918) (lf 954868679756480566) (lf 109964519030918) (lf 109964519030918)) (node (lf 3547567) (lf 125351171489878) (lf 3547567) (lf 3547567)) (node (lf 123154362794038) (lf 127555698114586) (lf 123154362794038) (lf 123154362794038))))) (node (node (node (node (lf 286739) (lf 102263641784378) (lf 891813892027105312) (lf 286739)) (node (lf 8264866511433774596240) (lf 864776898415689756) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1044949476249731208) (lf 112157031759926) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 3277077) (lf 1080983765390327898) (lf 3277077) (lf 3277077))) (node (node (lf 1663115) (lf 131950455947350) (lf 7453340383171314171946) (lf 1663115)) (node (lf 3288703019) (lf 116553870131240) (lf 3288703019) (lf 3288703019)) (node (lf 101553901283135817486237712) (lf 1053944574500323386) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3260743) (lf 107761266884616) (lf 3260743) (lf 3260743))) (node (node (lf 10182981044251920580612) (lf 8264916047727113371672) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416491669) (lf 1080987063388209192) (lf 12416491669) (lf 12416491669)) (node (lf 105784551419033653416149022) (lf 1053947873035337792) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9060401163) (lf 5682272796012252938260) (lf 9060401163) (lf 9060401163))) (node (node (lf 8043618172539877081226) (lf 1080947480969658392) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 111063963566275) (lf 8043735273822407524396) (lf 111063963566275) (lf 111063963566275)) (node (lf 13429734147099646853164) (lf 1008918474770874444) (lf 13429734147099646853164) (lf 13429734147099646853164)) (node (lf 123154362794024) (lf 7453250300183650320406) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 872488965) (lf 1026926277485690944) (lf 91270471270436) (lf 872488965)) (node (lf 10773096719422698307588) (lf 8412670146501176623132) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1679437) (lf 1026940568519524406) (lf 1679437) (lf 1679437)) (node (lf 3522845) (lf 128650914381926) (lf 3522845) (lf 3522845))) (node (node (lf 1433745) (lf 1053965465221333003) (lf 1044949474571059248) (lf 1433745)) (node (lf 4228259887) (lf 1080966172666970152) (lf 4228259887) (lf 4228259887)) (node (lf 8265082710607389065360) (lf 1026922977675739194) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3490135) (lf 7010429357724455305228) (lf 3490135) (lf 3490135))) (node (node (lf 84023517438318590189256710) (lf 8633913979596758794264) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1414162721943142426) (lf 981879282806997036) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101206689) (lf 8412670170690432434248) (lf 15101206689) (lf 15101206689)) (node (lf 1053925884748972056) (lf 7010483405318030360596) (lf 1053925884748972056) (lf 1053925884748972056))) (node (node (lf 10537312397) (lf 1080949679992406044) (lf 10537312397) (lf 10537312397)) (node (lf 117111747289283) (lf 8855419034664868462636) (lf 117111747289283) (lf 117111747289283)) (node (lf 1657386792661942320) (lf 8412697198885266473044) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 900814492802809900) (lf 111060741341206) (lf 900814492802809900) (lf 900814492802809900)))) (node (node (node (lf 13221666949) (lf 109960223457352) (lf 6494019617145101828134) (lf 13221666949)) (node (lf 95668720124038) (lf 8412724189696705167388) (lf 95668720124038) (lf 95668720124038)) (node (lf 114912724033677) (lf 7527136375461634375738) (lf 114912724033677) (lf 114912724033677)) (node (lf 3326251) (lf 828744803935240200) (lf 3326251) (lf 3326251))) (node (node (lf 5435957261) (lf 6346382606463792283672) (lf 7674737351848366751806) (lf 5435957261)) (node (lf 16040583343) (lf 109958008471592) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 918839883945574464) (lf 52232641372183) (lf 52232641372183)) (node (lf 3408231) (lf 7305604284502109274124) (lf 3408231) (lf 3408231))) (node (node (lf 1261025489527668744) (lf 900803496411463704) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 106115691405487) (lf 837764096744439852) (lf 106115691405487) (lf 106115691405487)) (node (lf 127558718357668) (lf 8634103157169387765832) (lf 127558718357668) (lf 127558718357668)) (node (lf 900805696709787676) (lf 104463537258516) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 14966595743) (lf 837755296490635292) (lf 14966595743) (lf 14966595743)) (node (lf 8412670172896167501956) (lf 1080958476622889004) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1827007) (lf 8855491114249139077204) (lf 1827007) (lf 1827007)) (node (lf 1080958476085460999) (lf 7010501423015074758682) (lf 1080958476085460999) (lf 1080958476085460999)))) (node (node (node (lf 79791760533807327459983364) (lf 116557292945492) (lf 7674728331454972461094) (lf 79791760533807327459983364)) (node (lf 90068884478223274941366282) (lf 837764092583575592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 8265060181606887161914) (lf 14966989007) (lf 14966989007)) (node (lf 3277119) (lf 90169080578056) (lf 3277119) (lf 3277119))) (node (node (lf 14027202705) (lf 918817891967893528) (lf 114362497499206) (lf 14027202705)) (node (lf 132503030849709) (lf 1053958868151468072) (lf 132503030849709) (lf 132503030849709)) (node (lf 1794253) (lf 1080969471202082880) (lf 1794253) (lf 1794253)) (node (lf 3539315) (lf 7010528436916257636364) (lf 3539315) (lf 3539315))) (node (node (lf 32437539397651) (lf 1053925882802651160) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691389089) (lf 8265042159511796252716) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407411765419) (lf 1008918473160179788) (lf 131407411765419) (lf 131407411765419)) (node (lf 85770967646236) (lf 6272586621870053474326) (lf 85770967646236) (lf 85770967646236))) (node (node (lf 87046201075363972919787536) (lf 8264979100320919928860) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535120453701) (lf 1026926274868150326) (lf 44535120453701) (lf 44535120453701)) (node (lf 3227913) (lf 128649974825046) (lf 3227913) (lf 3227913)) (node (lf 125353654517814) (lf 7674737332057157451802) (lf 125353654517814) (lf 125353654517814))))) (node (node (node (node (lf 1204357) (lf 1053944576715079738) (lf 7305766425083811184672) (lf 1204357)) (node (lf 8265006124671490523280) (lf 8633977032190565351452) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 99740291233317385855918090) (lf 116554004594742) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 3277079) (lf 1026943868396666976) (lf 3277079) (lf 3277079))) (node (node (lf 81000833945388945089052676) (lf 1026940568519524359) (lf 15570649130) (lf 81000833945388945089052676)) (node (lf 3288702989) (lf 125351036895272) (lf 3288702989) (lf 3288702989)) (node (lf 132505178595529) (lf 8412697184591615311930) (lf 132505178595529) (lf 132505178595529)) (node (lf 3244363) (lf 7674755336560062316552) (lf 3244363) (lf 3244363))) (node (node (lf 10537345173) (lf 8855211858086892765208) (lf 10537345173) (lf 10537345173)) (node (lf 12349374612) (lf 1080989262411497512) (lf 12349374612) (lf 12349374612)) (node (lf 15101321375) (lf 1080969471739166784) (lf 15101321375) (lf 15101321375)) (node (lf 774702708119928856) (lf 7231799298206673846292) (lf 774702708119928856) (lf 774702708119928856))) (node (node (lf 15944730714125) (lf 1080947481506611224) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412128323) (lf 8634031084182186917932) (lf 46734412128323) (lf 46734412128323)) (node (lf 13503521126143666798638) (lf 1026932873280389196) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 128651921014824) (lf 909828289865531414) (lf 128651921014824) (lf 128651921014824)))) (node (node (node (lf 1409392645) (lf 1080969472745799744) (lf 7305676355290286866468) (lf 1409392645)) (node (lf 125905692565667) (lf 954848890963263516) (lf 125905692565667) (lf 125905692565667)) (node (lf 5167996997) (lf 1026943867054456886) (lf 5167996997) (lf 5167996997)) (node (lf 3277089) (lf 5682227753418909384712) (lf 3277089) (lf 3277089))) (node (node (lf 1695883) (lf 1080989263955099748) (lf 12752191550) (lf 1695883)) (node (lf 4228243495) (lf 105558888153128) (lf 4228243495) (lf 4228243495)) (node (lf 8855446076609772716176) (lf 1053944575440011322) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3490139) (lf 5903633720499123699724) (lf 3490139) (lf 3490139))) (node (node (lf 711652314142883974) (lf 8412580072309605793816) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12752216218) (lf 1080958476085542956) (lf 12752216218) (lf 12752216218)) (node (lf 7181492323) (lf 1026930672914841672) (lf 7181492323) (lf 7181492323)) (node (lf 83572212826136) (lf 7231871355800711905300) (lf 83572212826136) (lf 83572212826136))) (node (node (lf 2214846487) (lf 7084324429206577840156) (lf 2214846487) (lf 2214846487)) (node (lf 125907840344261) (lf 8634085127377715462188) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789224625) (lf 8412724220483030745172) (lf 132506789224625) (lf 132506789224625)) (node (lf 954857688062918700) (lf 130851950936086) (lf 954857688062918700) (lf 954857688062918700)))) (node (node (node (lf 188423) (lf 1008918475777507404) (lf 93469628776486) (lf 188423)) (node (lf 26940786663461) (lf 1008892086491807772) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465227) (lf 8855301948771138011194) (lf 5436465227) (lf 5436465227)) (node (lf 3309873) (lf 6051225685288554807304) (lf 3309873) (lf 3309873))) (node (node (lf 3288604689) (lf 7526974227183351070744) (lf 122058542137406) (lf 3288604689)) (node (lf 26941055115281) (lf 112155958018088) (lf 26941055115281) (lf 26941055115281)) (node (lf 1794139) (lf 954868679890862144) (lf 1794139) (lf 1794139)) (node (lf 3211631) (lf 828750301761896460) (lf 3211631) (lf 3211631))) (node (node (lf 101715094462601) (lf 8412634115505134338072) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575583) (lf 864785692227010604) (lf 12953575583) (lf 12953575583)) (node (lf 1612349146650951718) (lf 109959216676936) (lf 1612349146650951718) (lf 1612349146650951718)) (node (lf 85770967367708) (lf 8781532965983954173972) (lf 85770967367708) (lf 85770967367708))) (node (node (lf 12819095703) (lf 954848888547098652) (lf 12819095703) (lf 12819095703)) (node (lf 47834058006599) (lf 102260353220662) (lf 47834058006599) (lf 47834058006599)) (node (lf 3195139) (lf 119853613269078) (lf 3195139) (lf 3195139)) (node (lf 102263909990454) (lf 7674593216869081333786) (lf 102263909990454) (lf 102263909990454)))) (node (node (node (lf 7379382255801213173892) (lf 1053958870097805396) (lf 108862791794726) (lf 7379382255801213173892)) (node (lf 129204227498147) (lf 954857684640038952) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714443) (lf 8855355991966666555450) (lf 16040714443) (lf 16040714443)) (node (lf 3408193) (lf 7231871349203642138632) (lf 3408193) (lf 3408193))) (node (node (lf 1812127763) (lf 1008889885857480728) (lf 130855172161606) (lf 1812127763)) (node (lf 132503030833297) (lf 123151745466408) (lf 132503030833297) (lf 132503030833297)) (node (lf 1843357) (lf 8634058116775067467840) (lf 1843357) (lf 1843357)) (node (lf 3424633) (lf 7305703363693911605260) (lf 3424633) (lf 3424633))) (node (node (lf 85232590957989897410068490) (lf 8634058094784834912280) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115624272048) (lf 8855337969871575646252) (lf 106115624272048) (lf 106115624272048)) (node (lf 15772237994) (lf 1080976068271849548) (lf 15772237994) (lf 15772237994)) (node (lf 9328574504) (lf 828750302432985110) (lf 9328574504) (lf 9328574504))) (node (node (lf 123705863954585) (lf 8855274910680699322396) (lf 123705863954585) (lf 123705863954585)) (node (lf 1477224663142154308) (lf 918844280247222326) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 3195149) (lf 131949449314390) (lf 3195149) (lf 3195149)) (node (lf 128651921014838) (lf 6272631663363885400096) (lf 128651921014838) (lf 128651921014838))))) (node (node (node (node (lf 1335431) (lf 918839886160166976) (lf 7674737335355692335136) (lf 1335431)) (node (lf 6644129827) (lf 918820091662532636) (lf 6644129827) (lf 6644129827)) (node (lf 129206509461699) (lf 1053958868151468086) (lf 129206509461699) (lf 129206509461699)) (node (lf 3490073) (lf 1053965466160939104) (lf 3490073) (lf 3490073))) (node (node (lf 6346382602072256233604) (lf 1053962168901124186) (lf 7305766433879904206896) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 900822184887795752) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724066449) (lf 8412724206189379584058) (lf 114912724066449) (lf 114912724066449)) (node (lf 3375445) (lf 122054918258696) (lf 3375445) (lf 3375445))) (node (node (lf 14295474325) (lf 918817891968008216) (lf 14295474325) (lf 14295474325)) (node (lf 1396149973036711958) (lf 1080992560946429992) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 1843297) (lf 8265060189303468556360) (lf 1843297) (lf 1843297)) (node (lf 900803497418096664) (lf 828747003763834900) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 1279039888305586188) (lf 864776894657396764) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55531042054213) (lf 1026915279752052780) (lf 55531042054213) (lf 55531042054213)) (node (lf 132507192090799) (lf 8855491109851092566092) (lf 132507192090799) (lf 132507192090799)) (node (lf 9060679720) (lf 7305793441184017317910) (lf 9060679720) (lf 9060679720)))) (node (node (node (lf 9463472261) (lf 109960223178824) (lf 96768029491236) (lf 9463472261)) (node (lf 15369281669) (lf 1053928081825906716) (lf 15369281669) (lf 15369281669)) (node (lf 5436448781) (lf 1053967664244621366) (lf 5436448781) (lf 5436448781)) (node (lf 3309863) (lf 7674476113383164837896) (lf 3309863) (lf 3309863))) (node (node (lf 1433759) (lf 128652189450342) (lf 127556906319946) (lf 1433759)) (node (lf 11879702695) (lf 1053947873035026472) (lf 11879702695) (lf 11879702695)) (node (lf 5839151123) (lf 8412616123096857378880) (lf 5839151123) (lf 5839151123)) (node (lf 3408225) (lf 82472767504396) (lf 3408225) (lf 3408225))) (node (node (lf 1253401) (lf 7822320290746845429784) (lf 1253401) (lf 1253401)) (node (lf 35738356244535) (lf 7822257251347178405932) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876069) (lf 8634058121173113978952) (lf 1876069) (lf 1876069)) (node (lf 774704907143184412) (lf 7010528441314304147476) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 4228112411) (lf 774704903586414620) (lf 4228112411) (lf 4228112411)) (node (lf 125908377247941) (lf 8634103141776224976940) (lf 125908377247941) (lf 125908377247941)) (node (lf 132506722107568) (lf 1008922872817385556) (lf 132506722107568) (lf 132506722107568)) (node (lf 981879282806915079) (lf 828750302701420570) (lf 981879282806915079) (lf 981879282806915079)))) (node (node (node (lf 1237127) (lf 1053954470104891399) (lf 96768163708966) (lf 1237127)) (node (lf 10920688686960707141640) (lf 1026906485001322524) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 5302214727) (lf 8265042167208377647162) (lf 5302214727) (lf 5302214727)) (node (lf 3506487) (lf 84671522357256) (lf 3506487) (lf 3506487))) (node (node (lf 10805715085) (lf 8633778871607937433624) (lf 1044946177378304068) (lf 10805715085)) (node (lf 35737416572945) (lf 112157031759912) (lf 35737416572945) (lf 35737416572945)) (node (lf 1558295504352788506) (lf 8634031095177303195712) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3342703) (lf 87970325725196) (lf 3342703) (lf 3342703))) (node (node (lf 101715631349897) (lf 8043735262827291246616) (lf 101715631349897) (lf 101715631349897)) (node (lf 1581121) (lf 864785693300752428) (lf 1581121) (lf 1581121)) (node (lf 15638233288) (lf 954875276960628812) (lf 15638233288) (lf 15638233288)) (node (lf 1026906486007955484) (lf 111060607123476) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 53330676293663) (lf 1026906483658768412) (lf 53330676293663) (lf 53330676293663)) (node (lf 56630687948871) (lf 1053944574500094006) (lf 56630687948871) (lf 56630687948871)) (node (lf 3318163) (lf 1026943867054456918) (lf 3318163) (lf 3318163)) (node (lf 112155286749195) (lf 7010528444612839030810) (lf 112155286749195) (lf 112155286749195)))) (node (node (node (lf 1138699) (lf 116557561659476) (lf 122056931524646) (lf 1138699)) (node (lf 129205167022243) (lf 1026915279751708712) (lf 129205167022243) (lf 129205167022243)) (node (lf 1712209) (lf 954865382429720634) (lf 1712209) (lf 1712209)) (node (lf 3547567) (lf 1044926382142177288) (lf 3547567) (lf 3547567))) (node (node (lf 10403111059) (lf 1080947480969150488) (lf 15570960464) (lf 10403111059)) (node (lf 1080961229026328720) (lf 8053768232) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1008926177527169180) (lf 1008911876493148224) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3539321) (lf 104463000387596) (lf 3539321) (lf 3539321))) (node (node (lf 120409073885339) (lf 8634085116382599184408) (lf 120409073885339) (lf 120409073885339)) (node (lf 1597507) (lf 8043699245025388494892) (lf 1597507) (lf 1597507)) (node (lf 876621) (lf 981896875798642764) (lf 876621) (lf 876621)) (node (lf 109960223064104) (lf 8191075027137100775446) (lf 109960223064104) (lf 109960223064104))) (node (node (lf 123705863938201) (lf 7822284264148849655836) (lf 123705863938201) (lf 123705863938201)) (node (lf 128107132035269) (lf 1053952271081603126) (lf 128107132035269) (lf 128107132035269)) (node (lf 3162383) (lf 1026940568653824090) (lf 3162383) (lf 3162383)) (node (lf 131950724382774) (lf 6272640670563140157472) (lf 131950724382774) (lf 131950724382774)))))) (node (node (node (node (node (lf 286725) (lf 918836583665713159) (lf 7305676353091263610912) (lf 286725)) (node (lf 123708011454617) (lf 864776897207730204) (lf 123708011454617) (lf 123708011454617)) (node (lf 8560226109437932765320) (lf 981896874993221686) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 3326223) (lf 119854821326938) (lf 3326223) (lf 3326223))) (node (node (lf 1155211) (lf 125351037157387) (lf 909828291207708714) (lf 1155211)) (node (lf 1417261) (lf 102258474139688) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 1008908577555529786) (lf 62128917192781) (lf 62128917192781)) (node (lf 3162439) (lf 1044931879700398088) (lf 3162439) (lf 3162439))) (node (node (lf 46731190509573) (lf 7527046284777389129752) (lf 46731190509573) (lf 46731190509573)) (node (lf 3691405331) (lf 1026943867054456872) (lf 3691405331) (lf 3691405331)) (node (lf 53332690001999) (lf 8634103152771341254720) (lf 53332690001999) (lf 53332690001999)) (node (lf 83571943604235) (lf 1044943974596919308) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 8043492070650799079562) (lf 8855464059666025971736) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13356277955) (lf 8855355984270085161004) (lf 13356277955) (lf 13356277955)) (node (lf 827469) (lf 1008918473562914892) (lf 827469) (lf 827469)) (node (lf 9060401192) (lf 7453232285785140805654) (lf 9060401192) (lf 9060401192)))) (node (node (node (lf 1597587) (lf 1008911878707740736) (lf 15570567200) (lf 1597587)) (node (lf 1351717) (lf 918820093944234012) (lf 1351717) (lf 1351717)) (node (lf 8634058124478226456714) (lf 128649974693942) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3277083) (lf 8855491123045232099428) (lf 3277083) (lf 3277083))) (node (node (lf 1187979) (lf 123152148201483) (lf 1044943977012838448) (lf 1187979)) (node (lf 96768634421388) (lf 1008908577555300392) (lf 96768634421388) (lf 96768634421388)) (node (lf 132505178546321) (lf 1026922976467779642) (lf 132505178546321) (lf 132505178546321)) (node (lf 3539285) (lf 6124985642184786214924) (lf 3539285) (lf 3539285))) (node (node (lf 30238650343447) (lf 7527109335172172431384) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638576050203) (lf 900814488306368556) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321425) (lf 918844283200045128) (lf 15101321425) (lf 15101321425)) (node (lf 1008889888475185176) (lf 6125039689778361270292) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 88521223348365) (lf 1008892084880736284) (lf 88521223348365) (lf 88521223348365)) (node (lf 112713432342723) (lf 8412697176895033917484) (lf 112713432342723) (lf 112713432342723)) (node (lf 1080995317913600174) (lf 1053958868151484500) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 94567328563244) (lf 108861718052886) (lf 94567328563244) (lf 94567328563244)))) (node (node (node (lf 11074117765) (lf 1053952273028038728) (lf 108862657576996) (lf 11074117765)) (node (lf 30239724199971) (lf 8634058096983858167836) (lf 30239724199971) (lf 30239724199971)) (node (lf 112713566560397) (lf 128650914381878) (lf 112713566560397) (lf 112713566560397)) (node (lf 3244331) (lf 81372987424776) (lf 3244331) (lf 3244331))) (node (node (lf 1140957193) (lf 131950456012912) (lf 130857454469230) (lf 1140957193)) (node (lf 16040452267) (lf 981894675969933352) (lf 16040452267) (lf 16040452267)) (node (lf 186922681532436) (lf 918839882871832640) (lf 186922681532436) (lf 186922681532436)) (node (lf 3309923) (lf 828747003226963980) (lf 3309923) (lf 3309923))) (node (node (lf 1261025489527685140) (lf 900803495203504152) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 96111964126363120197550110) (lf 837764095536480300) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15571132580) (lf 8855446071655795523656) (lf 15571132580) (lf 15571132580)) (node (lf 837755296490422283) (lf 96766955749396) (lf 837755296490422283) (lf 837755296490422283))) (node (node (lf 10805829787) (lf 8633850931400998748188) (lf 10805829787) (lf 10805829787)) (node (lf 8412634141899923931268) (lf 94566053888044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 3080313) (lf 1053958868151615572) (lf 3080313) (lf 3080313)) (node (lf 1026915279751708683) (lf 8191075029336124031002) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 40133852274697) (lf 1080976068271767563) (lf 127555698212902) (lf 40133852274697)) (node (lf 1400875) (lf 1053928082765594652) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 7822338323837052616762) (lf 7449862223) (lf 7449862223)) (node (lf 3506491) (lf 828750301493461000) (lf 3506491) (lf 3506491))) (node (node (lf 14026940553) (lf 837753097467265048) (lf 130855037943876) (lf 14026940553)) (node (lf 91882494649641645491191824) (lf 981901273039798312) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122060489179290) (lf 1026926274868330560) (lf 122060489179290) (lf 122060489179290)) (node (lf 3424627) (lf 91268860657676) (lf 3424627) (lf 3424627))) (node (node (lf 828750302635262088) (lf 954846691940007960) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1441187619047604256) (lf 7822320301741961707564) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181459531) (lf 8855392030659290234956) (lf 7181459531) (lf 7181459531)) (node (lf 1053928084040663068) (lf 5903651740395191353366) (lf 1053928084040663068) (lf 1053928084040663068))) (node (node (lf 53330676293649) (lf 7527109337371195686940) (lf 53330676293649) (lf 53330676293649)) (node (lf 113263121064070) (lf 105558888153142) (lf 113263121064070) (lf 113263121064070)) (node (lf 3383707) (lf 1053967664244621398) (lf 3383707) (lf 3383707)) (node (lf 125351036895239) (lf 7674701303260138422298) (lf 125351036895239) (lf 125351036895239))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008908580172857402) (lf 936849888300892192) (lf 77978150488493595035746308)) (node (lf 8265006124671624773784) (lf 7527172387765978988572) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1663051) (lf 1053954470104891446) (lf 1663051) (lf 1663051)) (node (lf 3162391) (lf 1026943867188707424) (lf 3162391) (lf 3162391))) (node (node (lf 1155085) (lf 9060679766) (lf 8781505956480817807402) (lf 1155085)) (node (lf 24741897609229) (lf 5771804712) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858317001) (lf 1080966172667199546) (lf 114912858317001) (lf 114912858317001)) (node (lf 3408201) (lf 1044942874816839688) (lf 3408201) (lf 3408201))) (node (node (lf 10268876947) (lf 8412490000317058220056) (lf 10268876947) (lf 10268876947)) (node (lf 1507492) (lf 123153356161064) (lf 1507492) (lf 1507492)) (node (lf 12913148743045081579550) (lf 1080969471202213952) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 702645113813434392) (lf 5903633724897170210836) (lf 702645113813434392) (lf 702645113813434392))) (node (node (lf 1286173) (lf 83570937610264) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 8265096202707324796972) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 1026932872072429644) (lf 1957999) (lf 1957999)) (node (lf 125353386082344) (lf 7305703369191469744150) (lf 125353386082344) (lf 125353386082344)))) (node (node (node (lf 1409359877) (lf 105559961894923) (lf 1044926384021225508) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 954848889755303964) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921925) (lf 1053962166686400566) (lf 44535388921925) (lf 44535388921925)) (node (lf 3178785) (lf 131949449314406) (lf 3178785) (lf 3178785))) (node (node (lf 1695889) (lf 1080987064931844192) (lf 122057602613296) (lf 1695889)) (node (lf 7449485359) (lf 102262634922024) (lf 7449485359) (lf 7449485359)) (node (lf 8855378520966094717072) (lf 1053944574500454458) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3359067) (lf 7305577262904345001996) (lf 3359067) (lf 3359067))) (node (node (lf 84023517546408279781031942) (lf 8855274908481676066840) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11584834533905444192282) (lf 1008900880973873196) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123709957996704) (lf 8634031099575349706824) (lf 123709957996704) (lf 123709957996704)) (node (lf 1053925885017407512) (lf 7231844334202947633172) (lf 1053925885017407512) (lf 1053925885017407512))) (node (node (lf 720662262378037388) (lf 85769960357916) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907840311491) (lf 981879284820557868) (lf 125907840311491) (lf 125907840311491)) (node (lf 132507192074449) (lf 8634058127770183745620) (lf 132507192074449) (lf 132507192074449)) (node (lf 918828887084204039) (lf 114359276273686) (lf 918828887084204039) (lf 918828887084204039)))) (node (node (node (lf 13221798021) (lf 954875280248963148) (lf 7010528451209908797478) (lf 13221798021)) (node (lf 11208507526) (lf 1008892085283848220) (lf 11208507526) (lf 11208507526)) (node (lf 14027432077) (lf 8043645209526441345082) (lf 14027432077) (lf 14027432077)) (node (lf 3178801) (lf 7305586267904576503816) (lf 3178801) (lf 3178801))) (node (node (lf 2214731785) (lf 702645108377616408) (lf 108864402407486) (lf 2214731785)) (node (lf 1450033) (lf 1053952271081603112) (lf 1450033) (lf 1450033)) (node (lf 1540282755446358086) (lf 8633995066380284166208) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 3457383) (lf 84671790792716) (lf 3457383) (lf 3457383))) (node (node (lf 88520954929301) (lf 7822338305145354944536) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115691405471) (lf 7379562415175108132908) (lf 106115691405471) (lf 106115691405471)) (node (lf 61029808136231) (lf 8855464086054305038408) (lf 61029808136231) (lf 61029808136231)) (node (lf 918820094950866972) (lf 7453367392674450538516) (lf 918820094950866972) (lf 918820094950866972))) (node (node (lf 10671579287) (lf 864776894657511452) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 864793387331960886) (lf 1630279) (lf 1630279)) (node (lf 16040845503) (lf 1053958869091172436) (lf 16040845503) (lf 16040845503)) (node (lf 1080958477629521964) (lf 7305649328194964455450) (lf 1080958477629521964) (lf 1080958477629521964)))) (node (node (node (lf 79791760605864921497911300) (lf 1026937272333533268) (lf 107763280150566) (lf 79791760605864921497911300)) (node (lf 102816082665643) (lf 864785690750451752) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040730831) (lf 8412634134196832010298) (lf 16040730831) (lf 16040730831)) (node (lf 3309887) (lf 1044925282630533128) (lf 3309887) (lf 3309887))) (node (node (lf 1204243) (lf 954846689523728408) (lf 1044949476047454278) (lf 1204243)) (node (lf 132504104607919) (lf 1080980466318344232) (lf 132504104607919) (lf 132504104607919)) (node (lf 1794205) (lf 105561170034752) (lf 1794205) (lf 1794205)) (node (lf 3252619) (lf 7453250294686092181516) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 1080947480969527320) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691323553) (lf 8412616112101741101100) (lf 106115691323553) (lf 106115691323553)) (node (lf 15973834954) (lf 1026932871938097228) (lf 15973834954) (lf 15973834954)) (node (lf 85771236081692) (lf 6493947550754970746902) (lf 85771236081692) (lf 85771236081692))) (node (node (lf 88521357631641) (lf 8412553052910864777244) (lf 88521357631641) (lf 88521357631641)) (node (lf 40136939708425) (lf 1053947873035026486) (lf 40136939708425) (lf 40136939708425)) (node (lf 3260681) (lf 131948912361558) (lf 3260681) (lf 3260681)) (node (lf 9060532278) (lf 108861986488346) (lf 9060532278) (lf 9060532278))))) (node (node (node (node (lf 1335429) (lf 102263642062906) (lf 104464342564896) (lf 1335429)) (node (lf 2617548835) (lf 8855337961075482624028) (lf 2617548835) (lf 2617548835)) (node (lf 129206509478091) (lf 981901273039798326) (lf 129206509478091) (lf 129206509478091)) (node (lf 3293463) (lf 1053965465221382240) (lf 3293463) (lf 3293463))) (node (node (lf 81000834017446539126980612) (lf 1026940568519524363) (lf 882806693846089776) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 128649974431784) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353743) (lf 8634058113476532584506) (lf 132506252353743) (lf 132506252353743)) (node (lf 3260747) (lf 111059801817096) (lf 3260747) (lf 3260747))) (node (node (lf 10268876933) (lf 774702706844860440) (lf 10268876933) (lf 10268876933)) (node (lf 30239992635415) (lf 125352379449384) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967070927) (lf 7822338331533634011208) (lf 14967070927) (lf 14967070927)) (node (lf 83571943850008) (lf 82473304375316) (lf 83571943850008) (lf 83571943850008))) (node (node (lf 18143888187405) (lf 774704900767809564) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042021443) (lf 8855392013067104190508) (lf 55531042021443) (lf 55531042021443)) (node (lf 13503521126143398363182) (lf 1053954470105104460) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 128652189450280) (lf 936849887629803542) (lf 128652189450280) (lf 128652189450280)))) (node (node (node (lf 2483134469) (lf 105562176946240) (lf 93469494558756) (lf 2483134469)) (node (lf 15369281699) (lf 981870486714236956) (lf 15369281699) (lf 15369281699)) (node (lf 42336231399437) (lf 1053965465221333046) (lf 42336231399437) (lf 42336231399437)) (node (lf 3178789) (lf 5903588682303826657288) (lf 3178789) (lf 3178789))) (node (node (lf 1302663) (lf 125353386246244) (lf 13154844740) (lf 1302663)) (node (lf 7449468967) (lf 981890277923356712) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 1080966173204283450) (lf 5839167571) (lf 5839167571)) (node (lf 3318163) (lf 7231799293808627335180) (lf 3318163) (lf 3318163))) (node (node (lf 83573018345606) (lf 8633941001194523066392) (lf 83573018345606) (lf 83573018345606)) (node (lf 104466155389082) (lf 94566053494828) (lf 104466155389082) (lf 104466155389082)) (node (lf 6913024067) (lf 1053952271081717832) (lf 6913024067) (lf 6913024067)) (node (lf 85770966990876) (lf 7305658332095684329492) (lf 85770966990876) (lf 85770966990876))) (node (node (lf 4228128799) (lf 7379472334386467536924) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342661) (lf 8855446056262632734764) (lf 112713432342661) (lf 112713432342661)) (node (lf 132507124957392) (lf 1008922871609426004) (lf 132507124957392) (lf 132507124957392)) (node (lf 954857688331354156) (lf 6125039693076896153626) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 319495) (lf 1026932871938015239) (lf 1044928583178731558) (lf 319495)) (node (lf 22542605918217) (lf 1026906483793362972) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465223) (lf 864793391090106426) (lf 5436465223) (lf 5436465223)) (node (lf 3359031) (lf 6125012661583527231496) (lf 3359031) (lf 3359031))) (node (node (lf 5436088337) (lf 7822122132363240767512) (lf 15570812990) (lf 5436088337)) (node (lf 62125695672361) (lf 981896874993221672) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232909840411) (lf 8043735284817523802176) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244399) (lf 7010483400919983849484) (lf 3244399) (lf 3244399))) (node (node (lf 88520954912905) (lf 918817893713018904) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819325103) (lf 8043645201829859950636) (lf 12819325103) (lf 12819325103)) (node (lf 132506789388489) (lf 8855491107652069310536) (lf 132506789388489) (lf 132506789388489)) (node (lf 981870489734168604) (lf 7674737328758622568468) (lf 981870489734168604) (lf 981870489734168604))) (node (node (lf 14966579351) (lf 85767678771228) (lf 14966579351) (lf 14966579351)) (node (lf 56630151028807) (lf 981886979388424246) (lf 56630151028807) (lf 56630151028807)) (node (lf 3227907) (lf 1053962166686400598) (lf 3227907) (lf 3227907)) (node (lf 109960223064118) (lf 91269800181786) (lf 109960223064118) (lf 109960223064118)))) (node (node (node (lf 900799099506311300) (lf 1053958870366240852) (lf 111061815083046) (lf 900799099506311300)) (node (lf 129205167038635) (lf 94563771711528) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972615) (lf 918836586618650682) (lf 14966972615) (lf 14966972615)) (node (lf 3440961) (lf 7305658325498614562824) (lf 3440961) (lf 3440961))) (node (node (lf 5570224147) (lf 1026904284635398168) (lf 122059347443786) (lf 5570224147)) (node (lf 132504104607889) (lf 125351037157416) (lf 132504104607889) (lf 132504104607889)) (node (lf 1745101) (lf 8855419045659984740416) (lf 1745101) (lf 1745101)) (node (lf 3449251) (lf 96766418878476) (lf 3449251) (lf 3449251))) (node (node (lf 87421711769747) (lf 8855419023669752184856) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115624272032) (lf 900814491527741484) (lf 106115624272032) (lf 106115624272032)) (node (lf 130857655943338) (lf 112158239801420) (lf 130857655943338) (lf 130857655943338)) (node (lf 102263641554984) (lf 7010483406417541988374) (lf 102263641554984) (lf 102263641554984))) (node (node (lf 123708011454623) (lf 837755300651417628) (lf 123708011454623) (lf 123708011454623)) (node (lf 1477224663142137864) (lf 954873077803057206) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 3244301) (lf 8412724223781565628506) (lf 3244301) (lf 3244301)) (node (lf 128649974431755) (lf 6493992592248802672672) (lf 128649974431755) (lf 128649974431755))))) (node (node (node (node (lf 1597575) (lf 954868683179196480) (lf 108862389141536) (lf 1597575)) (node (lf 11208532131) (lf 8412634117704157593628) (lf 11208532131) (lf 11208532131)) (node (lf 129207314800843) (lf 1080980466318344246) (lf 129207314800843) (lf 129207314800843)) (node (lf 3522841) (lf 1080987063925211232) (lf 3522841) (lf 3522841))) (node (node (lf 7526974222789667537028) (lf 119855828107354) (lf 1044939578966261808) (lf 7526974222789667537028)) (node (lf 792728653582860428) (lf 918836583665713192) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353741) (lf 1008908577958264890) (lf 132506252353741) (lf 132506252353741)) (node (lf 3391829) (lf 15570370568) (lf 3391829) (lf 3391829))) (node (node (lf 14295408773) (lf 1026904284635512856) (lf 14295408773) (lf 14295408773)) (node (lf 1396146124410372118) (lf 128650914381864) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 53332689952801) (lf 8412634141893413404744) (lf 53332689952801) (lf 53332689952801)) (node (lf 918817895927611416) (lf 7010456383720266088468) (lf 918817895927611416) (lf 918817895927611416))) (node (node (lf 88521223397525) (lf 900805692213231644) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042086981) (lf 94564845797420) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175194319) (lf 1053954471044661324) (lf 16175194319) (lf 16175194319)) (node (lf 9329115176) (lf 7453367393773962166294) (lf 9329115176) (lf 9329115176)))) (node (node (node (lf 10000343173) (lf 981894679258415176) (lf 1044931881579446308) (lf 10000343173)) (node (lf 1026915284114751620) (lf 1080949679992782876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082885) (lf 1080989262411497526) (lf 114912724082885) (lf 114912724082885)) (node (lf 3326247) (lf 76974940848136) (lf 3326247) (lf 3326247))) (node (node (lf 1695903) (lf 131950724382822) (lf 13960151120) (lf 1695903)) (node (lf 12819243183) (lf 105561169854504) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 8633977051981774651456) (lf 1744981) (lf 1744981)) (node (lf 3440993) (lf 6051225687487578062860) (lf 3440993) (lf 3440993))) (node (node (lf 18143619768341) (lf 900803494129762328) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356244511) (lf 837764094462738476) (lf 35738356244511) (lf 35738356244511)) (node (lf 6778806341) (lf 8855419050058031251528) (lf 6778806341) (lf 6778806341)) (node (lf 85770967105564) (lf 7231889370199221420052) (lf 85770967105564) (lf 85770967105564))) (node (node (lf 6375596059) (lf 8043555121041219354652) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289221) (lf 8855464070661142249516) (lf 117111747289221) (lf 117111747289221)) (node (lf 811059) (lf 1026937270118940756) (lf 811059) (lf 811059)) (node (lf 981879286095626284) (lf 7010483408616565243930) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 1368199) (lf 1053954472051294284) (lf 1044931881713664038) (lf 1368199)) (node (lf 1333091880732508196) (lf 1053928081826037788) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6375989323) (lf 8412616119798322495546) (lf 6375989323) (lf 6375989323)) (node (lf 3522871) (lf 6051252706886319079432) (lf 3522871) (lf 3522871))) (node (node (lf 11879456909) (lf 8855139800492854706200) (lf 114362363281476) (lf 11879456909)) (node (lf 62126769446953) (lf 1053954470104891432) (lf 62126769446953) (lf 62126769446953)) (node (lf 14967070923) (lf 8855392024062220468288) (lf 14967070923) (lf 14967070923)) (node (lf 3457393) (lf 6272631652368769122316) (lf 3457393) (lf 3457393))) (node (node (lf 6789122479188201341064) (lf 8265096191712208519192) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738356162593) (lf 8633941012189639344172) (lf 35738356162593) (lf 35738356162593)) (node (lf 16108036296) (lf 8265096220299510841420) (lf 16108036296) (lf 16108036296)) (node (lf 1026906486276390940) (lf 114359142055956) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 35736342732825) (lf 1053928081825644572) (lf 35736342732825) (lf 35736342732825)) (node (lf 98530627489893313900199942) (lf 1080966172666970166) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 3449251) (lf 1053965465221333078) (lf 3449251) (lf 3449251)) (node (lf 116557292929078) (lf 7453250302382673575962) (lf 116557292929078) (lf 116557292929078)))) (node (node (node (lf 106507) (lf 119855827861590) (lf 15570616358) (lf 106507)) (node (lf 6862972516324592599178) (lf 94564845453352) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750412365) (lf 8634031091878768312378) (lf 53331750412365) (lf 53331750412365)) (node (lf 3178821) (lf 6494019600652427411464) (lf 3178821) (lf 3178821))) (node (node (lf 84672462880915) (lf 83570937102360) (lf 15571075166) (lf 84672462880915)) (node (lf 1080969475564880016) (lf 1008926169741606952) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1826911) (lf 8634085138372831739968) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 7305793435686459179020) (lf 3187075) (lf 3187075))) (node (node (lf 102815008776339) (lf 8855446045267516456984) (lf 102815008776339) (lf 102815008776339)) (node (lf 4765294659) (lf 8265060173910305767468) (lf 4765294659) (lf 4765294659)) (node (lf 876589) (lf 8634058123372137234508) (lf 876589) (lf 876589)) (node (lf 109955994943499) (lf 6272631657866327261206) (lf 109955994943499) (lf 109955994943499))) (node (node (lf 106113677893777) (lf 864776896133988380) (lf 106113677893777) (lf 106113677893777)) (node (lf 128106595131529) (lf 1080973869248479286) (lf 128106595131529) (lf 128106595131529)) (node (lf 3211535) (lf 8634103167064992415834) (lf 3211535) (lf 3211535)) (node (lf 9060679734) (lf 6494001599448057430048) (lf 9060679734) (lf 9060679734)))))) (node (node (node (node (node (lf 548869) (lf 918836583665713163) (lf 828759099197227040) (lf 548869)) (node (lf 123708011454609) (lf 8633941003393546321948) (lf 123708011454609) (lf 123708011454609)) (node (lf 1044945627757707400) (lf 1008918473160097846) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 3195157) (lf 8855491117547673960538) (lf 3195157) (lf 3195157))) (node (node (lf 1269899) (lf 6845808651) (lf 12349423658) (lf 1269899)) (node (lf 26941055131685) (lf 109955995058216) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 1026922976333447226) (lf 62128917192777) (lf 62128917192777)) (node (lf 3211591) (lf 12349145096) (lf 3211591) (lf 3211591))) (node (node (lf 10182728842672787832836) (lf 7822194189957278826520) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3959840803) (lf 123152148201512) (lf 3959840803) (lf 3959840803)) (node (lf 53332690001951) (lf 8855464081656258527296) (lf 53332690001951) (lf 53332690001951)) (node (lf 85770966892555) (lf 122055186694156) (lf 85770966892555) (lf 85770966892555))) (node (node (lf 8043618172539944263818) (lf 1026904285978066968) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13624713411) (lf 918828890037256236) (lf 13624713411) (lf 13624713411)) (node (lf 827437) (lf 8634085144969901506636) (lf 827437) (lf 827437)) (node (lf 119855827861544) (lf 91269531746326) (lf 119855827861544) (lf 119855827861544)))) (node (node (node (lf 1597603) (lf 1026926277217255488) (lf 6272640672762163413028) (lf 1597603)) (node (lf 24741763391493) (lf 954848888681562140) (lf 24741763391493) (lf 24741763391493)) (node (lf 8634058123378647646346) (lf 131948912230454) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3391773) (lf 1053967665184194660) (lf 3391773) (lf 3391773))) (node (node (lf 1187975) (lf 1053965465221332999) (lf 111062486171696) (lf 1187975)) (node (lf 3288719403) (lf 1026922976333217832) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353681) (lf 8634103149472806371386) (lf 132506252353681) (lf 132506252353681)) (node (lf 3359063) (lf 6272559594774731063308) (lf 3359063) (lf 3359063))) (node (node (lf 47832447000599) (lf 8264979098121896673304) (lf 47832447000599) (lf 47832447000599)) (node (lf 1414164371814629418) (lf 918828887084285996) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101321377) (lf 954873077937373256) (lf 15101321377) (lf 15101321377)) (node (lf 83571944243224) (lf 6272613642368306118676) (lf 83571944243224) (lf 83571944243224))) (node (node (lf 10805813397) (lf 1026906483658653724) (lf 10805813397) (lf 10805813397)) (node (lf 117111478853827) (lf 981879283612598316) (lf 117111478853827) (lf 117111478853827)) (node (lf 1974385) (lf 1080980466318360660) (lf 1974385) (lf 1974385)) (node (lf 837764098019508268) (lf 1044943975268007958) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 13221601413) (lf 1053952273296474184) (lf 114360215797796) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 8855419025868775440412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980237) (lf 131949449314358) (lf 13758980237) (lf 13758980237)) (node (lf 3260715) (lf 5682272789415183171592) (lf 3260715) (lf 3260715))) (node (node (lf 2214731789) (lf 131950724448368) (lf 7305793463174249873470) (lf 2214731789)) (node (lf 12819226791) (lf 1008916274136809512) (lf 12819226791) (lf 12819226791)) (node (lf 14295802005) (lf 8043699256020504772672) (lf 14295802005) (lf 14295802005)) (node (lf 3391845) (lf 7010456379322219577356) (lf 3391845) (lf 3391845))) (node (node (lf 1261021641035644936) (lf 8633977029991542095896) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11732417495893935505438) (lf 8633913990591875072044) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 127558718357668) (lf 1008916275747618888) (lf 127558718357668) (lf 127558718357668)) (node (lf 837755301926486044) (lf 1044931880505704468) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 10805829783) (lf 8855211860285916020764) (lf 10805829783) (lf 10805829783)) (node (lf 8412670170696942895236) (lf 8855491092258906521644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1958111) (lf 1080980466318491732) (lf 1958111) (lf 1958111)) (node (lf 1053936877918584839) (lf 6272631660065350516762) (lf 1053936877918584839) (lf 1053936877918584839)))) (node (node (node (lf 40134926082057) (lf 112159246712908) (lf 7305793449980110340134) (lf 40134926082057)) (node (lf 58827831877675) (lf 1080949680529866780) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 918836584336949306) (lf 14027448523) (lf 14027448523)) (node (lf 3522875) (lf 87970057289736) (lf 3522875) (lf 3522875))) (node (node (lf 11879587985) (lf 864774695634141208) (lf 111063962566726) (lf 11879587985)) (node (lf 91882494649641645491159056) (lf 1008922871206674472) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1843419) (lf 105559962075200) (lf 1843419) (lf 1843419)) (node (lf 3473779) (lf 1044926382410612748) (lf 3473779) (lf 3473779))) (node (node (lf 1269787) (lf 981868287690981400) (lf 1269787) (lf 1269787)) (node (lf 175926222913568) (lf 900814489246040108) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181459499) (lf 954875279242330188) (lf 7181459499) (lf 7181459499)) (node (lf 1080949681536499740) (lf 6051225692985136201750) (lf 1080949681536499740) (lf 1080949681536499740))) (node (node (lf 87045020344130017658339344) (lf 837755298369716252) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 113263053914246) (lf 981890277923356726) (lf 113263053914246) (lf 113263053914246)) (node (lf 3178761) (lf 1080989262411497558) (lf 3178761) (lf 3178761)) (node (lf 125353386082358) (lf 7305793443383040573466) (lf 125353386082358) (lf 125353386082358))))) (node (node (node (node (lf 1106053) (lf 102261426962443) (lf 12349341728) (lf 1106053)) (node (lf 8265006124671624773776) (lf 7822320292945868685340) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 58829979623499) (lf 1080976068271767606) (lf 58829979623499) (lf 58829979623499)) (node (lf 3211543) (lf 8634103170363527299168) (lf 3211543) (lf 3211543))) (node (node (lf 42334217805837) (lf 9329115222) (lf 7674737340853250474026) (lf 42334217805837)) (node (lf 3020251149) (lf 119852807667752) (lf 3020251149) (lf 3020251149)) (node (lf 132505178595533) (lf 102262635151418) (lf 132505178595533) (lf 132505178595533)) (node (lf 3457353) (lf 108860778528776) (lf 3457353) (lf 3457353))) (node (node (lf 10537312403) (lf 774702705636900888) (lf 10537312403) (lf 10537312403)) (node (lf 1507476) (lf 125351171489832) (lf 1507476) (lf 1507476)) (node (lf 15101321435) (lf 105561170165824) (lf 15101321435) (lf 15101321435)) (node (lf 702645114081869848) (lf 6124994653782087483412) (lf 702645114081869848) (lf 702645114081869848))) (node (node (lf 18143888236565) (lf 8855491081263790243864) (lf 18143888236565) (lf 18143888236565)) (node (lf 42336097181763) (lf 8412670155297269645356) (lf 42336097181763) (lf 42336097181763)) (node (lf 62129856929895) (lf 8634103159368411021388) (lf 62129856929895) (lf 62129856929895)) (node (lf 125353654517800) (lf 96767089967126) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 2483101701) (lf 1053947873035026439) (lf 6494019616045590200356) (lf 2483101701)) (node (lf 10773348921001831055364) (lf 8634031075386093895708) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436448843) (lf 1080983764853276726) (lf 5436448843) (lf 5436448843)) (node (lf 3211553) (lf 1080992561483350122) (lf 3211553) (lf 3211553))) (node (node (lf 1302667) (lf 123154362990688) (lf 15570698288) (lf 1302667)) (node (lf 3154468903) (lf 918839882200645672) (lf 3154468903) (lf 3154468903)) (node (lf 8855446076609906966672) (lf 102262635282490) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3391835) (lf 81373255860236) (lf 3391835) (lf 3391835))) (node (node (lf 87421443301523) (lf 837753101628162072) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015911211163) (lf 1026915279751790636) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913040483) (lf 8855392028460266979400) (lf 6913040483) (lf 6913040483)) (node (lf 1080947482513244184) (lf 7305631310497920057364) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 1302559) (lf 774704901438930972) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 8412724198492798189612) (lf 125908377182403) (lf 125908377182403)) (node (lf 132507192074417) (lf 8855419056655101018196) (lf 132507192074417) (lf 132507192074417)) (node (lf 918828887084204043) (lf 122055857782806) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 1105927) (lf 112159246434380) (lf 7453250308979743342630) (lf 1105927)) (node (lf 11678310534) (lf 8634085118581622439964) (lf 11678310534) (lf 11678310534)) (node (lf 13758931085) (lf 8412580091001303466042) (lf 13758931085) (lf 13758931085)) (node (lf 3211569) (lf 82472499068936) (lf 3211569) (lf 3211569))) (node (node (lf 3288473609) (lf 6862891440528599253016) (lf 111063425695806) (lf 3288473609)) (node (lf 35737416622121) (lf 109959216431144) (lf 35737416622121) (lf 35737416622121)) (node (lf 1540282755446358038) (lf 8855355995265201438784) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 3309933) (lf 6125039685380314759180) (lf 3309933) (lf 3309933))) (node (node (lf 101715094462613) (lf 918817892639277080) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575611) (lf 7527136367765052981292) (lf 12953575611) (lf 12953575611)) (node (lf 1612349146651181094) (lf 1026930674257133640) (lf 1612349146651181094) (lf 1612349146651181094)) (node (lf 918820095219302428) (lf 107762072190996) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 12819095707) (lf 900805692213346332) (lf 12819095707) (lf 12819095707)) (node (lf 43435608825923) (lf 918836583665713206) (lf 43435608825923) (lf 43435608825923)) (node (lf 15973728446) (lf 1080980466855444564) (lf 15973728446) (lf 15973728446)) (node (lf 94567060668460) (lf 6272640667264605274138) (lf 94567060668460) (lf 94567060668460)))) (node (node (node (lf 110511187435657) (lf 116557293076564) (lf 7453376409769309945894) (lf 110511187435657)) (node (lf 129204361732267) (lf 900814488306286632) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893198023) (lf 918836585410691130) (lf 13893198023) (lf 13893198023)) (node (lf 3350935) (lf 6272640657369000624136) (lf 3350935) (lf 3350935))) (node (node (lf 1543675923) (lf 83568655400984) (lf 122059079008326) (lf 1543675923)) (node (lf 106114751766673) (lf 116556286296104) (lf 106114751766673) (lf 106114751766673)) (node (lf 1843413) (lf 8265123235300205346880) (lf 1843413) (lf 1843413)) (node (lf 3375481) (lf 93467883945996) (lf 3375481) (lf 3375481))) (node (node (lf 85231410240267290920763402) (lf 83570937479192) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115288670369) (lf 900814490319781932) (lf 106115288670369) (lf 106115288670369)) (node (lf 15973834922) (lf 112157031841868) (lf 15973834922) (lf 15973834922)) (node (lf 94567060045864) (lf 7010456384819777716246) (lf 94567060045864) (lf 94567060045864))) (node (node (lf 106113677910173) (lf 837755299443458076) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120453641) (lf 1080969471201902646) (lf 44535120453641) (lf 44535120453641)) (node (lf 3293449) (lf 8053899350) (lf 3293449) (lf 3293449)) (node (lf 6845546507) (lf 122056126218266) (lf 6845546507) (lf 6845546507))))) (node (node (node (node (lf 1597573) (lf 102263910498362) (lf 7305793446681575456800) (lf 1597573)) (node (lf 2885984291) (lf 900805695434719260) (lf 2885984291) (lf 2885984291)) (node (lf 129206375243971) (lf 1008922871206674486) (lf 129206375243971) (lf 129206375243971)) (node (lf 3326231) (lf 1080987063388258400) (lf 3326231) (lf 3326231))) (node (node (lf 95118293082253) (lf 1026940571136852058) (lf 936849889374634032) (lf 95118293082253)) (node (lf 97318390292621) (lf 8053506088) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556937) (lf 8855419042361449857082) (lf 123709085556937) (lf 123709085556937)) (node (lf 3293515) (lf 114358336749576) (lf 3293515) (lf 3293515))) (node (node (lf 14295441557) (lf 837753097467379736) (lf 14295441557) (lf 14295441557)) (node (lf 34638307581975) (lf 128649974825000) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967070879) (lf 918844280918343752) (lf 14967070879) (lf 14967070879)) (node (lf 837753102634795032) (lf 6125012668180596998164) (lf 837753102634795032) (lf 837753102634795032))) (node (node (lf 1279039888305635348) (lf 85765531172892) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 46734412161093) (lf 954857687056285740) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175194347) (lf 1080976068271980620) (lf 16175194347) (lf 16175194347)) (node (lf 131950455947304) (lf 12349259798) (lf 131950455947304) (lf 131950455947304)))) (node (node (node (lf 4630618117) (lf 918844284475113544) (lf 1044928583044513828) (lf 4630618117)) (node (lf 11611185285) (lf 1026906483659030556) (lf 11611185285) (lf 11611185285)) (node (lf 5436448837) (lf 1080987063388209206) (lf 5436448837) (lf 5436448837)) (node (lf 3195173) (lf 6272523563778688778248) (lf 3195173) (lf 3195173))) (node (node (lf 1433735) (lf 125353654681700) (lf 13289062470) (lf 1433735)) (node (lf 7449600047) (lf 1008911876090232872) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 7527172407557188288576) (lf 6107603027) (lf 6107603027)) (node (lf 3342687) (lf 7453160222693544607756) (lf 3342687) (lf 3342687))) (node (node (lf 86871620378758) (lf 8855301930079440338968) (lf 86871620378758) (lf 86871620378758)) (node (lf 12550750362) (lf 7379535393577343860780) (lf 12550750362) (lf 12550750362)) (node (lf 6913024035) (lf 109959216545864) (lf 6913024035) (lf 6913024035)) (node (lf 85771235426332) (lf 91269397528596) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 6375612447) (lf 7527046286976412385308) (lf 6375612447) (lf 6375612447)) (node (lf 125908377215173) (lf 1008900882584829996) (lf 125908377215173) (lf 125908377215173)) (node (lf 132507124957360) (lf 8634085149367948017748) (lf 132507124957360) (lf 132507124957360)) (node (lf 94563771711495) (lf 6272613645666841002010) (lf 94563771711495) (lf 94563771711495)))) (node (node (node (lf 581639) (lf 1026932871938015243) (lf 8781415882289246978086) (lf 581639)) (node (lf 26940786663433) (lf 8634103132980131954716) (lf 26940786663433) (lf 26940786663433)) (node (lf 6376005711) (lf 7527172404258653405242) (lf 6376005711) (lf 6376005711)) (node (lf 3408183) (lf 6272586614173472079880) (lf 3408183) (lf 3408183))) (node (node (lf 5436219409) (lf 8412417942723020161048) (lf 108864805060676) (lf 5436219409)) (node (lf 62126769446957) (lf 1008918473160097832) (lf 62126769446957) (lf 62126769446957)) (node (lf 1558297154224275530) (lf 8412670166292385923136) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3285391) (lf 7231844329804901122060) (lf 3285391) (lf 3285391))) (node (node (lf 101715631349909) (lf 8855355973274968883224) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819325087) (lf 8265006130714777223212) (lf 12819325087) (lf 12819325087)) (node (lf 16108036324) (lf 1053952272021405768) (lf 16108036324) (lf 16108036324)) (node (lf 981870490002604060) (lf 108861583835156) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 14966841503) (lf 981870486713974812) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 1008908577555300406) (lf 56630687899719) (lf 56630687899719)) (node (lf 3260675) (lf 1080983764853276758) (lf 3260675) (lf 3260675)) (node (lf 112155286749191) (lf 6494019610548032061466) (lf 112155286749191) (lf 112155286749191)))) (node (node (node (lf 900803497552822404) (lf 1080980467862077524) (lf 1044946175365038118) (lf 900803497552822404)) (node (lf 129204361715875) (lf 981879282806915112) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040714439) (lf 954865381355978810) (lf 16040714439) (lf 16040714439)) (node (lf 3506497) (lf 7674593206973476683784) (lf 3506497) (lf 3506497))) (node (node (lf 10134659219) (lf 83569729142808) (lf 15570911306) (lf 10134659219)) (node (lf 864788446912544912) (lf 128649974693928) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1745053) (lf 981890279936835648) (lf 1745053) (lf 1745053)) (node (lf 3473785) (lf 1044931879968833548) (lf 3473785) (lf 3473785))) (node (node (lf 102815008792731) (lf 981868289704280088) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115624206496) (lf 7822338316140471222316) (lf 106115624206496) (lf 106115624206496)) (node (lf 925803) (lf 8265123241897275113548) (lf 925803) (lf 925803)) (node (lf 102263909990440) (lf 7305631311597431685142) (lf 102263909990440) (lf 102263909990440))) (node (node (lf 88521223381137) (lf 7379562406379015110684) (lf 88521223381137) (lf 88521223381137)) (node (lf 128107132035271) (lf 109956934729782) (lf 128107132035271) (lf 128107132035271)) (node (lf 3260685) (lf 1008926170144309338) (lf 3260685) (lf 3260685)) (node (lf 128652189450294) (lf 7305649331493499338784) (lf 128652189450294) (lf 128652189450294))))) (node (node (node (node (lf 1204363) (lf 954868683447631936) (lf 1044943975939096608) (lf 1204363)) (node (lf 11476967587) (lf 918820092736274460) (lf 11476967587) (lf 11476967587)) (node (lf 129207314768067) (lf 116556286296118) (lf 129207314768067) (lf 129207314768067)) (node (lf 3162395) (lf 1053967664244637796) (lf 3162395) (lf 3162395))) (node (node (lf 7527046280383705464964) (lf 119856096542810) (lf 107763951239216) (lf 7527046280383705464964)) (node (lf 96768634470564) (lf 954865381221548072) (lf 96768634470564) (lf 96768634470564)) (node (lf 132505178579089) (lf 8634085135074296856634) (lf 132505178579089) (lf 132505178579089)) (node (lf 3424597) (lf 130851011411976) (lf 3424597) (lf 3424597))) (node (node (lf 7822122132367603810436) (lf 1053925882802389016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526425) (lf 131949449314344) (lf 12953526425) (lf 12953526425)) (node (lf 193520556818512) (lf 918844281992085576) (lf 193520556818512) (lf 193520556818512)) (node (lf 954846692946640920) (lf 7231817312605183361044) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 88521223397517) (lf 918820090991149084) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042021381) (lf 1053936877918928940) (lf 55531042021381) (lf 55531042021381)) (node (lf 16175194287) (lf 1080976068808933452) (lf 16175194287) (lf 16175194287)) (node (lf 94561624227847) (lf 7674728322658879438870) (lf 94561624227847) (lf 94561624227847)))) (node (node (node (lf 11074084997) (lf 1008916276754251848) (lf 7305766427282834440228) (lf 11074084997)) (node (lf 30239321546787) (lf 85769960734748) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027432139) (lf 125352379449398) (lf 14027432139) (lf 14027432139)) (node (lf 3457321) (lf 5682263782215928414216) (lf 3457321) (lf 3457321))) (node (node (lf 1695919) (lf 9060679782) (lf 14899675230) (lf 1695919)) (node (lf 16040468655) (lf 918844280247222312) (lf 16040468655) (lf 16040468655)) (node (lf 186922681647172) (lf 8855337980866691924032) (lf 186922681647172) (lf 186922681647172)) (node (lf 3490145) (lf 6125012663782550487052) (lf 3490145) (lf 3490145))) (node (node (lf 13745439023113) (lf 8043681219631762702360) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356211759) (lf 8043618180232095678508) (lf 35738356211759) (lf 35738356211759)) (node (lf 1603336999258325028) (lf 981894677983346760) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 85771235541020) (lf 93468420816916) (lf 85771235541020) (lf 85771235541020))) (node (node (lf 4228112407) (lf 8264916049926136627228) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 1026915281094344748) (lf 125908377182341) (lf 125908377182341)) (node (lf 203416228479026) (lf 8634103163766457532500) (lf 203416228479026) (lf 203416228479026)) (node (lf 1008900883591462956) (lf 7231844337501482516506) (lf 1008900883591462956) (lf 1008900883591462956)))) (node (node (node (lf 1630343) (lf 1053954470104891403) (lf 909828290939273254) (lf 1630343)) (node (lf 1333088032240467976) (lf 1080949679992913948) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449731147) (lf 8633977048683239768122) (lf 7449731147) (lf 7449731147)) (node (lf 3359035) (lf 6125039683181291503624) (lf 3359035) (lf 3359035))) (node (node (lf 14026940557) (lf 702645112806801432) (lf 1044949475913236548) (lf 14026940557)) (node (lf 62125695639569) (lf 1080976068271767592) (lf 62125695639569) (lf 62125695639569)) (node (lf 14967070875) (lf 954868682172563520) (lf 14967070875) (lf 14967070875)) (node (lf 3482023) (lf 90169349013516) (lf 3482023) (lf 3482023))) (node (node (lf 720660063086346376) (lf 8412670144302153367576) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 175926223028272) (lf 8855301941074556616748) (lf 175926223028272) (lf 175926223028272)) (node (lf 131957033566408) (lf 8412670172889455689804) (lf 131957033566408) (lf 131957033566408)) (node (lf 85770967498780) (lf 1044949472692011028) (lf 85770967498780) (lf 85770967498780))) (node (node (lf 53328528777241) (lf 1080949679992520732) (lf 53328528777241) (lf 53328528777241)) (node (lf 113812943986883) (lf 102262634922038) (lf 113812943986883) (lf 113812943986883)) (node (lf 3482023) (lf 1080987063388209238) (lf 3482023) (lf 3482023)) (node (lf 9060401206) (lf 1044928582373425178) (lf 9060401206) (lf 9060401206)))) (node (node (node (lf 221195) (lf 123154362794070) (lf 7010555475006696325162) (lf 221195)) (node (lf 8633859947400709554314) (lf 1053936877918584872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750395977) (lf 8855392020763685584954) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195205) (lf 7010528434717234380808) (lf 3195205) (lf 3195205))) (node (node (lf 1220629) (lf 774702702415675416) (lf 15973810286) (lf 1220629)) (node (lf 1080969475564863632) (lf 1026940568519524392) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 53332690034775) (lf 8855446067257749012544) (lf 53332690034775) (lf 53332690034775)) (node (lf 3219847) (lf 107761535320076) (lf 3219847) (lf 3219847))) (node (node (lf 120409073901723) (lf 1008889887468552216) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033730115) (lf 8412634126500250615852) (lf 5033730115) (lf 5033730115)) (node (lf 925797) (lf 8855419052257054507084) (lf 925797) (lf 925797)) (node (lf 112159246352424) (lf 7305649325995941199894) (lf 112159246352424) (lf 112159246352424))) (node (node (lf 123708011454621) (lf 8043645193033766928412) (lf 123708011454621) (lf 123708011454621)) (node (lf 128107132035209) (lf 109959216431158) (lf 128107132035209) (lf 128107132035209)) (node (lf 3244303) (lf 8855464095949909688410) (lf 3244303) (lf 3244303)) (node (lf 9329115190) (lf 828753601639006240) (lf 9329115190) (lf 9329115190)))))))
set_option maxRecDepth 524288 in
private def p27928 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bf48c145d18dfa174233dc6fd0da119e633d86788ccf19ec333462b8cf618aa30ec67b0c391afe36086be8d671b0435946ab8d821aaa351c6c10d451b2636f86cc8d1f1b7c34745d98e06176235bc7030d9119be33786da8d6b19bc35b458b8d6a162a29cc6b50a711b5e35a86d88c671b5c31945d38dfe174a33fc6ff0cfd18de37f86368b7f1bac2df46cf8dd216fa362c6e70b7d176637085be8b171b3c2c545398d8a14e2006c5d90019175e2eb800c8bab175400645d38ba600322e8c5d10019053602881b1019e050c12b802d031e05328e6c2c30b2e0d3c14151c9836247228e5c0d9007645da125c05d049544ce04491328843022c21040a1810a028204fc085013d108e0458422884f022c213424d80ba0932127c05d049d0a0e044828284fb022413e427f811209fa140c089050104de02d81368273016c09c407380b201ca03cc05900f10276042809c8137021404d413580b604d2099c05b026501d602c8074830b021c0c24183810e060a0c4c08703110f8e02f83e287cb017c1f243e180be0f8288fc389223d444e01f9112a22f039488b422180ba08828c9c63103cd05368c980688263071c02d814d0261472603f80f1031e05ba8c7c0cf231d4476294911c8cd715041e245098a1204b41a4c6150cda0d22284c5090cd60d221f3c05f07cd417e2cb85ce8cdb1ad43364f93a0be0c5c7c95125807e449230fc6fd0c3d471e077813d0251471601283c8a387021c0e891be8c03016401f80748147180405151c1807e44628c4c431019646228dfc0eb230f11ac0604691a30e0252305c6d70c151a1634285e68bfb028c2fe86ff0d2145fe04482b90181109604584248d130bcc06045ff81ce082a2fdc0a322fe04aa003c0a30bf617fc37e86ed0bce1a24035800707b910a60458428800b0c5c00251bd805602528ddc5eb0c8946de8db80a2a3731a6424551b78bfe17ac03646058c0a028a8c1c5fb014545b68b682488cd719ac05146e38e021b8c2df51738b660bf2328c05104aa00bc034463b8bd61942005c141019a095c154800580a2460c35a863b048e002c0029172a30701442f78615230519ae30086d70cd518b6051862d03d546d614282f6a367184431146498d6a1922340c6ed0d0146c62d7910ea30f461c05151af8bfa028a8d6c2bf0b69181e0168051019a063c0358607020d46ae8cb8366a327464c0f351a980a20314048806b234f17ac2fa4269864a09a28d2c4b909fe136232ec05d0cb9468e6fd840f1b1946860408268a33f097431f86f6a33b0b441b346618e0219828cdc30b0545466632486b50bf1463604280dd053646328cbc6f30ce9092e15d824a8c7f1b7c31f4071815202d40385195896e459a2f0c5e10d45197615d865c8d5f1c0435746718c22191232fc65f0e0619c2379c6f50de5180e30180a28d3b1c0434e517d82260c3a2f2c35f0bca197a8b5c0db22f9181e30386ff0bd145a605480af22d1190e13580a322d6190a320c6fd0c81464e31885eb8dda17aa8c7c05504ae463a8c8c7030cbd4606321918105c5448601e9120a31f00b403445f38dfe17ca326c64d05c54636022809aa30b020402a8219230a09ac31c918b8dfe190a8c4c1b10322028c04991878bf61bf42f85185843209228c1c069000604a288bc03f222d460637f864e80e300f403846538ca6028a308c6ed0c2145fe30886ed0bfd194e30086130251176e2ed8652a2fb02140d291688c1b1bf4306517b858e45e602e824a8c4b1b5c312517780b201c2342c6fd0d091886051862122d71bfc2fe46958c4a1b5c34a462da2d618b20c3c087030d45d605482f6826303dc0985173825201a430686fd0bcd45c60f3862f820e18bc8b7c6ff0c0d45b631d80a30bb6180a326c0a30c9a45ae37e85faa2d3010c04d46dd80ba0b1c32ec21d049501de02c80768bbf177c36e418b810e062a2f1c5e30cb9459e26091658d46170c2f0c5e10df1458e0ef85208ce319c41b0516182da065a8a0d1410cbd177637985dd0cea0d7a8afc2cd06bd4576074820ea2b70f5c26645e58bca19c28acc21f008a08f28abc3610636455633886558e0619528a9c48522a3090c83c514f863e045c187514d824e0c6a8a5c24306311b9637285bea29318a434fc6f50d3d186e2f0861aa28f019c72751458d661b0433251438d361ab638186aca2831c0c377513f81ce0bda89ec16d138144ee26c85bf0d621bd437251398d361a9e38186a6a26f0bd417680c0a26b049c2675133858609f2898c5c10a3e12ce37986f50d7912a625480ad096544be25a84bea25b004c01283c2a2570ccc19b91298112087c161827ea24f0d3c199512580b2038c038510d89e2083410581c906e519a61c4910c868f022c237838908510b9615582e5068e193437e8668a24702b405e820aa2430164070815500e51a2e34586138dae184a88fc05f08de0f8288ec46b2237072c28c511981c201640ad80708427029c05a820e841b084c054820ca22f01641ff8074a22b0bf405d820ea22701640718074a22301641fe8074a21f039c1b782fca21b022c2378420a217072c293820aa213022c1c3843d08ce1082883c23b046a00a2363c7010d8d441620784da8583124425180c084a30c0419d8326844308841608250a20713fc25c84d687e711fc1f95101848609721f9c3d707e5) (q (ReplayFast.packedGroup 6 0xc7c399820b0206077c7984f67824e040c267913909813af600f8011063e047a3ffc7ff0162008475e9179010a02240438f670fa20a841b7830b03593d9e276889f09f221a404580850112021c18581ad0ae60dac4618e5584ce103c72a908a9d7b394c3e884f90b1221a272cc4b7098139567c58317209d1e760428089010e3af47e382891f910a7614e876d0ffe02cc05880a5010a0224010808722f21e743e884f909e63cac15088691162231c2578369090a3f947e983171ee1394e04280890545223e18f91768f3b022c04480870ae613e427688c310d2227c133840f1fb90a760458089010e0a74447879d061615cc46182671fb60dac78c479d911e0a74058802122f20c7c3ce80a5010a004404480870e6645dc72a8ebd1f963d9c7e38e5305120da41b581411f7139560458089010e15cc46182671c8f395c12a8fce911f0a743ff80b1014a022c00880890042021c44791790f3a0c7c2b991771186391c1338fce911f0c7c447429d8fa2396418f87d10ffe02c405280850022022401080870e66223c14e836f22ee45e43ce8e471f6a39540a08f689c8f0c5c72382551ecd223e058802122f21ffc04280870616223c1b78f6da4e60c5c7858f65032a3ac2447c79d014a00448bb8733010e223c0938f691c8e095c7b64e59814a02140088089010e0c7c39982a106d20dbc7b791771f7a050472c5275805601a2939c085010e3ed478b81951d7d3ede75588c29e33021404480871d823edc0ca8f18a4e30224042926f84720a8a936c57d0ec949ae2c187689e7f3cac39d857d1d561d92795c08501120bc41504f1d8ae6218244dc16d11351f063de84e70f813aae045808923c514e604280871d563c72006c53900193b560428089064a3bbc0c98f3e9d573aac79581931da949a633086569e3b3c747de5267863649962e092638bc61bea930d11306f1497e015806b234e1b6292ec5970b71496e00f80af02713c7678e81951d8d3aae0c781911d5549660c98edaa4af011c04f525595d22b441cc8ac0a4a703ac257525180aa08542e8524f81ce0dbc17b524d81061174360524b8192034c71a5249839e0cbc0c1524781ce49160e480c0a48742d41f890bca48311dc1f2523f857215b413f523d85720a5491dc21f04f948e687f907d0a9a43c291bd231018248d604383368d0b1a141ee416f837203cc0b75233857a0bda918c08905860302917c5d30bd117ee02985faa37746ec8d0522d84324682915c1cd01f604e223ac47507c948a6197913285ff037404f42f985fe02ac17c43cb896a13021e0c3c1002e0f2a913c0df013d48961c383c2a44708e418852218aaa150a90fc275066d230637c85c0914b1bc42e04871a4221af2344c2eb0d110cb619686b124222302196c32d10e2229290ec59f0181486e2e0919706c121c603f808309ce13bc438489985e20c7c1bc48719132483c438521985e20dda90bc2750add485613a83309f270bc42dc4887858a20b610f827e8ec301fc03e8728865b221c460807f010601f4196882d0b861bc431386af2206226427687610e5307840cc432d910e230403f832d0e522264407d1a50fdf484435847298fde221c0419215101e449c19884e102f605fc0c0822109d21d8409c8871096a3e4c2e086f10d3a1304081831f0e514856180807f0102198c195521383b20dd2196c8c10fde01fc0408339069e203c180832d0cc7198c908c6f30b81483e25b84daa41b020c22f86c0a417021406d80c08d8b153c36486c4a413011c04e520789e21092343c5f30d0d461e0e580e9230d481630685f0a407032421a80370d211a16342806aa403428c8ffc3ed213d47f615e836922e547ee01d809ca3f30afc2d8846d0b4947de04385110a1e030400c8184a3eb073407d8182a3e7137c2928518a223038c0209110a3e306fc18b8128a3df032c01b8439012947b62d882fca16311340d4809c9f273e4c85851eb89fe07a28b9c0eb22e547a623a83e6a3cf115c36051e581c646ca8f1c5970ae146ce01e91b2a3c30afc2d782faa3bf13c404e51dd869a03028dfc2bd03ae46fa8edc37d07b947662cc80c0a3af03dc09c51d58b4e15628e9c6ad0d72147a8e8c46907c1175e30985d6a39f037c0d5844d0139471e01383c4a3731b048dc51bd8cce16fa8d9c15922ed18be31781e8a35304ac8d981708c17182c2eb510da21a026a8c2c38507cd3d6e7ad813f1f55460e23483e6a30312842dd516d893216ea88ac2a7230209aa886c4f9013d187e2a083c68bef1aac36741e781e606c42f885f70c3e18cc0b781e706460d6c1ac4703812217d430481068e030e141e246ff8bc616fa37ec0df0896027a37ac20909e60842376c0e904151bae278820e82ab03840aa803d22ed1ba607484aa8a13070c284469180fa1a42373c05522d909a604082688c0f03c430346e580fa46a2370c4f922191b7e07391148db706cc8e3400b8366002a36cc07d23791b46157918480db0144036406980a201a2035c05100d505be03f816e848f0154123409580fa0252135c08104d505c603f817082e701fc0b9409180fa0242208c08308210f7602b83dc84930154124412d80a604b2095c053025504a602981288827020c209409380fa024a366c6f50dc91aa637a86a88c331bd430c46278e02189a2eac6ed0ba9182637686088d83) (ReplayFast.packedGroup 6 0x21ec3c147ed862e1fb2458c25504ae22c41b7903a9c6f017c02c8e9b07de43ba463c82105ba222a45ec25304aa3a0a45dc05f00b23a7c2a68e8e916f18ec17148b180b6016444dcf811cd605047fc489780ba016c02c8e79111f3e1c0a0900290f721bc12187dc90a31f8c45182430f151f0638887c10e29205e02c8e9a8ff7095c85647eb827a392a3e9c7d30282050c78847d39e5204fc7b947d18172029c27584aa8dc3029c05c84b1095616cc37047c984a63a123e0c2430e4d1ef627b84f907851ed605b80a723d91ec614a82f68ee30d3c1bb47338e221e1409387708dcf017402c8e7120b2096481446d784ae095481c46d184720c322fbc5f722b51a4e35386b88d0302e405387328cdf06e40dd91568c9745541b0463d8d021a4a2c8c38708410b7e20885910dae1a5a16cc36b06610b4e0df812c849306e4079818f027a46a2113c0830ad2086411386e704921b4431e82d90cde1642113c22704d6192c8c5866f235e0b7c2c8422785aa0b4c11385908f4f078c90d46b38af63592332c6650d6613623d2c57b1ae51e6627981848f2b0c040b6913a8f2314c42998d8c8f1f101c8c1840a8f1300f403b4781839248c23bbc5450a860134912477382220c423b4c3a9077200a23b2c01323891d7602380a08eaf0a3c795875724e2155a3abc0b1004245e41478f2b00f61d5c3fd87990e9e22f23abc28f1e5601ec04580890eae15cc3c880b301621e542d2858f21891d5e1478f2b00f602cc058808b01121d5c84490bb113e169445d856921891d5e058828f1e5601ec059808b01121d5c2b985a48eaf02c401091790e9e431404580890b1a163c2b887f68e9f090c8324603a4e222da147c28f0c061e9a3a3c20506e91cfe08183ca851f0a3c3e8873f0b06231a39fc28f0fa215f47db473b8e763ae42168eb48e7710c421a8f9e8e6716b4258472d840a0de2367c58d0b9d14e61ce86cf0d4612fa14ec6a30d9d0a3e14e828f0a711c4e20791028a7321ec79f926a851f0a7403d808b011215cc0c68085010e15f444d8fd9051e3b1214ec07b0f4a1c4c3da830105390c967948f1b03223aa214ec08b0112170437886630f620a7437185730f9215942b39084853b12dc27587bc80f7496c14e807b0e660c9439685390f6a1c4e27a87128cc7022c04486628a731cec8b285390116021c08184c1096e1ef43e084e503be13f439bc8710a411cb627c8713913e1ec42bd87c88cc715ec2b987c88a730c7c3894325810a022439f8539064a49bc2bf87ea864b1cfc29c80b1004245e41b7836924e2198c042808905460c2c192857f0eb914e6058802122f23cac3fd8f2b06d20dbc39b8085010e06b43b483259d4214e4192872c8e7f021404482a08e6701ec3d3873f24b60a743e986630e8e02c404280890042021c8bc87770b821bdc31f8e53044a0a84166836906de097429c872d062e1ccc0c781931d651cfe03d87a70e6f0214044919a8cc7394c18580850112021c0d6836f054101ee03d8603811602242be857310250ade2ca82278dae180a03dd25b010a0224043887b0cc61d9403d8737044e3a8475e84e909ea1e243c0816d011e3b02113c737016200848bc801106de0dac88c877302da1e242748ebd1daa3b4203dc08b011215cc058802122f202bc052808500f60c2c18f8817044e0dbc1b5820b0ee6139c278889b0e9e0adc0478edd1c6e095c77042b78116022439f8e550ead089e750926c80f701ec058802122f20a1405280110112021c7e39027044e40bc12b8e69206e446403a85551d85089e04380891f8e02c4010917906d2493c428407b816200848bc8285014a022c042807b0112089c3c78817111e3e0c737904f1dc2014c12c9055209647841b4924f05f616cc82b904d1ff6414422f82b72311223e05880850112095473e8e491c6e0da49278e7f1cc20c5c0c8873e902f0294008888e8f1f0a1405880a5010a004404480871d823f3c14882551fae3f7c72b82fb0aaa01d23b2c66324b621ec058802122f20a1405280110112021c11e85870f1e1d743f58817063e45dc3b2889702da391a40bc089010e3f1c458836b102d1d9605780a509d2139c75e820b1d41198e92d887b016200848bc828501160224133866306d2493c2b9876490c33ac475f83171d8d1d963fb876511361cb475e84f510c11cb604280871eda14e2331c267053a21ec04580890e5a0ddc19c8ea30ae61fdc180866306513a8e43d8267011602242b9889b913613ac430c58910c121d609381031e291cb613380af014a1cb444f831f11361e76273820a8e5b02bc0528085010e3a9c3ce830b113e0c7c3b2872d041613bc278887510c2040c0478ea28ee702c401091790112021c7b58fcf1fae3f6c72b83170ee539f612a82531cf91dce12b87729dbb02140448ee903263ce2768c08501123cec83f904d1dd639fc0c982570e6d3b0e044902f11621cdc16a876890a3205c458873e8e9f1d3c0b688509d4f0214043828d050e3b0a750c0891e323a840c881931e4d3a8678c808501123a9c0c78ed0916302140448edd03223fca44dc89b0ec921ee2c484f910f5227e04580890ae521ee04580890afa3c7240bd0311efa0c5c81347ff881e135a3b6c4ff1f5d1cce7858ea103223c3214ed25b015e029440b829d0ffe1db40b6889f09ce13a4458887b1d7a))) (q (q (ReplayFast.packedGroup 6 0x1aae02f805b1f49079e0f3805f21d5190627b83c2899b079c72081eb0286033405a80a700be017402d8019001e06340ca818f099a41c47d18f011fd606cc04d8183050a0c8c320918d052e410c8478651042a0abc8dd4641803202d40c1832300b6017c7d1805d20e24284355918f04ae00142f390cb0c824924916908e899b07ac0c68e4107e213340ca805f1e06029c007809d016a0064383c4eb03091aae02f801905520acc157909b24924202266c18f031a017c053800f11763f9c227809c8723133435588c083cf39040f58143019a00b41f480b9016a029c02f80191d5212ac258842b1d0a3ae427a84f909d611240c288bb0e0e1d440f383911d7a17d47498f050b663bcc12b87349d7b050c066802d00be016c02785eb00d2463c75e8fa70b663e3275ec61101de1b6c11f85d483cf02dc05a805f00b63bf47cd8fe71d2603bc0f385f5218e18448f84eb98172029c1f4844d09553ad6279870c9d5339040f5814301fe016c02c84f31d52057c3864ea983d63aa40ca805f1e053aa60c680a7001e477a3f6c51d0fd93a4e0ca8e929d43020410c85d29d27031c0494e7d803a003c2778eb89cab13e41054e378522025243dc54106211f462d78e3a8bdb099c12841eb83d617b41f4805f00b23d2474390b71d2611761f690b483d7017c02e81eb09ce13c427787d108ba21ec4378e3587ae41ca22ec1eb09ce13c427783e9003a003c1e1845d0fa20c2c02e8059096a130435186f90b86219c3cd83971d1641b412a90408fa321ac43e888d109e12dc2e183970bc3178425f41eb8bda0fa405c80a7095611240f5845d80be01647228f5707da3d3a0f5c3e90bda02e405384ab0fa238d421f844d09f213d4224842b08f607ac02d80591d6a395409d831f08ba38dc2658e4f07da3e8271bc87f0ea62234410887103c2148a22ec05f00ba016c02c804f1d1e3e94839901d1e06439c7f681c1019a11740798e368bdb07ac27e805f1cf639f47548eb50bda390474290eb203a147475045ed89fa3aa475a805d00b617b41f790791f5a0c2c265904704aa1e1275ac0b5014e069c0ab820a9d530064007852d09e613bc0ab811e8e17118402781c109961c2c751c0cf04ae0aa436085fb0bce000c0344e7d80be39f47518f569cf7017c73d90b707de42f271fc2df1c7d19361f690e28bdb016c02c8e671d2e393c28e84cb10fd0b7e1f790fa83d70fa416f8ea91d6a07ac1f783ed1d7a438429290dc83d70b7c7548eb503d6017c1f490eb07e23af486b41eb80be43c475a805b00be3e9475482df1d9614a480e8141019a017483990b70c9a07ac3288ec683d7016c02f8fa50a5240740d98141019a017483980b9016e02d4053804f003a179c2f6863303d207ac0c6835b22e6428c154835d219a173428791f721e63fb4906819121ce3c0c22084209d97017c8774ec786164112761c1bf00093ad675482df00be016475a8e8f00b20fa474b83eb1d163af600e800f098e3ae627883c28c9f18dc3274eb59d52149440b4e93803a003c22484c7078538ee05b80a705f910d674984351c753aa6754864d11460f5c43f4eb38b8a1bc434e84c49d4f0fb41f783e90172029c02e90e321ba41b425885b31d4e47fa754c64d05be3a1402f80591d1e42dc750c30b1d424112742c05f00ba41ca16fc05f1eae3d8c73e83ed07d23a1416f8ea29d4f095c3c54ea387de3d72750c2550f153a1673e83ef1ec214947ae4e37832238da73fc5c10bb21bba73ec0591c8939be0ec815e8dcf15e4454464d80b2146c3268e450a361b9c3268e6f0c9a39ee02c8e869cdf01641858e6a8dcf19343738e3e8f931f2473d4e558032003c27c811e8dcf02e405383e90c9a1b9c25885b30fda017402c8e791d06094c72a4e578ed6078441a46e78fda016474b464d8fda44c432686e70fda0fa405c80a700ba395c25890790616411c12a879a9caf395c32686e70fda39ba738d0dd0d024392737c05d06161e6c737825504b241e42d9905a9cdf40ac82382570b6640ea72bce571cd3017c8784e5787da438c1f480b9014e1fb473090fa8c9b1fb41f480b9014e193472b83ed1ebe3d44730c4490955395e326805f1eb119363f683e90172029c02f864d1eaa12c402e805f1e6a3d542d98f4304ae3952326c7ed07d20fb47ae82df8172029c25584b10b661a0402e84491e663d4c7a080cf04ae0b7c21f8f4c85bf0174799854d056a118c02d8f130172029c255842b0962169c05b80b5009e006400d808307060b7c2b085691e7a09fc142864d0fa206e427c81851e3d1b9e3f683e90172029c02f90b7217a0fb425584492169187e00e800f0c3d1b5e36b86e69cab44c43cd4e3780fa00ac04985f50be217ac30886c100d2090409448bb91763f040c98ed8917706540c78eca8fdb02e405a87ed1c6e14641f4847f1176017c87883f121ae13ac02f805d20e6007400783c50a82411412a877e9ca7050478a4e5180be016c7bb813f1e5d392e2758e34883310642b64e4180b2017c7474e3f80b23a7271ac0b5003213e40c248bb87de1fb63f68e36856f017402c8e79009e3a7c45d82b5056d1fb602e80591cf2016c72785c70b9622ec3f68e889c6338cc7208e31032238fa719ce331c6a064c7284e33832a063c7194e49860648bc035467f806201ac1d0867f0bd1391e178837890f7) (ReplayFast.packedGroup 6 0x1740c1844906d641b486483170ff9013e1f4800500fe02e405382450956013c2248ea6809f0fa405c80a7048a12ac215800500fe07ac09f83ef00ba013c2e286f90d7e0adc326907d045a042487b8f0908b60e0c0948522856f02e405383e9048a12c42d381eb00fe04fc00283ef07da01742d982b723fe41b4738918f0552118c2a685e70cf6165215bc3e90172029c7308245800a01fc1f783ed21ba017483c8e3f07d202e405a8245099643e42e085190df213a435f861f208e095428f878a848b07ac03f813f000a0fbc07f805b00b221fc39085c502be1be40ec86bf0a4501fe0f5800501fe016c02c824500fe057c15b83d50e4d0ade122805903d603fc02d807f02be1c14733805d1cf2024c00283e907a60c5c7448441056e3a72220c05903d603fc02d815f1cce00141f48e9707d61fb47458e7d0e490ade0d9805d00b239e407780b9014e013c8fe8e830552034c05185fb0c66132c40b844109621a042d382b6888302dc05a80a700b2146c0f4818d031e47dc72d43d38e0a06cc02c805d1cf203bc1f480b7014e013c36d860f07a6194c06a80c701a63a5c71e8e8302123a2c1be80391d423a7474085b3052e0bea1e9c05d00b239e415482b3056a3a0c7448e9f06d21ed43e88e3e80ff00141f4805907a63a5c1f58e8b1cfa024c00283d31c7e13340f580ef048a016474b8455088202e405b80b5014e013c107818d00fe1224744848306b20c8c26a80a30bf61894265881702de446c0bd8e5a89ab02d402c81eb012603bc122800507a63a5c22a8441014e083c0dc81a11cb5133602e80591cf202dc15482b51d0646c474f448980b202d40538441041e01fc02e8e79009e0acc18b81bf0ca6120e24484830306214a03fc07d00fe38f40cf8e5a8883017402c8e79009e0dbc1b58e831d120aa406b8317037e1c2432943d3848a024c00281eb07d21104266831f07a5133600280a703d6091422083e9017217aa22ec6bf0ced110607780b5014e016400c800f0a3614a474d81c108c2132c0f387210c2e07ec35a87530a16134c0c28e5b0326135471e8e9508820272122c059000a07ac1f4813b027a399c1228e8b07d63a5c29583d3817202d40538e550955091602c81eb027a399c09d83e9016a029c00e800f048a1ef4105424587d239f2049c1eb00b2024c122813f1d0d091602d8f96825300cc03e80ef03663a4c06385f50be218442ea86c1048a04a21e8c6110255024e02c80931d0d042605c80a7089639f42554093a182024c06680cf018a00141f78109212e3bc432890068213024c062800507da0fa405c80a71cf616cc2568ef9089642d2049ce7b000a0fb485a81eb005a024c03483e9003a003c86081090dae150422483c4821302e405385b3089212b2049d0c11cf6024c084805b1f2e016400281eb01fe0fa402d81610dc214a485f834589961c82084c5e70c1a17a40f5802d000a03fc1f4805d00b60164027815d0e0a0d148078f9720c608b436d81b301de42e422d838302110d1602c81eb01fe016c0ae87050bce18342f4800507de00b402e804f201a3e5483086db036603bc09583d107a6042608485d283cf0704265812a82130914360409388ba001602f90b7000a390402f81e721460fa41a281eb1c8200b402f801d001e033c355813f01de024c7348e8504ae0aa48c785e90bde45bc31b85db0cd6411410a8109078e14ec1174109899a029c00784bd077604240c6809b050a475417144cd814e0074007809d07860634266409380be024c878422d803a003c21e910909d20f0a049c6ab01de04fc067802d07d2017c7428257231e179c2f4860d0be645bc31b866b208a3c0c10a801d001e024c148842b045a14ec1e2409380be006c0498095032638dc14282890c2a3f3491490328cd7187c25e810a8ca3029c00790b08c2b017c02d8f7f207e03bc8f84345800a390402f834503ce18541b5805f07d202e405a80a70a5612ac27c820b02764804067805f00ba016c7d29073219a18be12b82a91d8518561f480b9014e14ac2f5c18309550e3e86c83f121d9079e02f81e721e20dbc05b91b122e60fa405c805f003a003c742834507860f142748541084241142b682550f261dfc3c3840f21cd0d1686b83f121d5079e1b78183816a029c27c86ea800b39040f5805f00ba079c80590010c5e4024002834503060a6c7fb8255014e003c04e805f07d202e43bf84f309561e2c23f901a8307017c226844f03050d16053800f2219001602f80ff1ca200b476c80c5000a0d142fa8091050a017c02d8f7700ba400405b80a705ee0c7c1b48715062e404a1a2c00500be3b64062805b1eee03bc02e900101fe394401683e90bd618243088651021247c47fb84bd2026407c30f91fd0307405c1f8901a800b017c76c80c500b63ddc077805d200203fc728802d016e02d40538019031a22ec0c183230cd6404c0df82b3062e47c4002861504aa19b47fb834506b60bdc1428295071e4012335c019016a060c19180b7014e017c1b49249200a46d41c7c05d00be400410c82af018a01f41f4804f003a003c8d086450c9217ac2ea85f90ca21b647fb842b071e407c33590168c5f07ac72081e700be03fc02e900104ae394402c805b02be1c42266c4bd0211079e0f387ed1c8213340f58143019a00b435580ef036618ba3f6c51b0fd9)) (q (ReplayFast.packedGroup 6 0x3c6609f8f8e9c4b38942bb857d0af22ef2361c61d0d85163e299858f1d73090c2a7402189f2008224dc4710a311236246849a8d3f1a7c7ac40218042217675a8eb88db330644af81271b451aa625c84ff0d5246922fec24320b51786162827e804313b427c802080ff02f42554021978e13dc36c817703460c4411a807f00422df203fc34f06623e7c13f402189ee3d7478c8fa3178e13dc36c81a3062205e40b3802100fe16247898f2710ba217c42d8add220e0b441bd8c0d242219d4358919d06be3d6490781db03ca0cfc28085fd082101fe25b8bc717062f242f085550b8a2dc4378839700fd3e8e27b8f5d178e13dc36c81670af63c642be8a711e4e2c9c2e28b8104861bc437b85330d5e1b2490785630a9d17862a1838d0bc13d4e16891008db31b642aa8f529f3f02fc1628f9b8a32173a7cac31f22f93e360b38332918310344604f8b82323e0e11d83109e531214794469f8d621a7c0944f7f897213fc89a4f7d871a04a27bbc7690a851b6619b833305861b627b8c397225d3db630581069ed7167424985b49ecf087c79c45d18ba219f41d04f61a2ca04a27afc39702513d767ae85890af62e4a7aecd630afa2dda7acc4b709b11e4e20787929eaf12dc88246d98db209fc7aac015004e0f0a7a9d12b0a893c6678c857b0afa2dea5becf530af615f45be4f539b0e16245d945e18bc2171226ac4d50aee15f45ca4f5185a20d7a38dc0050e353d3687d90250a3a43f2010c08700423c0a7a1d1a509fe474a19ac08701120cd27a0c4ff1be53cfe80a90d10a3a434a79ec0bf015a0bea79dc34f06e93ce615c827e88470e1c2114f3589fe474c8814bc7978e15ec2be857717093ca623f8b729c0f3ca4703857d17553ca62bb85831751366e6cd857d0aee2f2a793cf270af615f45c34f27979216246ce4f1d881e366278dc1fd06ed3c665d485891af93c4e5ae858919990f8623b83e09b3738bc2c18bc8978f3c4c6cd8589178d12ce25985c08d531ac435491349e2b0e1c2134f138b02160c5c145eb8bd63b42712ce250b0615fc5dd4e259c4a161c5e34f118df6170a786ca570b0e2712782c06702953c0e19b8333058609fa5aacb5716aa440c5a94f0188fe147a77ec5790afa270276ac5791da93bce2bd85791abd1b6636c827e9dd712e45c44ee98b1a0b342dc4ee1896a376276ec39b097d3b66233849d08493b562be8b589da30d3c19846b78d6e1bba766c33922bd3b2e8d685ba811b02340cd4ec7824e1a9430e81449d8707748ce4ebd808a028275ac5791d693ae675c85870b0a2e0a75ccbbb0b12363a75ac57d0af62dfa754c5490a8a15541e14ea7808a0272750c2cd053d3a4e2bd8579199118ae315867903c20cdc198816706721ca41b1808d059a0a82742c57b0af2360a73ec57b0af2364a73dc0df013939c62bd857914391b8623386e09cd3119c2114e61871211bc2114041880201042044e55896e12d46e84e3f815238fa728d149079539060f081dd12f119b63368a0291b7078446d4e3f830a02b401284289c6f0cec90d4d5d800a212a40cc00510312afe8a2832a8937126c0604a19a3561702460c167241d07b60f680c090ff14cc73f481788e60b1440b483982da483a40bc283004e10a23f6c1cd01f606123e8c38d0a9117ae1a785ea8f7b03ac17e47b584860c723cec127228d1e4e25b920f228612fa3a4d1970b811c969218e868d731ab435c470982064652372c48f0dc311cc2dc45ef8bde058a36dc2ef054912ce25985228db3087c2a446d7873644ba355c3b30a911a160f0921a880b12642aa83b308091a060e280c08cf715dc714466d83be24ca335c0050e91198e00288388ca707840cb45eb8bd6173a328c5770af22962326c5770af23842320c5770af2370231cce2f0afe389a31bc1d123e50e3e23d838e83d707140f5461f8c9a43c230bc2bd248d0ac625a8f6684d30ac413446078286181a30ac02b0dc90ade02682b68c1f033c92545fb818a1b622fac5890cc517ce02191ce85770b140604009890a147a003c2bb049d0006003800100121a1210ec21d049917be09b91d702c917ae23982c50ad616922f4d0bb218a15a484445958a1616542c0857f1b1d16562858e250b0a366a285c5770af615e46c844d59726160c6e544d1896a1342116c22d24b23f0a266c98512ae0e744b1448981d6039c296438f87de0e3a241c0e305f9110619b829522550b7e74e82df21e10f561ce839b157d0f4e06c91fa868b25346ae81df14310ade14a8541048f087c11e4245882e15b20f5c1a10f3a0612084c275053d013e10a8247045e18dc31c40058172029c02d83e9000a013c12283ed07de3e847d68e61009e00140f583e900b609141f68fa100b20fbc7d681091d7603fc15b815f1ef206540a18eb4856f091402d83ef0a563eb2122c05b00b2393a0cfc19f0139042e095860f22de042a094c4b7097d01fe25b807e812706cc06985fa80ff1a7425f404f800a0fa403f83ed07de013c0498e7d21b9024e02781eb00fe04fc002805901fe016c049815f068a1494094422d832a063c766412987d200141f68e7d21c1024e295804f800a013c1f4807f07da07ac09f83ef012603fc02d80590e62057c09490dd045a017483c836f2152095c3cd422d816a029c00e800f041e060c320412987d20fb405c80a70956) (ReplayFast.packedGroup 6 0x3a0a7b7c4710b2106d60da8f6ea1c3096403450df8b0615fc5b64d75815202f4256442388ce108a194c301065107560ea813691b32564310cd75024e3042237ca4d11b2078c5024073826e04d4054801300e50e26237838907cd11962328620a1a715bc6f2501d80a6015418e45d7863a407402985d6a19b053c865c0f702690b26164824ea193074c09b48b7819e22dc03650c789fe1482862c029021a0c3a83bc1170991407618c831d037e04aa7c0c47108411b8637085990ad93b9e0268ede81f7016c19980fb0051392e2bb857b15bd22be71388ad8b0a367222dc27904da00821eec051236d0e0e22d838307b922a62cb85b69147165c2b748a18486154a346c69d0d1922460a08f8090a3418c18b90b2907f13f4290482580be016c7bc84cb20391e2e897878b0a4512ee07784bb099d2036002883a8fc705b48d240f581ea03bc26047bf86020c623c5c38d08f6100a3acc3ed21bd1b9e1db9220864f1984193454f8f1622bc45188ad016e001441f854f0aaa1d6441285c10dee1bbc37d863f0caa19e437382cd22e61f8c428910110a60894406830d06220c841af811706723fdc72583328dcf22b437385b9000a20fc3df88ac90a70c0419d83188dcf001441f88ad0dce153a3acc8ad0a9e1d64002883f0dcf155445085970dcd1d663ac88ad000a20fc7c987bf8932001441f88ad0a9e1554450858510a51d66002883f115a153c2aa88a10b0e1efa2a7c005107e22b42a7875905e242e48b6859710a615ec4544759915a001441f80b9014e017c02e8059003a003c3df858711421014429809f10a23b9c047875909da22442109077081e22a431bc5970ad9153e45185c10dee1b2445686370b1a165c454853310a2153a31bc8ad0b821bec33c88250b6e16d416687e306be0ce419d880d066618dc2e750bb86720d7a85cc2f10b6d22b64568005107e160c2c0857f0f7e214c45090b187663fe2856c4dd0ad90df61be867ea14f0e34201463788d618da81bc13d206d205e2b588168a13014c284466f836219ba81bc1b3206d0ba617782e90181427e025912d023d3d7e0ee90a086c7427c6228363094212745fd8c0d0b8a1bc434e84e709de30b47af8c1aa04347e42e74363988a30941b1852d09ce13bc27984f109fa30b460d89dd181a12e4452869d0d5e04a426084d909ae063c21690208fef467454a47f38b3a48721b1c4ef09e6306c4ee8363040a247c0818c25188a1d268b283ca86c713c4606852b03b22fb43f983390b9231142c08c430b720b343a483628fe714ac29384e709de306c2788c0d09e627748568c2d0fee1fcc2e78c450e12247c0f982030182167485350ada15a0af416585b9214d42b62e7859f214f1604621509fa13e310a850c4b7020613048a49160a13f13c42c08c0ca1370d4c1a880c0a12f081c1bb508f83c21482845d08b1c5e16046ce508b8aee15ec6cf50899e923a1c09f8f968db70a9415182e90505025e04b86daa10f419417d461f8c3e3a7206cc0d9013d42161d78542a06b1ddc81a508388ce12aa119c2330a8942060148179066541fe8248e9d04aa41f2721c2a3054a0bac14147eb8b3641942dc47d38fa639943f58e42a0970a1c1af50418b1215f4638503f8b1215f46664e53843e394a81acfd7207d3bbe843909905123be2754c54900963aa276fc08b2095075e0eb83329d53410475442918522420c77a828d20750a4676f828705223bba76fcedf051240d217bc0a501620bda83ac0a7016e0bda82bc0bf20ad419615c82bf0add418615c827c80ff02a403f5059817645d282bc0ad05ed415610f8280839b0dac1994133839a03ec0995051895616e2827c1cf03151fee74d87fb20f53f9e6ec8fe71be1413683a8e9504ae429a825c3870051410e1c386e10841109e2139041870e152281fc56d203e40e600a80271d51394e05f827c9b6b3fa47988e531c892b9e57382431b6940de077812aa0330bc41524fe99e9e393c0a18f789e9f04f409f8e66829b40648368e8b213e3d3c0a68fe8a0670bc414f837705860a0a818ce872132095c831400ba04a3a748578fb1001641f27ebc56d0ae6087c80f4ee19fae3b846d850178dc210927ccc5bb202e16da7a5cf991e9540be883810f061d40a614090278ada407e2b9859b04f9406e08780288dfb011c37e501788da12aa80ac46b0955404e002877a844f0ad41134ea380aa3a8a806c47f0a4505d60ba81aca00f08e41524f99a00e3e62804d0b306bb42641ae900ea00f04fc744400180ae0002802c4b5190507b60fb81eca0033a7430a8f089ff713b427c82750ade15cc2398421070e3fe611c854886970d2c8ee4ff7801e007402c805f0792100a020c409008245da7f9c55f21811ea600287a89fdb0e141f14feb892a129c91b4fe7881e35d27f2c4b7096a375a578c4b515e13f7e0938f969fbb0ce490d4fa586223e941864ce1896e12d46704fdb873a3f6a0bbc35702ee0cca7edc39b1a493f6628885ce9dd712dc7754fd7896e12e46d44fd389e600827e7d13706f105ee0bd83329f9b13f42e74fcb809a0f147e4c02704793f1e5c7857d1b7d3f0e5df857d1c4d3f0607f83ca9f7313e46064bc98b0e15e45e44fb78b0e15e45c94faf8af236da7d3c4f910b93e9608983209a533c6c060479d92ba36846948ae70f3a305a7d1c52f0dc5)))) (q (q (q (ReplayFast.packedGroup 6 0x3f0c6c98589177d3f0e2c38585170d2f265e48fc2844709cc11145f7897213fc2fb52598a8a49561d9855ca2ab45541b0516183be428281bc1e102da197a76ec16d22e51ae68b992691da51ace0a8820c8cbf0cec32f91728c6327442c289da8c532fac2c28be08c23077c8b092110c510ca67ac86b9211d0386070860084931acc6e541e9a2ca3b72069c5331d71024e19d83010b86486c93386f10df604f40db80ef206e198433c861104a20ca41af863101020a9c0c7824901a6024c28081e8a4970cec332524998e616146544f778afe1604636423384663dda332c16d096e1994194524380be102440c51b5842e085482951ad818a49d28bcc43108a61a4203cc0e500f145ce19d8328a2b3358c2bb8d64a1f32b642bf8adea1eb250c2bc89469f5f3ebc6d94c43954e15e4554497b987a15e462148db91b633f452781dd12f524de4be893703c2237286ed0f521f23c1c74d90d78862184a1c8c4b909fe0e427fec0e9248511de05d847686ff10b41bf4ff5894646d27cfc45522e53c5e14c915889c70bc414f449b80563c5a0d2c1a51fe906760ce8ffc8897037c225447786a23e7a113c055044d0aee2b6857308ee0aea222c0db2411067e06d819e878b138c24d4047808e0e1c22283c483a3074407c81a322f124d686e91ad21ad236e46d81df03c6281a46dc8db1269464e4389162a30b0cec8a645d18a5e14dc2e84fbb824e4712304c2f50aaa3eea130c24304c112ee25a85c10e6e1bc437786f90d3a1a9c35f83cb225e133c25d851f007206cc09e810701aa18248c9440b88164614204514d86024532923c10322cd49162978eb8a48711b4165523782061d228d6d1ad21d548d62bc858716b948be06085a10ad948b61d992208c870204321522784864896093831ca43b05b41945143897210bc21b84d7228644ba8aad155063147fe0898164a3fb0c04371441388a610c420951fb828238f22dfc52f0b7d47de1d9854a9f3b1cec7ce43d587aa47dc56c51f9802a008c08f51f7a4aa0f541cb8ac887ab0f5492a442989d610a422851f3863e0c328f6c5550a8947ae07191250f62479e18f830ea3bf19a4201846788ce10821eec2b304aa0f728eec31f040a391a8edc0f903093ff607c81c503093fd606d804301393fc6106900e9cc7009c13e8281058a091272ece5d1fe2398c12a8ffc9fe309641298e5e9cbb3fd472e82571fe1004e01180130479476601f8076854709d41514ee984863ae4774825ca3ab16142bc8d7ca36f04648db51d38676471a8cfc5c105ba467a8e7c2f10b75166e2cd91d89cdf03fc73751c783ba486a8e2c5c5028a186c37c51bb809200fc0b051b7846e0c428dac2030a5946c66bf85851bfd126e0e8849aa35f0bc41b951ada1ba0fc474751ab884215b28d4d0e7201d46862638310a337043c9115197876e13228c7c27b1eed462e83e83171f61230613a918b11820cda8c6c4b5073a12fa8c5c2750ae5462622b81c30d810b2e1659244a30703548f3434788a213ac1a3517989be06128b7c2b922dd1ec615c87b0a2eb0fdc88f856c895b12b427884b08d1706dc926438386660a0a096c12d0d160e0a8b9c3eb23b5438606790e0a2df0a5417d43dd81a20f728b6c47707cd10460e9813886ff114c1bf841088bf005c1f0422788be089a8abc05901c6030203cc3ff00f111ce239856b09c21092211c43d084543768ab8e8b07de43728abc3eb07da3a5a7afc049023d3b164a98a1d1af2357c6648f5f18d91ade2e086b722ad0c967628324a2b7096482451578a5e15428a4c4570d2118ce02683c88c27031492f41718372184c3128633025647ac0b8412f825e03f28a3c2210cba0a8a0bfc17f0665073e19b81cf066145060f9852c956f14ac37449a583a2137c0c348c9919226940f181df1335269655b81dd1349232647988e703c22322832d0650b3616da790c58516c53a361f783eb1d193bb63bb83c09d83110c26e8f6e90d312142914813896e040c26046038b864504128408b84ce022c0428089010e023c7768ec1081e05b4409422d845a3c822fac4f910d217d42c28602a28b099c2f24ead83263b3a45dc8bb1d5902c605880af051e0d6289dc089246944e601481810665042613a810922330a8c06ec0dd01394436186830f00923dea82ec97f090a256281ec63b05cd40b67c980209a530ba4694444b889648227dfc57f0b0235b27ddc4a50b753dee13a827b04793cc616480070b6d3b360e291269d430a7c76683309cdb0cec128835f04ca3a82726c34f06e51f2600a91c68f7f010c050464f8b06242a0ebc1d103ad0b8612187be850f0a1c3e48e6c850f0a1c12b825520790a1e816825920b906f60dc81b1037a3dea02bc05100a6015c726422b819e0a9c10b802f050e0964170864f04551e6627f91308c7b139c3cc40d986fe104431e83a0807700ec06c4f25808a489a3ffc4b90ffd3b167928fbb1d893c960ca8ec49d7f06540c78ebe9e2f03140364ed7858a0a0a769c24310a511a623483e48bcb094419d85e49d933b240c9818f1dad3b2676481951f7d3ab678b8eac9d4b3b4c7524f23802e01d2790ceaf1e4606447984f179e5e06447904ed39e2e06447924ec59da6063c7624fbb83263eea879c30b06f1438601790e0a1df095c7c350e79d0e05047cb4891912239aa872cf8f0282) (ReplayFast.packedGroup 6 0x3e3c26583170a4211741b241e7911a060c44582110012170437d86790afe220c2c185770f720d7c444833b1ff6202a0c1c5fd0422170c37d867903ce060c71d800900ba016c82d8f8f062e0d7a0f3c5fd0306016c02c81e703b2057c07f87490a51079e10885fd0012060c37a851b03ce153a294c8c70f09079e004815d0276001402f805d00b6016490d833b06821cd40ab870b1e6e41cc73c8f87020a040440e806b0bce18340f3812b20f6118429490a68e170ce405a805b00b2006418b8e4f04ae1c2c3ba473580ba016c80183171ef1146e004805d00b6146c0f08213200620847bc46f58e6a0b743b345fd8306084445f86eb016e029c02e879b05fa17f2375c8c500120b743cd41838dd622fc37a86eb03051c6627887d88307017c02d805910b21264201838d0eb6060c0af46eb8dea084439c87430012017437584a10932153c109877f03c21c62375c4bd016a029c02f805b00b21a8c201838d0eb61bac0af475b81fe3aca3a6c4f10a9d1d0e39c86f5042204ec0028009014e017c02e805910ce101424c88b50f36090c201874309e2153c0f085871cbe184c50a8ece8e8702d405386ea8e731dac02f80590dea1d34202875b0a5e126410880090b821bc437d86c70cf2100c1c687350af2161c29f8fc50ec61ce4112874304ea3a8237ac4bd08561f642a786f50ebe22fc00485c30df21afc0f0857b211e486c27e833920be22e23ecc4a10d451bd637a82108f1713f43bcc33920bd1bd60ae842b097a017c02e805b00b21a8c250854f0426057c07f830b0dea101c1c68eb31cae1e6c38cc24320051bd625082130a9e017402c85550b661bd472e85850f191bd600481e10b0a1d6a351c05f00b210242aa8ff688c34594897421184221f7c3fe84610ff2170435184970b021f62351c6f10d3a017c02c8403071a44bc27787dc88c3017c02c84a1081215543f3858509e21f62108c21100b601640af80ff08c21f74261c05900b6045c0af44618fbe0f2c35186f90b861ff2108c7df03b2153c3fe805f00b2170c37886f90d3a1afc86387e109d21e2c3ee415d8dea0574108871f09de084437a815d0e3e13dc37a82110e62153c2e186f90d7e002438681e108c2423a108c05900b6058c7468211022e05743ee871903b23f74004421182ba1fec43c415d8dea1de4004805b00b205743988211102a3a340b180ff03b2130c25a888c89870d8402f80590ce61a74261838d0806128424b88c510ce160c1ce87cf0da222d240ac15d0dea1cc402d8059102a044c0b0481582ba1bd439882131035084619c87fd06762054187833301fe044c0b3876b111a08442a78e510ca5084605a80190c7905760ae8211097a00640078823023e0c3a411c4f30a9d08460ae854f1d1a03fc3a4805900b6058c00480b50032084419c87df0676202c385c63d0665084600481d92435057628d815d04221cdc8be84608e0b0cec1b044618dea002402f805d00b601641098f7320163ffc732870b143108460ae88230a36002437a80b5014e017c02e805b00b21c1410887151ee6402c7ff8e650b860c5c39b86fb08c2070433c8ea306c9057641180090dea07640f0805b00b21c843a9811302b9208e2e184b50de21a7426080ff061d207606680cf143120664288f968deb207409d80b5014e1bd23bcc8190ef1208618b921a903b016c02c91a88ef3016c02c87789037016c02c81629033357405a80a71036082427b88190cc5206e3fd86631aba206600285c30de21a741878fc110751fee08b8e8c8ef3058c8d4871a8e33016c7cb90b300ba0c5c83145d19ef60cc2004c8351032002441985d10aaa209c38c881d09ea161440d47199032002441985c10de217442aa88270d3a017c02c85851036126427584031efa208a2e8c819001220cc2e086f10d3a017c02c9243080e12641c6881b0b0a209c1db881d225e2082004c779001202dc2d380a705fa174402e80590ff5002600488190ba220d441085c10de21a7437786a70a1e208c38c84ef10391c6625c805f00b601648b3912f099e03fc1c684030a52057c7a78718801317442a788351042170437c86bf0012206c378869d00b6016427a881d1d3212d48b38e6f0e6d3a6641080b50a36029c108871900b6016440e8fe90795174641085d11d32153a2e8c58109fe206c27588228a6b14d42e84e9989e2160440d475984b239e21c7c38f1d321d648765091963a3a462bd8ae09d1b0164848438f871e3a3474852099956161463a51e998ba161462b50e9979e16145ec509180b605827e2c33b24ca0b82340c0870d01062e0d6802103153ef62a18f7a9f53438c87883eb21f53e7e67a8cff09fe33aa096c4cb02593e7616882dd1795035606580d51db53ade16e82d7132933562c28c0c8e7712e466a4459988e344c19d8cb481e3032401980f088ab1cec7ce8eb708723ea20dec121036606f40e08fc481030204041909088a7115422c845321d13dd68f48402942b113c904449b817a10820ddc4a70b7106e665f8a1503c235120dac219055e09aa0d8c1b1037206cc0df8fbc836306d40d881bb1ee906d60da8f6480db01b424d802d1d5d3e2613a82a08d0f3e7c34391ee85970dcc1bc820105951c0e02980551f11074e20e922e8327074c0e3837520b103c607881930e05413e0d684ed209d08ce2aa82329f87)) (q (ReplayFast.packedGroup 6 0x50c7274019800a003c80984a10f2e125c05b400f800a003c00c805f00b2100c00d8783071a11843c2401b876e0ec43c685850efd0066002879a801f404c002c00f1aba006400780050faa001402e883a8033006c007800900b6016400c801d0b86198c37884b50d3a130407f831f02c10076007880c803700648a7800880331c6c007c1ff0a9e115400780190b861bc4357801b003a13d4274871d0e46029e27f9103085e44c200ec45500361c5400c800f03fe153c2e186ef0caa1bc434e80b9014e017c02c871f225e0e34201840708f644c43cc84fd0e46101427583428037006400781ff0a9e11542e186f90d7e1bc434e801b003a01743f087dd09da03c202ec05b024e3e5c1ce8182803b153c05a80a709ee13a4105875503be20948b1401b8b861be435f86ef0d4e00241ad84ff0972458c89a84bb0e7a13dc3ee4019801e11540ff854f017202d402d87310ffa049c00c889d0a321db200cc73109d213b443c81fb0ed5003e44684550e4211540ff854f001202d4053805b00b20064007801b003a13d427b809d0416061443e8753224e077c405861102da38cc09f8f64803b07fc2a7801b001202e402e805b00b2007422e84f9084221f4427886b0b86465437886f901fe3fa434e86bf21120764094836f0a4610b4826445d83fe115405a80a700b6016400c800f0416047c6da401b88aa07fc05a80a709da1f7c22e820b0035117605a80a700b60164276820b23511156004831f1d1a03fc02c805b02c607643fd81ff0a9e115443c888d07961a7435d90c70a46227423d84eb0d46219c43488c488ab002418f805900b6058c0ff854f03b2002402f805d00b6016481890b720c63e5c1b690b30e6e0c5c26587de868716b42574253896a47f2120c12708a9006e1ce801a84270c041208343063108468e6921883ff07fc25084ef09e21a8a0ffc1ff042213cc39e421183fe002410887fd063e1c5427384ef0fc21c243ee4211842608440ff87f9047215fc3f342138426063400c800f04a60c4a108c1ff0ff2160c3d0420f8a56100a0ffc00903fe0c7c108820f0e5e1cc42e186f70d921174287872309861634393858f0e5602e400e84f12355130e2e186ef0caa1bdc36480b500ba006439387c11d7216f418c83390c7a13cc1998fd50e1a05b438b445d80ba1f0483d420f89fa083c39887210b861bdc37786c90caa10142c687270f823ae42a985bd09960c72202c0090b9e0ce41a7872705c21c5a00dc05d00b601646da830b1cba439400d8890873b002402d805906de0da444b8db5061622c417ece4f062e3a22108c1ff09e60bf444684ef0421060e02d80590306393a17ec00900ba016c02c82fd024e393c7c3818311620dbc1858db485fb170c378869d09de21ac27987531026139c43e425982063c3a0ffc1ff042601743e0906283ff084c004805b00b200640079089235207fc129c4ef023d084e004805b00b208140b142118ed61ff443c820f03f61cc2107c009016a0164102831f0bdd07ee02d8019001e04ec08f887483cf3c647a2418380ba016c8778f8e82bb027c0d640f18e7e1cf205bc5810efd026619d904b04a100260ae80090641006e02e805904b2094c73c4009800a026442580050132002483a801b0b821bc434e81a1062203fc08b8663079620ea00dc099001200143ea85c10dee18fc00d82cd000a1dec11291011085006e00280990ef6017402c907e8013001404c80f10faa060c002877b00121ea405c80b7016a006400d85c10df619e47a8833906762004198833304fe18f482f84df0a31060e00280990ef603c43ea80a7001e060c0d082a50622044c335809d0a361d320d0c2390ab5060e002805d00b20a1c11c88410af222a442240f18132001442480b7014e017402c877b05fa060c078855d050d060e00288490afe2102078c2390b061ea204cc15d013203c40d0830b0472079c0c188770b061eca0f3c05f00b210148cb884d0b121eca0d0c0990342060c43c41a1801e006c078823d0132084400480b50032060c43687830af221cc4378fc50b0a2024426921f09f21c1a0c1c4c309ee13bc10940f1830606840788099098621dc2c0884c83071aac0d08099030621dc2bf886c81e303c405a80a7041e13bc0d08099001221dc0ec878305ba0d9c33a86f30b8621e20d0c00901e202640c1875110f2017402c87830e32153c10981e11cba0b3450c418381e202d4053805b00b2045c0af84ef041d026604c818301e3044c1884099830613cc0c184f9030603c404c854f0b821be435f8113097a016c02c815f03b2148c23d86a2813300240f38183031a04ec002805903421e5c16887cd047222cc2c288630132155c80041a180120b5c16e876f047215fc3c640f183ce1bac0c1852903ce0b340c184bd042204ec0ae800902ae1e6c16887cf03f622fc12185fd0aaa22d402e849907f6219c0d481a1073a3b8c7e880f11e6507ee02f805d00b2007400782870812101c11c84990791079e0f381830422016c02c81130c1a057c0fd879b031a04ec002805d00b2117483a8285117e06a41218ee50c2a39e2306c1e7030622340fdc4bd0a5207640fd854f0b821be435f852308f617f627c86a28a53044c02d805902bd079e0f38183042202dc05382fd08bb044c004805f00ba016c02c815f03b207ec2a790a320b6) (ReplayFast.packedGroup 6 0xd3c19a83771e3607bc3748f9b0b9e11ac370902c8a370d0c3748fd88307016c07881d300b603c40c184f9069e3b4419981330abe08847d890d520fa0c5c5ff89cf123248dc5fb41838306016c07881d3869e0cd47688333063e47cc9158e4d1e760c3c14a91bb043e0ae40f88201021a0674014827f083e1c520c1c18300b603c41a78ed1066604cc2af822121aa16147d881d320f9060e02d80f1069e0ccc099818283a70c5c5f941839a662fe44a181270abe3ec2078c0f1030634ac2a781d30307060c65d80f10b0a32dc2bc851b197900160028680859700141654233800a08ca15dc00505751c56002922e8e2300147fe470d800a463a2cdc0050b351c2e0028ee68e0f001469446f5800a44e2174c00505d11bce002909a8dd7001486246e9800a1fca35dc005210107b600281ec8d47001476f4695800a40ba1a5c00506951a260028fea891b00142464687800a3f3a33ac0050ed119ae00287808cc700148bf4617800a48c230ac0050c2d184600286888bfb001490545bd800a461a2a9c005237d0dfe00291c28687001489b4329800a441a060c00501810b0600282c080530014014418386fe03c40c183290af2146c69a43298306016c275834309f20dfc2a98d47142e34fc27f83290b0e15e40b38b75243e355a2a9c34301e2060c275837f24221af42bc84c30aa60784863851b1a75154e28d8d42898713e428d8a1288330784863437f83060d0c27c84eb0985060e20c834301e2016c1bf81830b0a349468d8a0d2422078435e82690c1a431c13a921f1a3213848f1437f8306016c19184b50b0a349468d92110b861d2435886bd0de215e434e912f09da346440790c709fe135c3cc91c90d2a0dfa20cc34301e2353c6a08d331a3a484435e84191422078484784fd0af617f46a54419a4221ac425a84ed1a723d8427f84d7085a44c21a1c34301e2106402d45018b0a349220cc4f1076309a4306839d8b2e485a1a1cd4f00b613c468e92110d6216242bd8b6d1a96139c4608d38837307741b341838b0a345a078c501073a14041d8850101e2106402d85530372486c19c8183242a0d0a2a9c57f0a0303c420c805b1a9e353465d8d411422437c2bb8d4b04ea18ac78844c39a9e32ec6998d41142234e422ac1e1085f21c4863441989e20462078c4f90a0203c427c8d1c868715e42bf8d548307161c2bf8b7280b7060c275805a864f165c20c41d39a56161468a405b80b6058613485bc80b7058422a842f0306139c02d860d0b2e156c85c405b9d56074c6a78d1d17f20c0402d858916d9016e755859705e23e4c03f84ab01be016c15085c10672099419386f082c311542a984c302c209a40c184550aa6130c0b083430c19074e00280bf015a02f40e9460d8b0e3c821a1c5970686417c2b7826f06b201fc2ad85b48687137431b41619a9e347465d8d41142207841a181608bfb3f7482f42698b0a09a22dec1611a39154e276818288ab060c27584548a5312d42e086f10d3a47f429e912e8a0315fc2c28d2288ab11542bf80f11a45130e273818288ab060c27580f11a3910be0c184eb23d1101627f8328842f090c8aa41ffa37a45ca0c1c2170306154c6954183842e14a428084c3030607fc202821708aa10bc5ba8a171a8e45844a585bd0afa355a2dec005063e0a3c2cb824523e60c3c08a90c50967087c451442f885e12cc2c38b24885f12dc2158b6d142235040b6857d085d115622a8c5c842f10140ff81830c1a085c69685791a55085e0c181ff080a183427c85fd0b7a085c69c45bd8b7a1842306c2f10b2e16e421f856c8b7b16f428d86150c1a15e487a91611a8518562bc8a128c2328442788d4122c2250c306c31f000a3cac17891af1c8e0d4c100909b0fe6123c2dc429d8a660a722fec18303fe31742bc851b18bd16f624e855b239d154e2c38b64880b10140c181ff1a56153e2bc851b1a5914a669c858716d1140627c8182880b130c20281ff0306140428d821709f215e46a18a13197a05b419484ff1a69146e2ad850f8b2e18dc21f85b48a0334e465d8d4109f228440b6832909fe34ca261c4f1030510160c181ff18ba318c2028c4888ab161c59b440589e2316c27c89e303c215e462f8343a4361e2c39b41ff880a11541d88455068615fc0ff8d3c896712dc2e086f10d3a11768fe853d025111560c18d3918ba353c6a68577096e10ac27c84f1142235040b6842fa2ce170408286f10d3a1abc0948f59241e140406c44059a5e15fc69543b18afe35620ffc4b717fa07fc6a8439d8afe32fa1a1c57f18c1085e2bc8d3a8307060c68a8d19042e315a134c5791a41085e6928d1d096e347c5f981ff8a5e0c0473f4183823216140c141fb8ab622a20c1cd4917f2156c5648f31048641f20b0c57b1a9504660788d230afe3472078c5810b0a353205cc27b066102de050875d008a152205ac55d0a8902462ae877680bf34c47ed8d4e80bb417c19983c50ad9016e00291370b2e0ddc2dc84190dd1016641f905e803b00d4146821701224664134401b89961a1a00cc0050232406a007c3ed20d5002618f8746800b0014007879b0032153c23d805b00b2002400d871102c60764259401b8a9e016c02c90e7096500262a7800909d21e1c3cc8784801300242e086f90d7e1bc434e854f063e1c4402d80590f061e1439985230796))) (q (q (ReplayFast.packedGroup 6 0x20942bc85c10de21a74190866d10ee13bc45884e709e215ec76248b1861a0c3c278823701fe139c08f80f906660ce47798e591482471c4b848778af22094190820d10ed22768dc83e90ab520ae36e8221066119b62e086f10d3a280c499866d09de335c40984e719e119b6190820d0cda20aa068c14b1e0a03448dc482b95720c34681821d04863ffa412c579105613dc19084f30b821be430d86f10d3a0c3c08780ff026a3e5c36c83cb104920ae7d38579064220ac7d282310fce00944998ce5026a3f7a44bc1ab1c8521ae435917291232ca472c8b2a911b295c4c191d3194d222e5d9900d1705212e4258a569113329c2c28c70910737f42c28d7c90fb15f42bd8b4e8f4b15dc2be8b5e828712d40a144d18b861bc434e8577225e1e921c1c135026e48ac864802301760e0a18ac57d0af62c9a0a1c53310fe0f5c2a8831509a101ce7d88137219a01cc0e38f631d3a050c812475b8eb601cc7ef415d826e48ac86580a9038e05723adcfdf026e432c0e3875a90f315f45a948778cda403a43ad041168d21ce27a8bc690e313c4482486f89e22e02436c58d06723f3242cc859139921ae0c78e3690c728240f18a508cdb218c720866d19f102c61a780b087bb00bc1ee417181e605c2386c0890e191bd60db9182866b0cd437a40fb866a03ea34ac6950619219e4bd857f0aee30ea431ca0311ae078c525485993b2078c4664851a1960c3a412c9691bb62094611484f99b60f2c674484d945e0f2c51d484b8b0a28821e4c04b079121261cd839918c9211625c91fc9087139c2788d7c908336940938960907f33a42308cda8e771cec669483b95ca3dfc5714835896a20ce8fe86f0904b078c412482799ca0f2c66b4825828a049c2768da3104739646e842ff846a1c6a14dc29b05fd208627a8594811b170450c86f1059a189c04682a4903b058c07b84108bdb277c53189c7141217b44f9481ba0420dda0b2ca2b079628da07bc16501ee058a40ac2a9116d203664984ff190d202e2998a54901316146b14801846608e408683108ffb08dc08a83108bff3cec7268ecd0bfd1fee4d4808f15b91fe67528ebf1d5a3ed23f9c37306ea07bc1a140f18b9a03c23dcc6752441108e7308423080d0d363dc834c8e2b12dc38a47e780320c3a3c9c16d0f251f863f08b2f0af22cc23f0c57d0b0e30ea3efc30d105a0cc23eed2351daa34123ecc30d061e004c7af47d59dfa3c323e7cfb71f8d1f360f0919c8f832fec2be8b248f37023c3cd47b98b1215ec5e0434d9b2a302c5c08ccb069a31ba3d9c2f10a9d1ea6685857d16b50efe1df83af00511e863d08b630af62dc23d0c57d0b1234820bec311061a045c19040df81be3a9a097c17d025d1e6e0818eae8d0f1a1c6aa857d16e51a1e2bb858316e1130e18084c2869b099c301434b863e0d341a582010d0d192e325852c8f2f0eb42a1478d8ade15cc3c5c5a108411e1e1749096849345642c082488f0b266c54c816d15691e0e2ce85b48f0301bc0af477f8b0616045c0477b999e16245af4775931e15f4489476f811e333a3b6c0bb01520bea3b5c4c5020628d23b4cf071fde06448114767808245b42da476382b21e3a3afc07f22b91d7613f82b901563e623adce871e92050c8074755a172473c38891ae893f127c24780c08ea7468c70f47518b0a15e46ca474d804e005c11e474788da16c4252800506ed1d0e6f183cb1b791cf605691768e7315e453f473589261294060472f802a08dc18880431c8504ce0998332823b04743974733870a0f82398c0f903111cbe08880288e4f05b4202472181f2047a38cce9d20fe456c12590ae88bb12dc22e460d86720022280c41f0ad9130e1338720876313fc3ca405d8b2e0172134c4ff09721e5202dc05b0a0107ee90c859720be44747c9405b8762016a08cc40f024e090c7c2405b8e32016c306811909861c6402d82f109ea07ec13447238a5e39fa38ccc5d0e323504261805b229e13a427a894309ee34e468e85c3142205b437886f903be189c35f852308760662390c40f097205b455f84da8987130c1d8c11900b613d41d8811900b613d468e85890af62db41ce8d4a8987016c39084c30e321c8c393805a8e5705b4407472789d213d42c28d191a36315c81b8bf28e47130c38c8d4118ba078402d84e91a7205b432f8bf88e4332ec2c284f5196d14066a7805b09ea1402306c4f50c191c7e0f18e368987016c27b8a11023215e42c284c314191c760b686a88233046402d471989de016a38ac16d2209046627a81188d03071c09b464b815a02f4104442d9f5a3e842168faa886b10d421684391c7102c605886f28a2716942e741c182360c3a0c1c33b03c6192c8a6412d838203bc09640f18a26146c84b86e880b7016c07881830d02016c0788715030703c402d81d30306349c0c1893b00b603c41a7855f06662fd409381331f61060e02d80f103061c64340c681069e3b4419981d30ab61c7c05d81d7038a417c90c871c8e3f0d3c1998ed1066a1c7c17a82f106861ba438b85150b9d1c7e1bb88a9041603a405591cf0e3b20b413f871ba3f20c4238cc05b01e21c540c1451b85ea146a38ac4e70d020d3c199855b0e2a1c5c0fa851306ee14b42d885ce8e2f06148ed801306211c5690c852b239d1a061a784f30a9e0bc4010863720be0f14893454f89da) (ReplayFast.packedGroup 6 0x1c7c40fc7d1225d0bde25085550d6e4604765905905ee415c400d15708151d8e0e084f11d251cee1c484028c37338439d437d89de07060e085c10dee1bbc36486a706fa186c3b188790f5315f45a88b4d02861ea23b1c5c10de20df430d869d0ec6334c3efc23906221e9e07f84c5071a3fe23b1c37d047207042e0861b0dee1b2438f87d108c11c7e65c8cd911722ac230dc0d1022e488c27a887c86fb0df430d81c10b821bbc35386f70d9215e465d8cd70286340a30dc5790af613d466441c1838203442e086f70d92186c38f876302d333ac0b48ab28ec7170437b86c90de21a743d281dda44603fc08683cb03b91c7e35b922d10f91c4e91684fa8d6f49c4400461b838203440cd861b0f490df62bc8ce483830fa406885c10de21a740e0857b0af233944138cd701fe118468185c10dee1b2431f813b0a660c441128ab90486097c12e8551019e0df2336c2430d6d07062e086f10d5e13a427a85790381186e2aa83b7232e42143b190c086cb09c419ec337039e476a0f1c797065215120eec81f04663374558858f19b107066648cf919ca1c4c67841b98aaa47da0cdc3b71ff105a62c78ce681a3066c0688a9517da247c2e286fb0cf205a4598919d03c60d8c61a41698336034448f8a9517da171437d86790df21afc3f887f5064207045ed816913ba07748e381b905560cf416e82db06c61b4461a820d1876464c80885850a46156c22b83e923710b4e66a8c3a8383066c068891f17da0c840b489dd238e0ce4186830f066608dc38f872082d3066c0688321061a08e461d85851f7103460cd80d106421704378869d03822584187816901fe39642738972838313bc0b4c3210336034433685c10de21a740e08961061e03fc72c84ed12e503462e086fb0cf2066c19082d306ca03440b4833906761f7c30d87a711811f7e45889f11d862d1a3d3c19b0b821bec33c82d306ca03440b48339064222fc18787df0666044405d863c8c370c84186830f066201241234169a38e0d7c4d482d113890346169819b06ca170437c86bf0c361bbc32a86f10d3a2aec5038b5d1122314410987a719b6204c67984e7140e040c418882f0c4e236c67e888d0b0616248c9852302d2034245fc19b05a619b2448c19b05a60d942e086f10c4e0c84186830f009244ac07f816701f2047c277888d940e236c0cb436585a6066c190889106ca1b4444688bf119a474c278884a919b16142788c70917f066c33648b19552474c4d4436591220b4c0cd8321061a0c3c11c823701fe0d9408f80f906660ce48e38a2f109646542758a448cdb0c8433643658642066c1698891061e03fc186882b09de170437d86790df2186c46d820d10ee47140a58fff04ae0c5c1b2489185a61704378869d03360c8450388b119b6204c67986d11a0a161444848b191621b4468248b18b0a13d4666489189d633323d3c19b05a60c8438fc4ef0cdb236c7f842d383360b4c33688910f4e13cc2e086fb0cf21c7c8ce8f5103c60cec64f471f968e1c7c5d947a795520cec27987a7161122463368fd290b32e4c8ca8ba88cdb0c84368866c9013131463e475b962215fc58d466d83360b4c19084f30cda161427c875a8cdb383c0f187a71c6e0ce43368ca68eb7361c0f187a71c6e0ce4638866d8666068c18745ed901236fa169c19b05a60d365ae84f9207d0b4e0cd82d311623412169c19b0b0a13e4666419b869a066c169857d11fd0b4e1a6819b064215e4368891c833715f41a6819b05a61714378869d135e15ec59384f51652040c275889085a7066c1a6857d0af613e4593419b86421b441a685ed0cda171437c861b0de21a7431382850eb615e42bd89db183207748e38103246e47140a5819b01ea0b4c90285fa8eb719b42f6834d064213bc106900f03ba2162068c45701a119b61a683210da22fac336858509e22f82336c34d064217b44e68be9041a24ca2f6c3210da20d342bc857b09f230221a6c3210eb60d344a182f90f4a15dc47d890112250d362bb834d0cda1d6c2e086fb0cf21bc43308321128623344bd88c10bda07748e988be92f713bc466834d0eb6242c1908ff0917f22fc8ce8b489287231c336490b83ba218a480c2d121312336336875b118e1e92465c2351f49231e19086d0918b157486048bf9356474c55548b58b0a23aa43bc20d1192403a438c58518e51d6e190866d069a1b4445a875b118a22fc2bd88c7119621dc2be887090ef170437d86790dde195437b86c903ba467443b48cb89de2302463c57b0afa13c453848bf8afa170436888c70dee1b2445f89b4918f15f44ca48c58eb60c84336834d0da2083446288cd201d23161a6820d0eb60c8433686d1118e23142be88ca918b078c807475b864219b436888c5064219b41a686d1116a2404485875b05fe339c126824320c5242e190866d069a1b44277890a91830bfc186830f11823c0a485c32112162314106857d16ae24ce0ef900e921715f44d949018afa29b2466c1dd03c215f448548c78afa26fa462c57d1201230611d8720917f270c4dd88b98a66090c45bc3d70aa10d36336832111623f4c27c88b3043a418c1a682430afa15ec53848b5864219b42aa90c091670c8418648b184723e9243bc877121e2d148c28b9c90ef14cc1218ed30aa22cdc1eb8b3c904b0c04913466d8cda21dc2788eb48cdb)) (q (ReplayFast.packedGroup 6 0x1bec33c86f70d9218fc37886c702761d8c6c38d8f15ba07841b3921b059e0b6c1a084e91b2a0c448ea852f0cda090c112842f1d7214fc12f846307da00023b1c5851c1e07842748dfd085e37923a9c16510951c168b2864c8acb159406580d102ca1c1466d410789f213cc083456783823252083c567020e1c162e086918de2182e34e87de820f159c2e086f10d3a063406580d102761a4442f8d8f1ae2216c25a912f073e0e5429e81070c161b8a348c5c10de21a742b380cb0d2216146f2912f086e1e6427688828d2337748c68e0e8c57181c12f4567819603442b381651b6e36941248dc509da36b41c883d70d6e34b22b3c0cb09ee17b22b2c0cb199a161468245638ca61ca408280948a1707843824507896e20ca0e0ce5901fe0c420b4ccc30252331a0b2c1172445032e0e081650196050e2788bc6819705a40e081650196034417b84f10b821bbc35386f70d923d742be857b0f422de40a1886e89a313c442e41c182ca032c0b481c10b821bc434e87df09e209221bec577191907060b481650196034435b84f10b821bc411c869d0ca207020b4c16509e213440b280cb02d21704378866109ce3bcc28385790af639c41be8edd1af1141e27385c10de21a74283816706660ce4738857b243615e40c783cb1ad9141e2e086f70d921bc4357857b0af235e456c920f0ac6159475c875289a313cc0b2437d8af2142a0b2c0cb02d203441be84d102ca159c28385c10de215f431586910f4a170437c86bf0ec51e962be8b990f4a2d023b1c1e11c6e2cf486384eb167d1a462be89b10f4a26ea315cb3b13721c7c5c6450781a205a4065837d09a205942b3842b0b821be435f86f10d3a04ec2be862b0ca2089489581670a0e170437c86bf0de2189c3db89bb1732194c0f0908f0e52041490d8a190a4619ae22b80c906821d8a283c57d0a7610ac2e086ef0d4e1bdc364863f0de21abc34e912f079600e4335850714f22ec42998243028644042a8825f05b60f6433f45078856170437c86bf0de21abc31381e1211e4694394921b1432141428380c9067e1a4427587ba8cd726fc8d284eb1379194618880ff0fa21312315c9b9171a2e240f090c709d62e2a2b3c5c10df619e437b86c90de21a7433082391cda140c2bb85670c9a321464685c10df21afc37b86c90d6e18ac5508c8903c2423c2998eb910da486a326c239103d18ae2e086ef0d4e1bdc36489e713c6050c4f7456798fe31dc35b8c59153e22e463d4503847249c43fe8311021a3fe41d6802909d60d920b2c42b02ca170437c86bf0dde1a9c37b86c90af215dc2be87cf1dfa2e6c5d787c50f860784847921b1432148c2828507067e035c8dc8143177105960b285c10df21afc37885790a06159c6438a370e3e376a2b3c4b50ace27b464d908f09d62032281cc791f5e1c7c51541658b821be435f81650af215dc328864d1bce078486384eb1bfd05962e086f90d7e05942bc866b0af2169c21585c10df21afc37d84eb10aa28dc6ed8881110a2bd46e881e10c56423c90d8a190a460a5422b85031061215611285790b821bbc35386f70d9218fc378869d225e0e3442a8b0510f2016c0a18e0c90f3126470685331dd121562d3842b0b821be435f86f10d5e1bec3d488931482225457f81e10c56423c90d8a190a460a54282850710630cfc16d847b105f22742dd47a9901e440c3cc8167081a11ec19b829908a119ae6d18db31456078486384eb1b5505962e086f10d3a0c4407f857902ca02340f08faf0796376a268c4f906fb032c0b480d106fa13443d480d102d2032c1be866b09a2170437c86bf0de21a742be857b16fa3d745bc89b703c20f2c847921b01fe13f419c8311104f0cc444385ce89a308e493885c10de21a7418880ff021a3fe41c684c509a208cc0e0466b819605a433580210f531704378857d0af63d745bc8b390f4b12d42b3c6030ace47f2335c0d10226488c1be44d189a209221bec85d06fa032c0b485790b2a170437c86bf0dde1a9c37b86c90b4e15ec7428e711de6215c42a8d6d15b20784847921b1432148c2828507067e0b6c8dc81431b190df606581690b821bc41be85790a16180c779857b0ace094c6b6450b8af631b21bec0d101963e941be850a88831614635437da27646dc11884ed0af2044c09d817706fa0ccc19b8441053206b40fb866b0dd216dc2dc84930ab50df60c685c10de21abc0b3817906fa00a41bd87a5101e368c7ab8d6c8f4b1704378869d1b56224c6e888951bf612d41e5912f0a6621fc01c81070c170c14181860a86fb36cc6c18f571be9032e27784f501a205a41be84f7022e488c065857d0af62df44db871f1671032e06881690b821bc41be84f7022e488c37c86bf0c4e05f489581670afa15ec5be89b716f21eb40f08729211e194c90d85230066032c28285070ec70cfc348471f83c238da1bec4f509ee05a42bc857b1d0a39c46b681e1085e13a46bc41c18b821bdc364857b1ac234546ad81c10a6622da0eec1730e51041e34e84b507961b8c1828106838335841218ad082d307043b1837d09de03443d281dd0b821bdc364871f02d107762e086f70d921bc434e87a503ba05a21bec37d01a207043b182f7104e21e42e086ef0d4e1bdc36487a8904f1704378869d09ce186c38f8cd3098203fc911471f84721bdc36486f10d3a) (ReplayFast.packedGroup 6 0x5943488c1a820f000404682d2819702340008fb90002023406885851876044c91180998b122cc2046c08d09e20262046c00101a20264065808d09ea10ac2e286f10df21bec2be86270d7e19e45948b230f3e1e8c59684f9135e29a40f0908f0a460d9c1b084570386035c16783390d8217c42b18167066613ac590816d1655023627a9223047203fc0898ff9071a1714378869d098a2f8c60b89d303c20232065c0010fc20a140658099085600042e286f10df21bec2bc86270d7e19e45f587e50fd230cc60c84f913b60784847852306ce0d8422b80d706720aac0e186c10be2158c0b3833309d62f640b68c2a819713d404cc0010132032c2e2857b062a1bc43058c008197026400080d102ca0c5204cc001012b15e42bd8c08800302642788001178e032c0008099020e13bc2e086f70c7e1bc434e80951eba162456e8d951ea6210c11281c0812b025404c80d10196000427785c10de21a7417b8b8317262e7c7b88b70820f058427880998002032c083809502d605c42e086f10df6198433c81970132327c0958bb28133170437d8679036a02640f0919d1c6e2aa204cc5c10df619e4378866113e202640ee41b5968e142c4e2419789ea170437b863f0de21a740cb8bb3161236dc32882251ea638520cbc4f50b821bec33c86f10d3a189c21581970ca208948958167036a07740f0872905260d9a0eec5c10dee18fc4d48f5314b906d62e086fb0cf21be435f86f10c4e1f1c4e281e10ca6423c39483672436148c082866a832f28bc5c987cd15d505c604a816b0002032c0838cfd140e05c462885c10de21abc2758cf30fc633a20b8c5c10de21a7427a8cdb0ca244ac0b384eb19e6203c674416b8002032c08381610b821bc437d86610cf205ac43a8b7d067609441b0835f03c20a2c4e2416b819605842e086fb0cf21be435f86f10d3a189c083809500022df40b88f5d0ca244ac0b3816b138a2e0c0f087290876148a0b8c00116fa034404a80cb0b821bec33c86f90d7e1bc43138107022e05f48cb912b0f42059c0b8816b8b1205ac5104171938a0784445416b83c21ca48ce87fa82c300040658f12820f000406580d10276041c27c85c10df619e437c86bf0dde195437886610042063443a8b7d06020cec8b9825110a640741b0835f063619bc153821903ca0a2c13586431706191c23e81710a3d041e00080cb0699025600084d1012a170437d86790002032c083816114ae2eec70781e1233a2c420b0c1610b0e1f545d9871f168d05862e086fb0cf21be435f86f10c4e161c3ea85850f8e2ecc0f0836724360aac19c83410666059c39486530e6e148c01980c9229104ae19d825105160d7a083c0011f4d02563ee8001819603440838001012a08e40b292230a0603fc7fc838d0256170437886fb0cc21a7433c8e6d101104ae0b28cdb22ca1e9a04ac00109e2000408382850196034409d8161012a13d409585c10df619e437786550de21a7433081971b6e327c180833b22e60944429831b06c219bc0b581b5031e19141e583d0832f170437d86790df21afc378869d0c4e07843b0836724360d0419f833b18fa2044291873701ae462422b85f10146189464581e10a4611841e590c723de04040ee412b8b821bbc32a86f10cc2295c51789f106020cec8b9825110a614a418d866f01e606d4338812a812b05840658001020e15942b380951c1e36dc584819701fe04140808311044a37742bf88a71156170437884b508c20e5429e86e30606175436a85c10dee1b2431f8e150cda3ae488083db055a164a0cbcdb70b821bc434e83cb1bb902562e086fb0cf21bc431381e10ec20d9c90d8339067e0ccc0b381970e5203fc0198311044a02542d382dd0eb502562158285019202542fc85db0be2170437c86bf0dee18fc17185230e6e462402a805104bd159e2e086f10d5e1a745178a4f14762134275912f01fe29141c687a90621159627a800082c3032c0008d0502c2314427a8cdb0b821bc422e84eb19e5117634e845c82c3032c0008cfd0b821bc434e86af09ea213c07f81610621118e29e86e282c313ac674883f19e60e343d4400181a2032c08385650b821bc434e800102c2198437d8679047239b423185d30bda31f427385668bdb03440658565020e00040b085c10de21bec33c82390d3a49c43fe83111d42043413882211ff200a433a83850ca2032c5758dc5048634b471a8da48ba708e42e086f10d3a0c4407f87a7011a07846db44638fbe28ba0b0c0cb020e159406880010bda05843a980ff0622089406581070aca170437880d10002212c2f6859502c2363c2318d8709ce35f425b87530202041456e885b10be169c37b86c90c7e35c423083950a7a1b8c6ca83030cda440475c85d307b60b3c36985928ea71704378869d01960f2c6b8446390b6217c2d385c10df619e437c86bf03c2148c1b3921b0e6e11ec22b80d7059a0aac1a0882e82c3032c08385650b821bc442586610b0a118c70784e71bfa058476e8ca682c3032c08385650b821bc40688001109617b434e858508c6383c2738dfd1cb203fc188882b0196161406881070b2a15942e086f10002212c2f684631c1e2c4434e8de508c23dc421b81610942454470f44638b0a170437c86bf0de2189c0f08523243638dc21d8339194e3e3439440018ea613bc08b81650b82))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc0c9d10b0b9d02c624a80b0803f035c0c9801f03eb0ddc2e485b680e7113403f401f832600c4153801f00e607d406b82f1032600c42da924105be058a0fac2a706d2035c00f8193006216c40fa85250b9d07d623485b106d20bd417881f50c3e058c039c073024236d20fac449202a173a0c9c3c3032507562d385ad23a20b9c157802b1cce3a0c7278e811d3e3a540d982268327035c018801f03aa0ddc8648db5034207d41f585b92482064a1f5c0d70062007c0ea83770dba43246da81a103ea169c1ad83c702c611a4157802b1cce3a0c7458e4f1c7a39143078039036606540779170878f113473d41d580620a9c00f80d705e20da42d785b303aa0f0e11d855a83ab0f0c6da81d50b9d0f0e0fa8163126a11d42e742a7861e007e06b80310616012487988511c8e0dd408f8025054e007c36e91a909e2427c1f1861f078d007e06b80310616012487988511c8e047c01282a701f2007c1ba91a90dba0f8c1e182df078f23a44a2874f12310f0e17a855300ea139427d848f01610a9e2d981f507c646a40c9c93502c7251c2be890280630c7c01890c082633cac3aa40e18b6217a403ac43f210500c618f803101c201d2034c449078100c618f830d063e0c3c02480d702620c7c1b983790dba06840fa916b206200c4566857d14dd00c618f813b06b61c9481885a70b5a0a9a015d201055201a4015803082630c7c18780d705e20c7c0b181310325058e06b82f10786197418f816306da20643e0408b908e20dc40187ab0e96022c41e43c381ae16cc178804903ea0c7c39241f58a8207d21b8c0c70c59006e144801a85cf10fc73442b58486347a157c4911cf1033e73c907307de41e2034c0cf04ae0b9c31d806882870abc15a82b32119035e0a1833f01ad051e18f847d00e9050e18f80d700ea11f406b400f801e0faa06bc14706b60dc40a1871b0aba3a7486080d70e3223e454a8af700e605042b28fba8287051c1b881431d3a43041858f630aca263c2bf8583130608e448841438786157c11c81428787051c1b8835b0aba0f0c11c86871d3a14a41c690c10616035c7b1856512d611844b043c38aba14821c1c5651ec50ae64c78583122107d67e483c6837b197436e8372828f0dc419f855d028e15142b3814706e2157474e823b04720ae427881f5213e44b41e180a11dda3ec47b183851e1200b487b813f018a0e0c7b180ef06b635d429585250c7a40940de822d22e10ae61b881470ace08e411d82ff0aba0ae484986870ad21e5c224844305be43dc1f085628ad30f0c254838505bd159e0a3855d0a96051c11c855d0a1a1a1a2b2c13f00e50e0e87d82df086224e215cc221070609fc894907d1f620ae424590d5062e002a2b1c56921fd14a68718e9d0c3e0fc487d84a90f2e4742268c50d00b5051e0a383710aba016c290850d071a0c342e286f10d3a15e4268452180b6143402683c1078e0e1422482de8a1b3a74871861f07e211a487d450b804a005c08f44d1862203fc86684c50db23ec2258c3f123a243ea256c4eb178d0536116814d11a223541cb88d28947240c2c48938892341b41f69072891702ac05d820a88fb0c7c070443b9dde3e5c85f8ef9216e42f400d90b487eb20741ba4371863e2312059c4a90166078a0c9c81d03260dc2071c31f218101d6189803d224201d407183788327058c0c985ee81c3038493043eb9cee39cc1f58e74801f003c1f883ef20cd003e0079070805b00b40158eae87a3012c0268312806300c477f436786d2173a03dd13b00f50d3647e8afb152e090457040b3814a02cc25843418f124764189433f8f124764188431585be13d4254414b823a0c3a0a3c14b028e15dc6ac41f5826e075405480bd03ea12b429642f7824e2bea171c127187d0b5e6d48127183d051e2bb8146820f041c85a41479326299c6f98dcf02061cfc352861d188e2c7c0938067028d0b3e69b8a171a62351c4a58bff03be1cfc0818ec6857f25fc0938c388563296c6558c3f0cca3802153d0c31d0e42648318ef9056a033c81e91ac853b385c6ef83d71a8906d61e584b506020a720b8cda718fe1f8c6d740d79a22035c0b889911be2311453282a71b9a13bc0b8899114ca37c462282a71b9a06d471742a7824e230c081873f05621a9427e861d028a07640ef8e1b0a5a124425186f30b9e0ddc0eec2bf0b4906d64c88a651c36077c6f884f509d2367470488690d263dfa0cbc3390d9e3ae20b8c639063e05820b5cc1b15d6090c6e240d79a22035c0a5c31f029605863688d9a82970c7c7f94149a16a1c9488b8469020f3a1c1f690b681af29946228b1d1aae264471780d71b9a041c2778e1a820f019c24381df0a461af430c8149024e37c206bc06701ae367408384f11c35035e24080d6825718fc32c4107890e077c03381030a461b0c0a540d7872e040c1fa868d0989034616e82d714e1026652c816d1bfd0236501816d19e10006000808d06c600040468bed0196277461a81e10132034427a8c1b0b8a1bc437d869d0cf21f7c3fb8b3081a300043f08001011a30d45f680cb13ba026461d84f5183610ac14281e10fe21fd42e2921b0de21be437d83390c4e1a7435f86790a4614841b3845703860aac06b91890c0a17c434c86b50ac6059c1998bdb0afe05b424586d70a190266000808d01a2303408380990b8a) (q (ReplayFast.packedGroup 6 0xdc200dc01b005e007c454802f0102007c03a830d00f61c6c00d854505ea092c1b480690b6a49042cd82df035e3a7438c904921e243ec83e90d515861df456583db07b901d600f801b005e01d4058836f0b6e16ec2cc8469156e11242a18226816301d400f8081005e04c406485bb01620dca064c075003e0204099802f0262006c91e856f248216c416f80da80eb007c01781f5003e006c01782f105da01d41b485970191036e02d8543206a110c7eb40c98b6a0324199837f20bd032691d856e80d301a402d4075805e006c2cb801b0ade3cec91e401f803600bc00f80c900e9007e017801b0b2e020400d802f003e1c6c06483770b7215bc18885f320320d3c89940c98102006c017801f0e360c3417885af06d215bc83083110666074482f401f805e006c064801f06de01d62cb85b901d214ac03a856c803f0c3c0648081005e006c00f837303920a9c92e401f85e2007a064c02f0036165c040801b005e032418580db06ee43246da86dd06b615bc2dc821f0ab608e411d85410ada48a41e3843f0299036e040801b005e032418585af0b660da42b7923d056e036c1998db502ce15b4206911f09c224d449f894b127612dc3f784da8193391c1bc830f003f0bd48fc8049047a047c00f80f9224e48f2040c0e3003600bc8f9831f010208040f8830f009203241b9889f0b3615bc370861681930c7c2d7856f0112087c33180470dd5020618f91e706f20dd402485af0ade022410f923d0dd60d2c023c41b0ad900c6123856e805f0d6c01880470e36157474e8719209200bc0409025118a0dac1b790d5215e0aac1159093044241f406483170d023ec2064c04f150e2a5c5458a8d07361182040c0470aba00c42a28e9d0e361c64064831303d60202064c0ff21963ec40a088ef11da1d2447e4073888a401a023d1f30063011c2ae803100e620ac099830b01b60b641b5836f0192150c7f68047006215740398133061607340e282a705be0b140f5c3831d39032678b907d1d3a3ec47b18f09215e43542b280c90c5d04ce1878049023e03e489340318aba011c00d807302660c2c06d8db503d6447c01885430e6615b2018c031204a3d8c0ca8f091e2e15ca162c05b0472039a0f5c01b008e157403981330616036c6da877106d20cc413a916f01d60b7c07341339e76011a073c9490b06240a06dd0c9026501ce0e980478036157402388c5063e036c11a823900e609f4162848b0ada13c43bb40db8aba231418f804706de0c2c74e90af1ec615940408257043a41f206bc0e7210d020647d857f11e9011e2ae801b118a0c7c1858047046a08e4039906122660dda039c5430ae6110c776404780b63a748128f630aca00c40ca8f091e2e15cc88f80470c3d00c646e857f11ad007e11c91e10add006e00d8031003e1e24188401f8062006c38d80d7003e0204039830d06220b640e681eb08a501ce03980818062006c00f871b01ae0b3c040830d062207ac78183cf07aa03e41bb8287023e0cbc021829101b507ae8e785f32031020606b801b00621c6c167801f20660f5404085bb0062006c0f5801f07aa0f0a040c01b003e035c17a808087ab006c2a2408180b641fc03482df1fda0b7c88f90e307aa11442da845f013501a603484690c3d007e018801b0e36007c04083eb061a0c4478182d908a7067413f84e709150fae0408073803e00c400d871b050201cc1b7824d051a0754148916b0621020600f803100361c6c06b807301021dc41e7c2ed06d209fc19842cf849645ec1bb408187d6035c04082e706ed0a3614688bd1cd6095c81d428da0b61d64815408180360c44018807301ae156c17a801b003e0fac38d82810b5e0da42a48a151fda0e34126853b01fe4334025909f023e13c4275844301da03e40d885cf09fa018c0b182cf0b821bc434e84c50f3a464c50740638102015c067814300ce46d401a81d50a420a340318065045e18d492886c1079e114c875452191ee239447788f911e6238c47884918a660c042fb41d583aa29fc2998a7c806b11f401a40679cd6411c1f79044806b1244033889b1d2e38f474a80d5006a45e2248c90f048623fa23ec47d04aa0a3671e828d1d0111f68158ee5051a414a1f5c55b003600c42a481eb8892427c18841d5950629d45358a6914e6072e41a85c0834316cc0ea88ff0486238206dc73914f501ce00d830c803f00c400d871b01ae138c80c801f01b60c341b580731f263b5c188833301f207aa039c2a70a5601ca00fc0d7003600c438d9033069e486200dc03123b2035c00f801b03420dbc2dd801f003600c40e585430062006c00f81cb078711a4113c61f00b5072e153852b089201fa058c1c901d202c410541a1a182006e1f583c301ae00c40d08227003e16e42ad82ff0036178416c401b81ae0fac11385b924820f0c01881a10ab6150449a823b05920c2c00f81d920aa124405481c70396026c0b1801b0a42079c275847c8923035c2dc9241006204dc2488521a48224d43d04491926a00c40ec84f109d6448c245911b02c617f400d81e708fb2a6c562899d21422b0200dce971d063a2c7278e3d1d023a3c00d8e9a83cf113412b81e6889b3cdc09f8f8687d7007c1e1836b0062035c2d680e903250f0e06b8031003e089c1b981c9054e0b9e2e485b8854f14ac3764227803e00c406b82f506da) (ReplayFast.packedGroup 6 0x31e06380c88293244c4e38b49172a2ed48b08baa8287373c6238a671c16199465a4131882e15ca091c4670cd21002085cd9f0b0a38a2073c0e70b0616042bf8b7e81cf039c5de85891b21039e2c28587170903865338dcf1c1632d44c991611c3903562c185871c5103262c185871309031e2c1858714b238446548dc122c237fa05cc30d04621f9a059c4ef0fb102c6547899715222a2c47191611509022e48d824312a902065778a830f362b82034c6f70c7e097403f858900d101fe5b782431649007672d8e891d2e38f47408e6b1cce03540c8801c80eb226c12a888e80d30ad45f94063916a23d2027c8bb1c620fb47648eaf009e064478f405781de042a027cf2d07da3cba01ac0c722e100be2bc8577162500ae54485851525000e017801b09f2000c02b90c08007006c015804f09ee000c02b8035009a018c279856904720c2c0f580e6806b006c279801b00c600ac27b912d026a015c7aa8003031a0d6c2548fed05be1c647d890f1006a132c56140679d7647ec76d406581720082015c0572182006c27c801b0056015c2a3830b00c6019400184f3035d0196001801b0162187c8e8802509e602ca031c31f03f247fa02bc0030ab900ae00d84f9003613cc00184a90192157c001c02b1fda000a027c4f709f20f02001c02b003613dc27684f909e63d541e0800304720bc427190430a9e11dc31b82828007006c27b802b09f20f048968f551f2a13cc098813500060f44351804f0a8206f431b875d00ae16ec2da82f50b3a1bcc3f9405780ae0bd42d890150b9e0db48d485b101c248e44c440578b6e0de43888372809f0c34001c01b1f2a13dc01584f9225a0f0409a8f5509e613b4001854106161c2c31b804f1b6a128c16f86fd00fe062a027c4f309f20dbc03a4003803613dc01584f90782151400d84f7005613e41e08f55026209347ca912d026a14ec27984ed031a0d6c034808106de0da417a85af0b9e495c27e8ec1062215b491f81a31fa606c400184a3113600d423e8b6516ea2d9c25d8b6a806b2b3c5618ac709762b02001c05700ce033c03182150286000c01a804f0a4208bc17e812300ca18d47d9920d1f55020627b84ed09e613e47aa8069049a44b409a90430b72153c146901f2052075414881ab035236d4290808080d3093437e85ad0b6644242a7828d0ada40a414881d4805701a42a180690036152411c84f90056022c920846907ca11d42dc80bd0b9e0db42f7813723520524251408b803600ac1878113003601a42a48239047613e40ae802b034e0de48d485b3126a128a015c01b00d2152411c8131047608d427c831f06160574040802b248211a423a83670b71020627984f7031a0d6c040808b06de0da42d78db50b9e24ec4a58941127a13f425d408b89f216e42518db503de07f4374408189f213b42d684a3010236d2015c21d09e613e427689350b5a16cc792854f005602061b5911d0b9d00ae49a85b30b5a0abc2d3835b1b6a0ddc827802b226600947408e3d1d0615bc14481a080eb07f47cc40698ab6134200dc01b229e0cfc03a81cd0616006c040808b00d2453c27a81d1075e08e40e481f105be16d42cb81eb02c507c600d808100ea07348a7806901160c2c27484ef09ea07441d7807b065208e411a807f08ce04dc07e81870c6e1d7476841d18f923f2c85c91cf05e211b422582a1156e08420e6c01b2342020603a80810a92022c26841c9a3a20f842da408b80ea006c045830b036f156c2a084c88117072404540db91fa0bdc54b408b8a92156a034c06901b606dc04581c9a342006a0dbc23500b5036e00d8069036e08d406d84f50f91002e86a918b001506de00d8311098e036a0a6d0e30c3e12c474e41478de6206a034c06900b6006c03a808b00d205341858147229e0eec27781af895207ac87d8949127212144a0414d803601d403d8773077e016a034c01b00ea022c0a38069029a013427784f50e020c520a6c01b00ea022c0a3807b0ee63fb416f814d005213bc1de84a8829b006c03a808b028e3fb416f83ab09de12a2034c08b003601d41d7807b023a0eec0a3914f09de12a40f5806921f5051e03d855f0a820ebc08e83108117022c2ae854700b6036e00d84f5003613bc25480da819302c402d408b80ea020618584c9003501d600d914f068201d2034c06912fa12044a84075861a006c0458081118a006c03a84ef09ea453c06481470fd6156c11a88a30bfe09f20a5d11f248215b20a3d14f09ea13bc06485971f25050611082c90add04ce17d835106e901d600d84ef00e904c689d828e80eb01d418640e3922a2eb459a8b4b176e2e8c38e89c881b71574058d0e31d3a0fc487d4075803601d4045c4c7061d01d604080b10036453c27a80750192156c2a084e90992044406d83e3065224d404540db8036453c2ad8541016213d403a84e90192214406d83e5224646a40a4816281b724d41c58425224646a40b140c98b6601fc15383788163006c03a855d01023fb47f9823509ea0ebc254814b05be13a4045d13b011502062a184d080eb0c3400d84ef0462006c8a7807505e2391c8d781c90916448c10585fd01d20a848e685b880eb08e400d855909a23fb418a805a80d311fc2438956805f051c19f401b80360cfc0a3801a803f43f47a68f09215e43ec83e9025036e115c03e82a900aa))) (q (q (ReplayFast.packedGroup 6 0x686259885c830f36b42bc8daa82930c840018609047645dc3898321000615547b584a10815038e4b3912f12b503865958243174d02062a3830f06420c44040833f029203842c180e282930c840638003047613ec0c381490b821bc4377869d0d5e195410a840d0ae609643ba869d034215aa12cc57d14c50686357869d102605c60b88db8830f061c2e086f10d3a135470385770b06396415c81031389061e2e086f10d5e0ecc2b9840d071210fc2238403238245dc0548187045a160c0c4c9bf1376440c4de408189e20204073412b87ba261a040c4f101022f1a093c2591b6102062a3830f064213c418882350ad2168c91d878d004a04d40c485c91d7a08741128559024e06840408259196a299c0d7816d02063c2a093c95911be24bc491897707322452040c1a104b2020459a8bc5169627245d18a830486049c0b68f68810302044d68a3f13ea29844f082d50602090c093825d02560c72040c0810206204c16a8eaf0d42023c31f8d992202304212ccb03186238146ec8a490486049c12c42a385462e1c2c08bca842b08544b18975125a20e446e42158ad608546d388131479085625c821509b605b44d589df104a297a2b5cdd71b5e1cfc52345698ade48ec91e91330156173c88583768ab315642b389130b0224122b3c5890b06255a2acc5c10de21a742ac85631dd6159c5ca8ba10e7e271a2b3c58116ee491c4db45659692160459c4563975616045bd45598b12160c5118d7f0e1235922a3c30f0642000c2a3855909ea1b9c42e455f996637c46228a650e3a38222a7cd831bb6383c6fa8c9b0a9e292a2acc54710e5154e0c389a5017602f41a985128a9f05b425c91048a8f0c44187832109ea13bc19f85470e9a1e322a3c30f0642465c00145398a5216245d08bab085e2ed2294cd891afe440c6b945218b061604538433f88ee48ea18ac597046a15bc19f8047062912ce25982fc8a030b7450c433f85fa0cfc45187eb2475125e24b846682ff0d5c0bf44e3987a26140938de68987242c49b42c98592326a258c6390af219ea24ec33323b602f40eb85128937110c2b6448f86021bfa243c5e30b7d11162228d0887c315fc1f0415d9c0237a40ae84ff1c2512065308def1c0a1f8c70c447f94b638046f487e31c2511f66e184758af2373222cca33079628fa1f0ce2d1be632d46e78e29188e116425a83e088b3299c65a8459188e4874705415d9a1211140ae423d847a2d820e4cca119fe0cec61b405f8392017a234cc4f193607844f6445f9bd20f2c6e14453995e29847028edd18811116655833b187d10966c98e271956296c61f8e01177e130c6f4441b9a12161466843f18afe299a1f6c5730ada168c91d43eb93a20cec4f243e5a3f208ba1eec923125e0c041ee43e18602199c2df43dd92b226344b7896507ab14bc25a853887a30cbc2e48574847b2cd411e8bb6856b18dc15a88a2878f2d845058bf119a233b462a8cf709863442171c2e31bd10f0e09a8db487070e0c84f43bf9c2638046f489870d5230fa0c1ccb51326344c6238df3030638720a1c45902850eee00b8371077615b42b783bd8586173a1ddc017002a168c2d0827d084215ca161d13305860d64013849a8733023c1cc42a38b12160c6cf41098212010c15143af815a058a1d5c1cd0ae615bc00b878a874f38442c28d8887372534382894e873305b4430413f9c7a3aec09f8eae87070ebc08e437f86e21e34899827d0b46173a1b8c5c71f0215b20c5c4211ede062a044c56f0112140401442fd8b2e0bf41b6c5b920c2228a1a5c3570c2d0cfe24e848f11460c5691d913301760c4e28c905e85fb119c81342f78796208a16bcf810842173c05e8358859f365c6f6918d1b8d0ac604c8583056106c60d8857f0b0e05b45d5428b8c060cec8b9835f05160ac689e8ba484a30b5c2bf85871691032617b85c10de21bec12a8661019219e4167825105610bde12a80c905ad0bd62e086f10df61984357867909d6095406482cf05ae0944176c9db05bf30ac16cc7e31845094619d82511c6e0d7c0f0828b13810b5e5a1858319510b3e7088583175d0b2619d8c32858b326c4f6908f189d0ad62cb88a90b6a4184013846685632cbc2c18c3c855f15fc5f78cf51a1a33ac14fc30109721c8a125c52f0495085663f821509810a4629791fc819315fc2c380c9169238dc59942899a0e1604664428392123964483428192da1d244b140c983620784064425584aa160c2c38d0684ab2d7c2bf8b58849712dc73f423d969624540c18ba2846339f4456422f9e06476c115c0bb04fe073a0f5cf4b03d5089e1d3811c842b27cc63f8103125906be0d7899281ab03545e5857f177d084692084690b6903262c3857f1769031e06380c9029106c62bf8587138d068e0d18332821706c408541319cc604c2100c56b050107e60eb914083a307442c2858716ed07d620f838a83e336ec6e784851acd07ae77d90d1219e435c74441d58afe16146cf41cda2320a7a0e4c1c9039a370a0e8cb8f0b12357a0e6c3970736364a0e4c3990736359a0dec20d201e3be47f0819110c506c62c0857f1b2506be62381271be506a64c8857b12b106865198c81172e359c6d882d7011e05b4758418b8b42173a023c5a1008d058e1f3840282bb0ac46e140c98b0615fc4868b43171e2e945d791611381) (ReplayFast.packedGroup 6 0xdfc29c85478c6e15242218ea886ff02442a485450aba0ecc0a082f904a200c20d8c011061613c40d8800323e613bc285837f0a532f1c30484a10aaa1d9a1bfd1f90a1613c4273837e836313c42738529036214e60008f268a530044278832102ae0c2c04880d589ce15242a2855d07520fec1b8852c8023004418740c981920352290c72718610c963bf85830b022c9c59c8fc5169d00d6576846115f100c62908a810b122b7a011cb1d0af22c52008c32500220c7c1338023006a0c9431b83110b2e00c400a84dd20be44cc2b745178442228a257c267095e139658a858515c112be25685c10df21bec35f8679095e12cc270caaf0b0a2ae2259d08f03c213f43bc8360895f269c2c38994895b2c142c28ad6864b008c27580110046139c01a832509d23c9c17ac5970ade15b405b841d05e912ae61c8e190d72328a248c00108f72c742be8a8288e32a0c2c48ae0864b0c7c00085970ade15b420e84e9016e0bd605587eb20ca155425540b7a47640e413e40358022008c273803501aa039c18f82f4806b004418f8091004613ac1518011004600d4274831f05f202dc238847b044a0c9423fca090b0626ca192c5c10dee18fc3788661064a082223dc54502820942238c9ab0b06265205bc0110046139c05b803484a315241fe828c816f02dc44f82510a8615141d483ed0652138407e81510459094612883fb0a920fb420e84e1095e03a41164251913e21ec2a483ed0712107c270832901fa054c2014035804615742a283ed09d21dda011c011063e00d40118251084b0eec15ec2bd04cd0c4e29783b0857b165c075855b093216e482b90590a32417c15e835881d7165c45485b520ae4164075923306250eee13382b18b2e228c2b682c320be11c47c08519004e02ec13e425180220c7c01a802304a2099e0008bc884a313c41dd88a3048e0c42011c03500220c7c12880230002099c27a922d04ab095467b8bf11a1e33b462a8d0119821244688425584aa0f1c16882b113ea27848a28a64856315f41588cb2878f2c0c5868afb09fe1092133c251002200d4011831f00020f1c12a909108f6099c512857b14c9099e000826688f731d42bd8cb284cf0b4415882670bca15ec60842b185623112011c31f0b2e0c542a285490ade15b488487eb0b72493c13e90592222008c09c815e84a313c41284429856232ca212cb0315de26b454b924b15590946008803504a20c7c0d88f26875f2ffc6088c31188a0ae61cb8792856338241078e2a851712842aa85bb1d963dac82c880084ab0f745414251863e000427881b18b2e15b42b782c320be3dbc2a4923b028714943f54035806a0354008831f006a050c12a85c10de21bec12886610cf20a2c2c381b122e62cca145c28b1879050e12a85c10de21984128857f0562160c8b98b2e806b004418f8311006a0ae427a8189075e382c0a18f411c390ebe1d784238b062d821d7c3af0b060f7659a8bc5169627241078bac8313089400083ed081a170437886af03122d542c18ceb19fe440c67a41898b821bec33c86f70c7e1bc4357818904120f7421181c903c2440c8ce8ba083932ed40e48f50884730bc5d58f531c050f7657c8b0122062c2a0c4c5c10de2198434e86af0b0606241ee8501233e07840708b8d165a2d044358e5887bb29e453b8a750fc629aa15cc2b905450ebe2c18a8287330b7485542b9863e00041f6840d05720d0e2e086f10cc21abc19285290b1214e45da8b5f03c2271a192c5830b022d3c5938b3916f22ddc4db886b0e910ae61f680d10a8642142c88e530f1903462a09076806b004418f8035012300046cd4035862213c4008831f07da13bc04880350a86034427882a284b336c460f8dc915de3204107c16d0d7100d61d480350f190346278854101a1062e04782431dc903461c480811d7a089418f85c10dee18fc2ef818b00c2445c29689a5041e14842c1858101a2098a0c5c38902be100c8ef91f508f6149401284110b9e16340c5820f845a2824104c9df14be271c7a989aa8317160c2c085ab01a303445a7408182b6083a01ac2c3031500461878081062200d4275801106420824043885c842b0dbc1b5848b0b7216f42e7420989ce228c0cad23b247a0d4405240878006182411a823b09d615548bb8f6b0de6102c0438423030e02ec28b85cf0e8e13920c3c6e9068616da043c5970ad100d60408321062213a4001835b010e004c3a68557026a3ec47b184eb01de3af43198f090f1e438c01b91c1204a04f40d98195006905260568040824f25642c08992810f00440408321010e12b2071d16d015e02b42368040815f16942e481dd014b122c1bb4087862208d42b485a30b9248ec2b9841f09c20ca407e81370152071c042c2fb06ed00460438011010a0294057925b0eae08248bb83210fa60c943874081861e0c44190821d0006151c04080e30292004c3a68135042a0cfc0d084991146096409382b9030e0e6215cc2b912c90e66094857906cf1a6c65586ad08fd0ae66dd8c81183e36a438e8a32824f049c4bb42599c36157c4c841a18e9a068210ac74d09e212cc2128579115a1092071c321000605243a68215067e068424c88a30b821bc434e80e3030f0e3404d842908a21b942ce847106cd026e8e58045075e026a071c0e302521f3a071c18701c644bc3b5421589e2)) (q (ReplayFast.packedGroup 6 0x1bec33c86f90d7e0724030858509ea312a030c5c10df619e437c86bf0dde1a9c37b86c90c7e1bc40e887450e82279c4f784b909fe10bc40783911efe14bc12186e3099e07640f281db01e605bc1ed83d9119e3ae418181210c46189408b815f0baa028c0308229055a096a0e8c1e1096615fc2178c8c839331344f481e10966140464b41bd8b821bc437786610caa06f40e481d119f6338c0fdc52f108907468b98ed302da29320e4ccef1da637da0dec58509ea31aa0d8c1b1037a2a8c54c8aa108aa26620dec1bd0b821bbc37d86550cf2072419d86031c6e214c1af857f0432079488a41c98f0a203c55941bd956a1c7c4d141b195fa2a94579829f160d0656008801b09de02340018757229e13d40d081430b821bc4357819505da2f620d0c1fb0b2e066e1a883530e6a3e4a0cac5c50de21bbc35786a7028605940c481951f7e379a0cacf7f0fc6235a0c4cd790b0237fa0b2cc93190e3dfc49441439b061604708413395fe269c5538af515262c1438e88f4811b031c046813302860c046278469243504ce5f581331865050e09885c10dde195418c82431a061a1452a413199f238347e28c9a811b04c40468beb0267276c6158455184502362e086ef0caa04cc0468ce50676321a046c6f90d7e1bc435784ff234a0b1419d808c826737ec6498ed319e104c61648cf881930c8486040c795fe269c5538af50e562c1200dc19b02ca08e400d88b2803b007447a407b85ee01ec25b85d9010e204c4c185331301021e4058a5680f725c40818a40803b2ba457f8813134d004600880ff003a01ec0638003061a032404384f509d60cfc91688a3058d04461b3845e81af2c3458c8a97155a2bec57789ad163a2c0c29984b50761021e06480c7003a00441868049051e01ec06b8087048e06c2043c003037213ec086808681af0074063830d00060a3c00880c9022206e427481a0819304c406b8011003a031c186807b01fe13ac19f80c91b36381c8ca84d48263035c00e80c7061a000c00881310fb21d342ab83c90f1e0554037813306f104c600e80c702622f1c186823507da032426e82012266173a098c0d700f613ea06bc0c700f600748a7830d032a21cc064c56f0b920dcc06b8374818f031c09880c902860c9c1334143828604c400880ff018e03247e18001064e07442e086f10d3a0f2c0c48b9b0b0a2de20c4c5870b1235b2064c13100f60322098c143018e01ec098818909d614e20dac00117e2343c6768c5519be06d468841b9846a1ee20c4c32705e904c627582a309d600c419281310ef505862c48cce82630c942e086ef0df6195433c8215233a3d440e485890261036e10688c901b63dca0a1c4e9018d04c60f083ea818f01ec06384250262031c03d801d0022050c0b080010922060c2be81b8830700046228d11085229920b0c5970c6e0c542a480eb114610f43f585b904fa416489f91110bde47e20a1c07b09f604c6063807b09ea0ac429c40c780f6032400e801102860434063813100020582098c89f02620ca418640c78546031c03d801d00020c341f6840d0685050e03d8143047a160c0c14143803a031c03d81890619031e27a8011003a01ec08b87310f7e0a8c43b82770ace0c940de40b38b9614b203dc07b002202cc08a80c7048e050c27881b1914621720a1c07b036102ce03d801d0165031e00e830c80f70074008807b051e0c3411a814309ce031a0a1c003021a0814004872d0f720fd41a883531e7a455a063c01100f6000c00e830d046a13bc278850b0a5215a43c583ec80f713c403d8538816f0964519407b89ce004403d8117003a0c341f680c711460b0c05b814320bd031e06382a283730f745b040c780f6004400e830d07da045c39887bf01fe031c0dc82778b821bbc32a8325042b2d7c5a48bc31da62cca0dcc40d0b821bc435783250b1235fc6b28a23107231ca063c0c714e6465453b40c785f23bbc17c88170586173c2938fe120121e1203dc4f10a72139c00e8011061a0fb4277850b0f1a0dc440b83bc803b0044185801d037209dc03d800323e6031c14084eb10ba165c27482150a1647e41e482bd092612941f386f323660ddc2d98406850309dc00180ff050213d424c91f9057a0b1e1638bc886b30efc7008cab02da296a163c5c10de21a7416385870af22162163c2f70f9d0af62cb836c850313ec13b800310ba165c2b6856f098e11dc13e80270842477c8f286e084a30dac891911b0b9d031e00881b9003a09dc18591f304a213ac27a80c683bb3cf41b481dd0eda3e6a127c007049e0b1c052427786160c840ac8115021a09dc06484eb057909de14080e7095e09dc7e142fd9c26296c0f08d0884ef00042cb86370a2e15bc04484dd04ee417c1ac905905190a061dd80e683730074008830b037247cc14084f109ce13bc28591f905fa2172140c4f104a3007407341b98642056427381b109e2099c2cb8637056a15bc1c482c30ab6417c2508f6f080506c627880e6803b004418581b1000647cc0dc91ed23f20934001830b219a03fc2a4804b07661c843df82a30a8a15241fd83b307fa0e342e286f10d3a131412a825106de0da4830801d00ea0a042c0894c84ab2b442c08aec8373004418581b100060edc2a441b1836200441858321022e0dfc2a380010ab213ac0dc82548ab300441858321022e) (ReplayFast.packedGroup 6 0x1cc273808d09d63dda06ac9290b0a2492046d2710472050406a85490a8a0e342ae83b90da20fec1fe81cd062209bc13980ff219a19d4086808d02ba0744262869b0d4a195430e8145135a294c53089e114ce454c5124145828a311c2c08c10828b0c040f881fb0b02264c0d781df028907ee5708d9912b2090c3108f8683e32c3470c8de1057e1ed20e8cdc9183e07c48a88aee82bb32bc5568bdf194632d48a98c74811b1b442e086f10d3a131437b863f04720954146910f011a30042c08c1c811b08e414682cd011a16046e3896300ea0982046c39b1ab60d147dd407380c2004403981d1040a023404cc1110132057477083f103f6195c36582130afe311a109c21304b209a42bf8df284d3084c0b684ff0f2a14f434f425986022c3470c8de1048614bc2a8831d09961e52109c57f1c1507ee35784810a5e47f46148c310fc630e20aecee11b9236ec5198c1f1b520c4c6d84111822205741ac80ff23cd0266655857f19690236008806100e607441028099011a084c1ad81718b821bc40b881fb043614bc12c91fd13b2275c13b89d484b312dc25a8a348437293451c8277148507ee2e086f10d5e1a742bf8fe5097e14f48fe8c37185e1f8c613417182e228a44e98a2703f628b20b8c6af0afe05c2109c4fb0856000c1f4835b0ac20a14063c5c1018e1bc4377869d0d5e19540b782f7042629045258277146d084e34e8e55097e00e4357810104260b7c61942138602084c80e83010d3a198425f91fd07020e84341864904b205b4195821b04d509666fd88950a6905be6d98dab14561f8c6d1408d811a170437886f90df61afc33c86af0d3a09642bf8fe5055e12fc29e91fd186e30bc0b789de84b315fc0b88a30840b035427d41d180e60184008859709f6143c0e8855b093216e4451856d052a0e24221830d0622479420141d1847215b42218548813301cc0308011013203540e8818f84b20d6c2e086f10d3a081413484c1050215fc64b8ca1191a063c217428193d227ac4f3827789fe12ea134c4b72009096663c8c9b1926321c4f684b5101a1cdc8b3818f831e203a0e8c01101320354039808d0b821be437d86bf0cf215fc64b8ca113e6074462942058afe31fa06ac23924b2152204cc06109f601ce00884f100e6026406a81d580061d5c0d0810a8243370c58a8a5b1c4637a461f898704860c0439f82e30d36195418e40d5813201cc03080d503aa0f840ca40b7816e337a06ac09900e613c4904409980e6004427880610132000c3ab81a10242035412c82008013000c1028009063e1cb41a8835305d20b04288852c84b30c042e086f10d3a09642bf82cf1fca3e8a12dc4b71f4509662bf81898d3a0b3c6d781fb1b4d03563ab8003034213c406a8757024213c400181a10311076e589858115b106260c485c10de21bbc34e865503b62b6450e8d5f1b1a204c170860d12a5076e2e086ef0caa1bc434e830103b60bdc07f830f063e007411e88130b02261211eca55146e489c46b41db8b023702090c7570006068427881db0eae000c0d084f10241026603984f103aa0264114c0d5040316142bf8c0e81ab30f42c08c088133075406a807309e20184100809883ab01cc00884f100c2075210cc5850afe03cc6678fc51b2d080618085c1055e1bc4377857f06761a7432a82cf229603ca04cc0d500e600442788061013207562cb81d500b6156c1e08637115216d428682f31e46119a04cc5c10de21bec33086790512062419d917306be02640b682dd134d079609081db98da160465440d580e60044278806101aa04840ea805b0ab60f0442490e283ab165c27884a10b720bac451856d052a0e2416b8311061a0e1c2858159080507262c28c6881ab31e46498c4f190e31b44f684b724221d242c0846108661ac465484d7241e165c27e818f1fba173a039c01109e208e42a48545075609cc06a80030da20ea41fd83710a5a0dbc03940d5847215242789223061a012c190810d02ae0354351863683632a5c0f28b02832b380458a8a5b1c4630fc1078d08814706c4651406189d2004400d84ef00c2028c0ca80030eae068427a81d4832b06540e4858509ea30420e4c1b1060207240f281db141628fc53084b9090e3b4a0edc1b1039205b41008d0f03b633b2100c1e10cbd079658c8afb135a076e297826883930c047028a4919ee2c0c121833b037b07848aa41b19a0237e45868a5302da12aa0cac58509ea31d2051ce01162a32ac52d8e23187e0d640b6914f0d723422030c011003613bc0ca806100061d5c8a781a109ea028c0d881db03ca07240de88a48393277c4ea81c913a1079661785811809076e5ea8bdd17a62f3c0e4c4850f3106c62bf8c36814713d427780a30b821bc437786a7024206c40de81c91efe28f42c08a1a839323742c088d2837b1abc2bf87e30b0a35ca0d8c57f236104862bf887081e7161487c40a38afe0e9a030c4ef050a018405185c10de21be437d86af0d7e19e4079857f036204845f287e3179904860b78120836313d4318416f8fc612cc613412183a2272a079cbe713ae12cc2bf8c2e8147161427a8c0680c315840d881bd0b821bc435780610602028c079812113fa281425c8fa282431f8c2c284f5198903ce71b8fc503c2161427a8a1e8147028c2c284f5198d028e71b8fc503c2290a030c1bd0b82)))) (q (q (q (ReplayFast.packedGroup 6 0x14cc587401d8bb21a6c2bc801c816f05145884099805e021c1b1857917b1021e2e086f70d9222242bc80d3194900be55385851539002600d8009005e037408584eb013100be004800d09e2422a004c00d00120374433801b005e003400480dd0022001c05b81110c82155c1ad83010202170427586f10dde05c42a98e550d3a01ec8fe831f0a66021c7f1816d1bf50446006800901ba219c006801b005e002406e8011000e02dc088800307d20d6c1428101085613ac0b880c6822336fc2bf8dca81bb00bc003801b001a004411c86d1063e093c17f86db23960a341778a150a9102de05b80dd022213ac0c74111822243a206ec0b7194e15fc65840b78b821bc437b869d0d9202dc06e864d06f9040e299819705c1002600684f10b2a0044006801b000e00bc3ab8009020613c411c84e702d609240c185c10de21a7432681c11841060e11c85c10de21bdc34e86c90c9a07046e9858f1bad05ae11c83630b820c0437886ef0d3a195409b81c10c9a375209bc16b10820c72081c4f102061652088c5c10dee1b240888ca50b0a31ba088c58f2491040e11c84e70b821bc437b869d0d9202dc06e864d0382320a06ecc7f17a2163c63d40b798fa1934645402f801a001c0018011016e42c4017875a816f392c05b40cf896e2bc205bcadd0b022c6a003c01b001a00440008137032a06c40038c1f18522f7c61c89e117e202dc2758520816f000406e81bc800f0044006801b026e06540d88001020613ac0c180070af20442003c011001a006c09b8195000206c408184eb016e08e4463922d24461b4407f81590f4e06d47fc869b0d4a3fb4224844f232219e48038e6d08a6001c6318243019d040e00080dd038e040c19d84450af234420e3ccb30af232aa06ec2392072390c12683d3051a1cbc06e41b180022c7455e83c709d63a420cac00109e2139c77081b10306071c2bc8194838f000477080b70362060c11c88c72072109c35b824d038e2f7c1d789e0838f071c0e881df14c2381415c8d5283bf0c0429991fd0d9a195c3588ed319ee1c5450541d1995e323c64c8c630486103c1cb83d720d23fb483741c798ea28946cc8cd1041e36020d8c001163a2c6454b8aad135a2af45818533060205b40ff4137801a000400884b10002231c84580a3a4e2488c0868ff924aa078a030c0012115006e00680110036018427a84ef09d2028c8a7823106b1028e00884e909de13d4030800d0036028c09b8e7d030506560ca8caa826f2ab40d88b14826738a42c08d928233087418640618022006c00680010eae453c27a84ef049e018427482f1202e04dc0c9858d023204cc0e381d103be15e4039c91f185a27740398c2483bf3a1461a41d18b821bdc36492450ea1071e0e380951875071e18085c10de21bdc37786af0d9219542a7823d038e15ec3c88eb91b19071e6f287e31bf904ce0998579028b161456e4119811a051408c8bd717a6272c48b807317a9046608c85c30dde15e43538c9519163dfc495419380063e4c0cd84a50326486208ccc91193e249c64e8c85023231aa09bd0c9026e071c90c4145954a2a844cc88e500e62a8a046cc9b190e27b44948c9300e7077c21740618022003400d8820801b0044030807309ce02347558597064e05140e88339033600349048103037b30fc2c28c1082070c040818301020a16146c58a251b32334412181bc820b2c6457d8aef07aa2b82081cb151c460bf410b8d08801b00440468eab0b2e01cc0e88061064e051427385170ac2040c0068105042608120cdc19b0005084e19c85c10b0a1bc46038c0313a21a7436b805b03361a145f042058b0a30020fdc585151104166048c3313b6308c60c85c10de21be434e86bf225e3dc421b805b0a46066c0f08bea801b0ce4180800d020a07c42c285c10de21bbc32a82e11ade12d4231846083e316142e08ad315b61bc425a8fa2820b04140aec5c10dde195417085851ac104162c28ad0801b05740d785c306021bc4377869d0caa0c64170831b203a08fc1968a551b1a378c3a180f5096a118408286e3072600320d7c9a70b821bc437c86610d3a1afc0d741d18b2e42b482f41af95b22bd4582873f225e0f2c47a843710d6148c55c81d9113105761808ae91b7a170c7e282430dde335c32a831d02ba1b62081c01100c20234039832709ce040c0d7858513ca040c0a290e90a2e17042c286f10df21bec6358a9d18ce31bc34e86bf0cf2090c39f80d502ba12cc62541af8022018403984e7011a0c9c081858518c9040e0a290e90a2e31e464d8aa7190e32944f685c304861d2437c86fb02061afc33c80d502ba12cc627415d863e418a0a2c597047215b47549222811b0514008807309ce018404684eb02150516008806100e6139c046814509d608a20a2c1450022018403984e7011a057427581018b821bc408081d1035e29620e8c5851436074450f41af8b022872080c5c10de21a7408081af0b0a0b3c6b981d18a5e094a0d7c5c10df21afc37786550de21a740a181db1b22379c71084610e7e3b4c17084cd086e341c19c8523063e484a080c3010b821bbc32a901d0de215fc0ed85811f7e363442b84b508c21d2476991fd020a0404664853507d2000a0aec4eb02ba37042c28d6482bb15fc2c08d5e828b0184008807309ce02340a28ca909d621c20a2c01100c2) (ReplayFast.packedGroup 6 0x46c2065c143019602c427187b4819716047df8d7904ee357a05cc1651935024e00b80b8811b00ac2e086ef0d4e12b4031808d03e220ea046caff1efe2bd2043c4f7000d01ce6e08189183900e65c78b8b17223bac14840178012000c003875709ee005c01c919b244608cc07f8ff9071a1704378869d098a092201cc017000e00243ab8bc70037000c30485551ed615147c581870372027c0f7810f02e9005e078800700121d5c27b800307d2050400e8017003601cc03d8087001a00e45e185891b2d00e6180807b0486170437886f70dde1be434e86af0c7e195435f831d203a00e42c48bab176a12dc72c84bf038210cc21b822509b618ac29140398d3a35fc43280f5096e396409491fd007214d2043c5830efe160459387ad0f5e2dec18082430b8612dc37886ef22ce1a748fe8655097e0c7401c80f50a6901ee03d8d650b122e5203dc5830b022dda039c003002e15942c4858318e50076001919b0472152411186748037000c01880178aaa0ad2004c00709f2007400480cb0191002600384f709e6007427c800908363b842729209002e16146cc8c110a5e123c76940179c2638046c98dc301e637a432d84ff0d7e450c28f4009800e005c27c801d09ee13cc09d800909c201cc31485c10de21bbc32a801b0b0a01ea00dc6af0d3a0c046648d0319e220a467c8cd7048612dc26084bf063a47f401c80ef072610cc29b91030bad002600b813b000e044c00484f9003a13cc27b8597062208942b08087011a0634049801b020230046058c050fae1f6c2e0852f096e1bc4363869d0dc614fc72c830706120e541cf8f6c82030cec7e285c102ba35ec22e86f08127005c09d80070226002427c801d09e613dc2cb8311044a1584043808d0b0a04040498c331856170425b92110de21ac434e84bf0866440c61140938b0a3f140988dfb1ec212dc2e0921108661bc435884d722061a740498e58820330647e28dbc811b43a42e086f70c7e1bc434e808d18de31b4632880518d2201c2978243220239647b084b703d21b8c12f82db00720e541828e48811b170437c86bf0dee18fc37886af0d3a16146528c9b192631e41218f61096e396412f8397086610dc291860709b5021e017808715122b6c56c8ad1011a2b52043c585160a2a4c57f8ae91ec210cc21b86031e6a0994869401d800e005c0899223000e002427984f90562032c7934009800e13e4004810b0012001c00b811324460a8a004c00709f20022008ccdd19fe33ac7cf84ba8013002400e801080f72f846658cc71986312c180825a802302e40088086803b02e4008807a8013001c00b81132446002401883250ef5002600380170226488c0188325001a002419d8c730b122d2200bc017000e032c27c801d019103ce61f8ed31c45032673e88ae803b001c190801d09f2005c06585f50d2a009c79392230472225a00ec00709f2001c00b80cb2115004600e8010817303cc0ed40178642001c27b801709f23aac2cb84f30a2e0ac405c8025061e3e9409a856f034e08e41328295115216e42ad83ff235240c409588e511c6180c4734017800e005c27c8100802f032400380f10642046444f86d10d2a0be40138025002e011c8188135239601dc8bb90c1075202ac05480e507f209f428c843a82030404064c5570191040619086d1006103c6279800681af000423a40d380de100a063c3c90c660c42058cd970b0a3882051c0010961026668885791a11025605188c6811b17042978506810f2fbc62982191a0d01ee03d85c124c6492476982191c4101ee1008c3c80e7312c2c28c4e803b16042bf8f77003736347e28c08802316042bf8cc8801b2ccc2c48c0e8013170437786fb0caa19e410a8f5102c1001e008800d0036001c3ab800905e203c406e858d0b3a05ac00e807b010e071c09080730af23112039c3010af237346f88e2b096a01ca043cb1501ae2a5c55684eb0602041203dc01d001a006c0088007001203c43ab82f101ba16740b584f1038e08c40904073848614bc362401d800e1d5c008800905e203742ce816b0b1a03c400183e906b6006c0068099003a021c2e086f10d5e0234275807b00e615e46158c3305b2276a039c073186901ee046842b0b821bbc32a86f70d921bc4357869d050a0c0404a857900f605ba04ac301026e031c922821b1bd61cfc4c4408d811a0254169408d8602170437886f70dde1a743648655011a15e411e8ef301a6260439f8de2811b170437786550dee1b24378869d109604dc0888de50e7e260a043c75705e203742ce816b0b1a03c400180b1010e13ac2bc808c810f021c87440dd8336064c18f91ae8163329c6568bdb0b0a170463886f709321b247c9858d2489007604c800d0022001c00480f105e21d5c001801b020203746218103028a13ac24c80cf1f2616740b5801d060202c20b5c31f059505160a281fb060207c20a2c1af1525040e2bc8ae882032bac5888aa9162e2bdc54a852f039503c61788003047218242aa9007142a152a04cc00d0022002400382f10eae000c00d84f109ce47748c081930aaa163407880990202051404a83010b821bc437781030d3a15e403d41038dee1bbc36485790caa040c6de414586c60c042e086f10dee1bbc34e86c90caa04dc03d8111a48a16146ca4101816e3bcc06780dd003a0c0404a40dd8a62)) (q (ReplayFast.packedGroup 6 0x8ac38b400f806e00e41888ebd001a0054793800700ea415c188821d2276165c2b787b123d6129c10185b500aa0adc1978073051615b488f804f142e27840078a60809f013c3fc8bff0486354a03ac04500ea0cc40e783550d120b9a03ac311225644ec10f912904fe08ac38b80ab0b3e0a2c30085b90a56015200dc037000e006c82c807900ea0cda007c243001d01e600684ef00360c4410f8f3901d60adc264401b800e00dc00d8337039e01d60c280250f1a3c9a02ccf5106c227240f08bb68037001c00684ef0622087c00d912b04fe08ac38b80ab017e167c8cb90508037001c89d84ef0622165c02e88a904f216e41ab801a806f00e400383111d7a0874112830f001a005489d80010b2e15bc13c803709f6011416690570f6247ac92784a700aa16d419c832f056e019c03980590b8101ce3a681630ab50166378869d0516052c02c806993ee27ec4fe8f7113f1019e2ee85c0806f001c000800d0b2e15bc13c80390622005489d84ef00ba03ac1ab832f006e019c2dc82b720ed019e0008ebd043a089488b91750e6a1d7c2ad85410b821be435f805913ee28044ff89fd13f213fc7804059809e1fe4718825700d100de0068001000e13bc02e83390b2e170437d8679006e457c2dc403781d6165c2b7805d06ae09e401b403988e2001c00680150002165c01c84fb008a15bc02c8aaf0b1229b202cc2cd061e0c4413c91eb249e170437d86792176015619987ed02bd01162cb85b903761254292856f0696417a01cc59709de03ac02e835706aa00dc2dc90570ada16442644037862244ec00dc735036d0036003801500360a8c19e82210f7e0454086811701fe0be489d800104f600a41bd803100720c2c12390c10a76089417c813b0aba15041f4800d005e1dea006c5c10de21bdc34e863f008a01ec00683cb006e2e82022c2dd212a3bc413180c50b0219fa01cc30d02b20a1c2ab855d0752152200fca75079629ca00dc0e700362f1a00ec337039e1c5a00dc01b003a13ea00dc01d0036150c1c68015076e42140a5837106223af410e8225061e0a8c17c8031007212a409d801f20fa42bc0ad82571d3900e62e086f70d1e18fc25482f9006a003401b8bb5170a2e845e183f316e500de2c48f531b2d00d616e919f0b060e64852826307de01fa00ec007061e13bc00d8543071a0c4411a8015006a007415140358a8617242e5856f0ada0cbc385910901fa0544296401d86223af411283230666059c3f6801d005e333c5048b5f011e3c2200ec03505f2007403d84611ae616245d0401d8b821bdc31f86f10d5e0b748cf801d0b063e447a38ef7213a098c07080831dd603bc1598317018a142426c40358b8200d4378869d0b0629d48978a72805f160c2c08b4e8037155c188801501a2006c27d401da33e160c0708eeb09b5006e003830f0622155c00a85410aba44ec5e3801b003a057c9158337066609e41ab85cb058214b200ec06f07fe07e429680090a2215bc13c80c0803707cc10180810cd20aea00ac00706420c3c19e8015003609d4000830d04720c3c19e82750191006e0038321061a0c3c19e821f009208bc2cb856d00363ef488485b48037001c190830d061e0cf410f822f0092091c2cb856d0cd2432c2aa85410682006c10691a9020e128a00dc4ef0a160dc421084670c9500560038321061e0cf41868015047209d42ca4015800e0c84186830f067a0124123821f045e005489d801b1f7a1c3411383a901f20ccc2e4856d09f6125c33481490b21006e00d84fb0036001c190830f067a0c3402482470a82087c117801507d214ec0508119227612f408e837b008e083417c88772062403c85a90631df2426403c8071006e0e8c02a807d055242f428c867d0dea42fa00dc00706420c3c19e830d0092091c10f822f002a09e489d84ef0a161c841b8833306ae1724160856d0c96108200bc017019e459a00bc9a111da471c5584015843e012489d855d07063ef2004c5a30b420302003c00709da001c0048f95000e13e40038009002e005400d80c9000608e491186d10a8a109c04b90cd0356069c8d98ff9200e451c1fd81a92122019c03a8e971d2a393c21886208037001c00480150036005c0ea401ba4e2050400e4015802e3c9c003800901e20a3c27b8003005e006c2cb856d0ade11dc13e8015004e031c210873d23bd00be1518017800e13e400b402b808a0a6a00bc0070012005c0398f950056021c07880030eae170437886af06b60634017803900b2161c0818b29182a300460981a109fe1ffc16940599846306413b8c2a80730404619402f9f2a000c3ab85c10df21afc37786a70caa1bc41ad818d005e016404683010b0e03d401c81a10af204da046c1c901aa16147bf8c6680b31a7405c8301011a0bdc72a80cb23fa25a46f1853304860b846f2831d067204f402c408d92be36ac7bf8da2805f00bc220830101e500be05c8301016100ae00b80f1010e00ac0178301011901ce00480071f2a024c00b808701e20024003818d06b601cc0f241038b0a300c13b8c048203161460340738b821bc4377865500e503d6180858501ea35bc1258d6881eb12d425d91fd09fe14bc6bd40f381e616146c2824b1aed03ce4ae8da115ce4892065c4bb09fe37ec91389708163376c706922712f101ce1148301019615fc05880730496) (ReplayFast.packedGroup 6 0x174075856d0ade0ce41aa832f0aaa1504334801701fe044c8eb830b034e0d048d48019020e252a00cc5c10de21bec34e8679050600647a88107126100664768e5911e1005e7e98fa522760c3c1908017005644fc0d640178dc216e40f68f250359004600684f9000e44ec0068f8b0022232c00c8fa50616046c0898239105605dc00a8021008e14648eb82a301fe0be400f90312182472c0aa807707fe0ff41fc90b5201e3e5c77c90bf217a42dc26584390a3a35aa008c007001a3e9411c80150042006c0068fa504720a8c0068fa504720c3c19088cb002a00c417c8017000e0c3c00a85c10de21a74006818d1f4a08e419088cb09ee00c430d8011003a008c2a1838d0b0205a200ec2f90aba150c857838d05aa12fc5a84017800e170437d86790dee18fc37886af047200847c582252276005c011854307521aec19c801c8047116c11c8021061e3e2c0bb913b0a82008c19780350076056c0d64035806a057c0d68411013e172401280ad235500d60fb81ed0012011c8ef856c804705dc89d83330d7648ac02381ed0f02030200ecf510ac60d7c16e8ba1176a029c5c240178952052c2ae8035215e43c487d829d05a23ca45c2401589e6003600a8007001a005c00e833d009a0004011804f06ca0154185829509e213d402c84990b72172402d809880b3156c8604055844244ec186832102b2043408a8029051a0a5c02a8499074a0d1c20140558ab641fa027c00d000e005c00a833d003a099c026c0072276165c13d910d048a0c840868115005100760068007003a140c463401d800e003427a84f1002a0cf411080ff003a000411783e5043e1524186844f02ae056423d828d20b2415c8ed851906660ce40268a0b19da33dc68084ff0ed1013602c86730cee1a7435f865108b236c46d484191b750076003913b002e00342788015067a165c02e80eb04f215b4122833906ae155421f84430712475c2dc8549059a44fc889830b065246a407b89351262019c4a54017802e001c00a801d067a09d4051401d802e001c00a833d001a389417c85570442001c89d827b221a0c84185814f02ae056409d810d022a1c0c0148245082e412481290af1d3a002c83e90f7019a43842e682a90bce1a2c87e4017801a025400b801d0846344a00ec00d012a005c0038015067a007410f822f06160124278913b009a0be486580db1f3a426200bc00d012a005427a80ff002e186c2e086f10d3a13045a8858319b9005e0038015001a025419e801d043e08bc27884f50616012407f913b002e013608686eb03c60eb412284170aba172419991db22d211441fb838a803f1704378869d003e160c5768e591601005e17c820d06ba4264807801705ba130a00ed13b061a0c8408681e30d56157200ac007001a005427884f5009e00741ce800100be0cdc0b380990002015406b8579009901567098a5b1bd201546e1405f800e0c4400e829504da003400a839d0002013c04c84f509e244ec02d8357093e0b9a02dc39d0666059c23e804d0af2384c52d8de900ab1014700404d94ca38246f884051c3500760068007002a013c27883112276007410f8f17048e003c026803f00ba03ac13c83570ab6127c39d8450809f001c006801509e20c3c19083112276140c11a804f1e0608ac91687ed00aa0cc41aa849f05ce44fc889815e80ab44a441680bf0b3e3e6a027c59700ba03ac2b7856d06720d5419785550a8210fc1c484470b720b348f5913f126a08b44fb8067142d00560068015012a028c003801504ea006a01bc05b07c613447d480e50c0100560038311002a00742ab874d048e013401f878f09a10056048800d002a150c2ae8007061e0c84188913b003609e401b804f004a04bc24680550ada10541c480d3018101568b680d30011013e3f685430652061420b81c507160fe40af4037803609e4187913b066600dc1ab85c902a6123439d856c806f0c4489d833301fa1724122832880370cc42e4856e802b003400382f9061e0c84188913b075a0ca40768541046a3e0c09d882b20fa42bc1548015064603ec86a8fb1062e06fc1a491f0802b172424d400f806e3c0a006c0072276005400687fd001e0cf408b810d06ca09d40148001009e13ec02a806100e6156c02d821100be436400d90db1db21e0c9034073867a09b425081f923b60ccc2e58ff50a5a03040aa83df0805018678a83c1070a12840fc91db066617242e585b90a5a11e430a4055822e13ec3fe913b04723fe42a2830d02ae01542d981f90a5a14443084055a00e027422581bb0b8e14b2027c015001e0034003833d04ea00041b287fd227604340148045046204ca022c2391ff20ea405a400f801a003c9118007073a00e600080c880373f9c1eb8e051e3a38aa007c00f09f6003c003800d2446155c00a806124460c443fe913b04ea487c2e881cf030a0d5401287650036016c1f180391f12120c3de838e80730f4c06f838e80370b04200812322da15c2007c007001a005403083110ffa13bc9118275243e17443f68355001e1b7c241815e801f0a841e9819f02bd003600a800f022e13ec00a800f022e001c19e800d003608bc013821f061a40e40ab8159079200e42ad814d00b500e62508f750a59006e003800f067a003413c804520b2415c331913f23b6129c0598332801f003c00d84fa806f))) (q (q (ReplayFast.packedGroup 6 0x1234012809b08a1003e1e285ea8017001c000912724563b44110800307d2074c1a7835b22760c8c005828504ea003c11c8299052a39341bb830b1d9a470415380110b4e03742ce84730dd21e1c061801709f6137c0f5801f00a200b400d806b00c643742f3904d0386493417282b320b5006e0f3801a803f3a0c72781bf05c9006e05b801b0af22b6200bc00722760004005800f04723b4414a8e4d069e0ddc8e080111d9a037437480c30b3a1e1c0e982a7224e000c23985a706160a64142922b02ce08841f4835b064612f42748185223600948b6801703d643740e182e51d063e3c7a290a3005a132c02b401783d6007400d801715c1007682681e71c8a3a3c7418e4f1d3604b409282e4802f005c00dc13f00363a5c2188e94803700b47ad844d08622054854401795aa2b5c4078ad28023074c76682a71da209b413a834f224e004400b84fb2246137c28940179d9a0d3c89380030c7a149c01287650b9e45b4201401189de13a489185a504a1003e005800700020d3c188800f2432069480c400f800e0c440008ed1001609d489381d3000644ec00684e702fe13a4390850b0086012c2a4800f0a2a0ba4152400f869e173c2ab80e2801b3b441368275069e1272005c0070002074c893800b001a0124185872100223cea006c00b1d7a08940008007069e449c9158ed10442074c001830f001a0b341b791251ece003c02e8f3d24a6102c2ab854108060e241f3856d004a171c1e18019069a005c4ac8923131a062c46f40198b8a1bdc31f80310032097479f808b085a160418b8920802b264c4bb896f12fe41747a1400f800e0004768800b001a3d9c1a7913b001e417c0eb851a801f139c7688f67224e45bc0548489030a00941b8400d800e0c3c0058ebd00023b4410f834f224e48ac110800307d2074c1bb81d91d9a470400691230916082c13f80e90ac2017420585570a8214ec20183cd071215b42c685c7001e0d3400a81e7024d00567458e4f086a2362007c5c50dee1be436486bf001e005400c85230036262c45089208037160c24289048033193c4be401591f623ac43488f2801f04fc018904d03ce39147458e971d3610d4019845701b1003676681d3040e442c1a7913b104e00242e7400b800e00040e9834f1da20c34188800b001a0174007871b079e029413f400f800e00040068015062213a40074017966a2e8c5c382411229003e1a7800303a6002c02e91272276476c0ce800f015202f40eb807106ee009c1f385cf028e16bc2044015a3da000a006c0070002000c0e98311224e0034390850b007a012c009c78f0a92155a006c00d000e0c4400081d300160c3400984e903b9004e0038001224e0c441a78377002313a40ce400d800e0c440009127069e3b4413c84e923b60674054808480170d3c89384e723b6067405d80a903ae0ddc2e782fb0b2e13bc1f24001801a13b400684eb0016000401c400b80020034003800b09d6004c11b801080270424188400b801a13ac003800d02fe00040058013027244ec2738011009200fc1878321002a01741aa8017227e057a00bc597115216e439a855a802b00040734011800e3dec00d400b8002001c188830d06420454086800d003609ec00882f9000e0c441868157022a04340ac814f044209ec04485570b92002a000c00d09d6000411c8539001a13ac003800d0002006c13c823b046a13a42738239105605fc05080150b2e0174008856d06720cbc1c4841d002e0c2c086820d20c6403c77c90c3216e3f840c8854d08dd005e89d830f01fa0c843598153003a08b400b8a250b12272200bc0170b821bc437d869d0cf2006200ec5550e6a102a00cc0191ea201a200cc9b9136e26ec7b889b4802f267c2c48994802b000400a823905450056000823905f2001c11d8235001a44ec27384e90142006c13c8561105605fc26980170616005400c810d0112002403782f9206200c200cd1d709d2139c2698323023e142c390820d01da0cd42e485cb0ada107406080c31df23e5c83190991fc2403c86190bf00fa014c0d982a908ca05ca00bc007000208ec00684e70472028400d84e90ac2134c1878321002a0c3c11c823b014208d42738225002e00940c080fd066a1acc19c85c1045a1bdc23f863f00ce3adc1044017a2760fa409d82390476028411a84e909ce20ac112817f065204e4044870d0cea107c00485c90b8e07d4037833307ee057c0b381d900620be482685c10de2189c03d801708fe00bc0cc876f16bd005e2e086fb0cf21bdc31f86f10d3a189c8ce921b0a02286410490dd05562ed43e58ba10332070c2829203225d005617c853b095215743bb90fb215e3c2487b843108261a5c2d482930b150006003800d02fe44ec1868311064205640868115002a140c0848ff90a8a0734000822104e200a435186751fda0114848828d0c2216bc2d9851508f10056188830d06420454086800d02fa0dfc27590390a7200462cb8088801b003400a84f91f4a004401c8007236e485c2e485d0802b00540088007001a3e943a68017004205dc89d84f90b2e017407583550ab61cd42dc90572355005e00684f9002a001c00680111f4a00843a684f7018e155c01b8017000e0cc419b874d02460f4200bc74d048e00fc2ab878f006d0046003800d1f4a05dc11c801109f213cc27b8fd30b2e) (ReplayFast.packedGroup 3 0x449c010805d001e44ec0fe80090ad9002e2798005800e0004893922b1da208841a7800b002213ac002800d033a4862002c4f11da209b42758275050a10ac00183e903a60d3c893835b22760c8c187831105320a541bb8ecd2382448c128911b000a061424680af018638fc01285a703d60f9c00f801321ba184c0e182e51de9004e00f813f003a17ec8d3806c8023074c1a78ed1002213d427884eb00ba11dc1f2882d062100460e99127000613d400883110e42142c1da803d002500461a781d3224e3b4400184f1001e005c008882d1ece0292008d13b09d609e438b83b30021005e1a780a91d9a45bc1bb4011830a)) (q (ReplayFast.packedGroup 2 0x140bb8009236e09b413887070d7602b41ef84f300161ecc0e98003008a155c020400b88da11ac2e74009800a13e40038001224e00140bc834f02f605dc915816703a63b44001913b0016116c010806500ba003c0048771059a3cf4929851922ae102c0d18db50aae0c4433a822500320052004c34f02ee) (ReplayFast.packedGroup 0 0x7227600040018ed1069e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27928 : (runProg 6 (evenMask 217) (s27928,get4 s27928 0) p27928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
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
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h44 h52 h54 h64 h84 h90 h94 h108 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u127 (R u123 (R u121 Z3045 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s27928 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4374,Z7416,(R u1 Z4 1)⟩,⟨Z801,Z4984,Z801,Z801⟩,⟨(R Z1865 u108 108),(R Z5454 u91 91),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z3386,(R Z5826 u124 124),Z3386,Z3386⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4597 u107 107),Z7636,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1074,(R Z5070 u84 84),Z1074,Z1074⟩,⟨Z2042,(R Z5549 u124 124),Z2042,Z2042⟩,⟨Z3635,(R (R Z6825 u44 44) u108 108),Z3635,Z3635⟩⟩,⟨⟨Z447,Z4771,Z447,Z447⟩,⟨(R u57 Z1248 57),(R Z5169 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2403,(R Z5636 u124 124),Z2403,Z2403⟩,⟨Z3875,Z7017,Z3875,Z3875⟩⟩,⟨⟨Z644,(R Z4889 u115 115),Z644,Z644⟩,⟨(R u1 Z1669 1),(R Z5263 u115 115),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z5730 u124 124),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,⟨(R Z4148 u84 84),(R (R Z7211 u44 44) u108 108),(R Z4148 u84 84),(R Z4148 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4434 u107 107),(R (R Z7479 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),Z5008,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1919,(R (R Z5473 u91 91) u107 107),Z1919,Z1919⟩,⟨Z3443,(R Z5854 u115 115),Z3443,Z3443⟩⟩,⟨⟨Z298,Z4650,Z7713,Z298⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5106 u84 84) u107 107),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2073,Z5569,Z2073,Z2073⟩,⟨Z3712,Z6884,Z3712,Z3712⟩⟩,⟨⟨Z493,(R Z4810 u91 91),Z493,Z493⟩,⟨(R (R (R Z1445 u84 84) u91 91) u124 124),(R Z5208 u91 91),(R (R (R Z1445 u84 84) u91 91) u124 124),(R (R (R Z1445 u84 84) u91 91) u124 124)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5659,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨(R Z4014 u107 107),Z7061,(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩,⟨⟨(R u110 Z682 110),(R Z4911 u84 84),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1735,(R Z5282 u107 107),Z1735,Z1735⟩,⟨(R u127 Z2865 127),(R Z5754 u107 107),(R u127 Z2865 127),(R u127 Z2865 127)⟩,⟨(R Z4194 u91 91),(R (R Z7268 u44 44) u108 108),(R Z4194 u91 91),(R Z4194 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4490,(R (R Z7542 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z922,Z5030,Z922,Z922⟩,⟨Z1954,(R (R (R Z5501 u91 91) u115 115) u124 124),Z1954,Z1954⟩,⟨Z3517,Z6733,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4703 u115 115) u124 124),(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R Z5128 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5596 u124 124),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3763,Z6920,Z3763,Z3763⟩⟩,⟨⟨Z551,Z4842,Z551,Z551⟩,⟨Z1559,Z5228,Z1559,Z1559⟩,⟨Z2602,Z5687,Z2602,Z2602⟩,⟨Z4065,Z7120,Z4065,Z4065⟩⟩,⟨⟨(R u7 Z723 7),Z4931,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1759,(R Z5303 u115 115),Z1759,Z1759⟩,⟨(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),Z5776,(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨Z4228,Z7300,Z4228,Z4228⟩⟩⟩,⟨⟨⟨Z141,Z4540,(R Z7592 u28 28),Z141⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5049 u115 115) u124 124),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),Z5529,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3591,Z6781,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z365 71),(R Z4751 u84 84),(R (R Z7812 u44 44) u108 108),(R u71 Z365 71)⟩,⟨Z1203,(R (R Z5146 u84 84) u124 124),Z1203,Z1203⟩,⟨(R u110 Z2330 110),(R Z5617 u107 107),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3833,Z6959,Z3833,Z3833⟩⟩,⟨⟨(R Z596 u108 108),Z4864,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5245 u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2719,(R Z5712 u115 115),Z2719,Z2719⟩,⟨(R Z4103 u115 115),(R (R Z7167 u44 44) u108 108),(R Z4103 u115 115),(R Z4103 u115 115)⟩⟩,⟨⟨Z774,(R (R Z4964 u91 91) u124 124),Z774,Z774⟩,⟨(R Z1813 u107 107),(R Z5432 u91 91),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z3337,(R (R Z5800 u107 107) u124 124),Z3337,Z3337⟩,⟨(R Z4338 u91 91),(R (R (R Z7358 u28 28) u44 44) u108 108),(R Z4338 u91 91),(R Z4338 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4382,Z7437,(R u1 Z14 1)⟩,⟨Z805,Z4988,Z805,Z805⟩,⟨(R Z1869 u108 108),(R Z5458 u91 91),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z3415,(R Z5833 u124 124),Z3415,Z3415⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4606 u107 107),(R (R Z7650 u28 28) u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R (R Z5091 u84 84) u91 91),Z1079,Z1079⟩,⟨Z2048,(R (R Z5554 u107 107) u115 115),Z2048,Z2048⟩,⟨Z3645,(R (R Z6852 u44 44) u108 108),Z3645,Z3645⟩⟩,⟨⟨Z462,Z4776,Z462,Z462⟩,⟨(R u57 Z1254 57),(R Z5174 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2412,(R Z5641 u124 124),Z2412,Z2412⟩,⟨(R Z3915 u91 91),(R (R (R Z7032 u44 44) u52 52) u108 108),(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩,⟨⟨Z650,(R Z4894 u115 115),Z650,Z650⟩,⟨(R u65 Z1698 65),(R Z5268 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z5735,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨(R Z4160 u84 84),(R Z7225 u52 52),(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4447,(R Z7491 u28 28),(R u65 Z34 65)⟩,⟨Z880,Z5013,Z880,Z880⟩,⟨Z1923,(R (R (R Z5479 u91 91) u107 107) u124 124),Z1923,Z1923⟩,⟨Z3454,(R Z5860 u124 124),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z320 71),Z4658,(R (R Z7723 u44 44) u108 108),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R Z5111 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2077,Z5574,Z2077,Z2077⟩,⟨Z3719,(R Z6891 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z514,Z4820,Z514,Z514⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5212 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2489,Z5665,Z2489,Z2489⟩,⟨(R Z4031 u115 115),(R Z7072 u28 28),(R Z4031 u115 115),(R Z4031 u115 115)⟩⟩,⟨⟨(R u110 Z693 110),(R Z4917 u84 84),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1741,Z5288,Z1741,Z1741⟩,⟨(R u54 Z2894 54),(R (R Z5759 u107 107) u124 124),(R u54 Z2894 54),(R u54 Z2894 54)⟩,⟨Z4206,Z7278,Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4502,(R (R (R Z7562 u44 44) u52 52) u108 108),(R u65 Z69 65)⟩,⟨Z940,(R Z5034 u124 124),Z940,Z940⟩,⟨(R u110 Z1961 110),Z5509,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z3524,Z6752,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z337 7),(R Z4733 u84 84),(R (R Z7772 u44 44) u108 108),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z5132 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2186 u105 105) u108 108) u122 122),Z5602,(R (R (R Z2186 u105 105) u108 108) u122 122),(R (R (R Z2186 u105 105) u108 108) u122 122)⟩,⟨Z3784,Z6924,Z3784,Z3784⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4846,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1579 u63 63),Z5232,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),(R Z5693 u115 115),(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩,⟨Z4074,(R (R (R Z7133 u28 28) u44 44) u108 108),Z4074,Z4074⟩⟩,⟨⟨(R u71 Z739 71),(R Z4935 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1763,(R Z5308 u124 124),Z1763,Z1763⟩,⟨(R u127 (R u123 Z3255 123) 127),(R (R Z5781 u115 115) u124 124),(R u127 (R u123 Z3255 123) 127),(R u127 (R u123 Z3255 123) 127)⟩,⟨Z4240,Z7309,Z4240,Z4240⟩⟩⟩,⟨⟨⟨Z162,(R Z4548 u124 124),Z7606,Z162⟩,⟨Z1044,(R (R Z5058 u84 84) u91 91),Z1044,Z1044⟩,⟨(R u71 Z2010 71),Z5534,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3606,Z6794,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z369 71),(R Z4756 u84 84),Z7822,(R u71 Z369 71)⟩,⟨Z1210,(R Z5151 u84 84),Z1210,Z1210⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z5621 u107 107),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3840,Z6971,Z3840,Z3840⟩⟩,⟨⟨Z602,(R Z4870 u107 107),Z602,Z602⟩,⟨Z1637,Z5250,Z1637,Z1637⟩,⟨Z2735,(R Z5717 u107 107),Z2735,Z2735⟩,⟨Z4112,Z7175,Z4112,Z4112⟩⟩,⟨⟨Z780,Z4971,Z780,Z780⟩,⟨Z1818,(R Z5436 u91 91),Z1818,Z1818⟩,⟨Z3352,(R (R Z5805 u107 107) u124 124),Z3352,Z3352⟩,⟨(R Z4347 u91 91),(R (R Z7373 u44 44) u108 108),(R Z4347 u91 91),(R Z4347 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4405,(R (R Z7451 u28 28) u52 52),(R u65 Z20 65)⟩,⟨Z809,Z4996,Z809,Z809⟩,⟨Z1894,(R (R Z5462 u91 91) u124 124),Z1894,Z1894⟩,⟨Z3425,Z5840,Z3425,Z3425⟩⟩,⟨⟨Z268,Z4622,(R (R Z7674 u44 44) u108 108),Z268⟩,⟨Z1088,(R (R Z5095 u84 84) u91 91),Z1088,Z1088⟩,⟨Z2061,Z5559,Z2061,Z2061⟩,⟨Z3663,(R Z6867 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u90 Z476 90),Z4780,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z5179 u84 84),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u127 Z2435 127),(R Z5648 u124 124),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨(R Z3978 u84 84),(R Z7043 u28 28),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩,⟨⟨Z654,(R Z4899 u124 124),Z654,Z654⟩,⟨Z1714,(R Z5272 u115 115),Z1714,Z1714⟩,⟨Z2848,Z5740,Z2848,Z2848⟩,⟨(R (R Z4172 u84 84) u115 115),(R Z7246 u52 52),(R (R Z4172 u84 84) u115 115),(R (R Z4172 u84 84) u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4455,Z7503,(R u1 Z39 1)⟩,⟨(R u90 Z895 90),Z5018,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1928,(R (R Z5486 u91 91) u124 124),Z1928,Z1928⟩,⟨Z3471,Z6713,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z325 71),(R Z4668 u124 124),(R Z7735 u28 28),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R Z5117 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2081,Z5581,Z2081,Z2081⟩,⟨Z3737,Z6901,Z3737,Z3737⟩⟩,⟨⟨(R Z540 u91 91),Z4826,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z5218 u91 91),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R u57 Z2512 57),(R Z5670 u124 124),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z4042 u124 124),(R (R Z7078 u44 44) u108 108),(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩,⟨⟨(R u7 Z707 7),Z4923,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1749,(R Z5293 u115 115),Z1749,Z1749⟩,⟨Z2914,(R Z5766 u124 124),Z2914,Z2914⟩,⟨Z4212,(R (R (R Z7288 u44 44) u52 52) u108 108),Z4212,Z4212⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4524,Z7573,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z969 u91 91) u115 115),Z5039,(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨(R Z1973 u118 118),Z5517,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3547,Z6764,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z341 7),Z4739,(R (R Z7787 u44 44) u108 108),(R u7 Z341 7)⟩,⟨Z1193,(R Z5138 u84 84),Z1193,Z1193⟩,⟨(R (R Z2213 u44 44) u59 59),(R Z5606 u124 124),(R (R Z2213 u44 44) u59 59),(R (R Z2213 u44 44) u59 59)⟩,⟨Z3818,Z6934,Z3818,Z3818⟩⟩,⟨⟨Z578,Z4852,Z578,Z578⟩,⟨(R u127 Z1588 127),Z5237,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2637 u52 52) u59 59),(R Z5699 u115 115),(R (R Z2637 u52 52) u59 59),(R (R Z2637 u52 52) u59 59)⟩,⟨Z4082,(R Z7150 u52 52),Z4082,Z4082⟩⟩,⟨⟨(R u71 Z746 71),(R Z4955 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1767,(R Z5421 u91 91),Z1767,Z1767⟩,⟨Z3317,(R Z5790 u107 107),Z3317,Z3317⟩,⟨(R Z4248 u124 124),Z7324,(R Z4248 u124 124),(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4571 u115 115),Z7613,(R Z188 u84 84)⟩,⟨Z1054,(R Z5062 u84 84),Z1054,Z1054⟩,⟨(R u71 Z2018 71),Z5538,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3614,(R Z6808 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z392 1),(R Z4760 u84 84),(R (R (R Z7828 u44 44) u52 52) u108 108),(R u1 Z392 1)⟩,⟨Z1223,(R (R Z5157 u84 84) u107 107),Z1223,Z1223⟩,⟨(R u126 (R u110 Z2388 110) 126),Z5626,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3859,(R Z6982 u28 28),Z3859,Z3859⟩⟩,⟨⟨Z621,Z4877,Z621,Z621⟩,⟨(R Z1653 u94 94),Z5254,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z5721 u107 107),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨(R (R Z4130 u84 84) u91 91),Z7183,(R (R Z4130 u84 84) u91 91),(R (R Z4130 u84 84) u91 91)⟩⟩,⟨⟨Z790,Z4975,Z790,Z790⟩,⟨Z1831,(R (R Z5441 u91 91) u124 124),Z1831,Z1831⟩,⟨Z3372,(R (R Z5812 u107 107) u124 124),Z3372,Z3372⟩,⟨(R Z4353 u91 91),Z7398,(R Z4353 u91 91),(R Z4353 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4422,(R (R Z7464 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),Z5002,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1905,(R Z5467 u91 91),Z1905,Z1905⟩,⟨Z3434,(R (R Z5845 u115 115) u124 124),Z3434,Z3434⟩⟩,⟨⟨Z293,(R Z4631 u115 115),(R (R (R Z7693 u28 28) u44 44) u108 108),Z293⟩,⟨Z1108,(R Z5102 u84 84),Z1108,Z1108⟩,⟨Z2068,(R Z5564 u124 124),Z2068,Z2068⟩,⟨Z3689,(R Z6876 u52 52),Z3689,Z3689⟩⟩,⟨⟨(R u90 Z483 90),(R Z4801 u91 91),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R (R Z5185 u84 84) u115 115) u124 124),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R Z2449 u107 107),Z5655,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3998,Z7056,Z3998,Z3998⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4907 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1724,(R Z5278 u107 107),Z1724,Z1724⟩,⟨Z2854,(R (R Z5745 u115 115) u124 124),Z2854,Z2854⟩,⟨(R Z4180 u84 84),(R (R Z7261 u44 44) u108 108),(R Z4180 u84 84),(R Z4180 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4474,(R Z7512 u28 28),(R u1 Z44 1)⟩,⟨(R u90 Z908 90),(R (R Z5024 u107 107) u115 115),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1937,(R (R Z5492 u91 91) u124 124),Z1937,Z1937⟩,⟨Z3500,Z6725,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z329 71),(R Z4694 u115 115),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R Z5121 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z5588,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3758,Z6912,Z3758,Z3758⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4838,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1553,Z5224,Z1553,Z1553⟩,⟨Z2530,Z5681,Z2530,Z2530⟩,⟨Z4054,Z7107,Z4054,Z4054⟩⟩,⟨⟨(R u7 Z716 7),Z4927,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1754,(R Z5298 u115 115),Z1754,Z1754⟩,⟨(R (R Z2928 u118 118) u128 128),Z5771,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,⟨(R Z4218 u107 107),Z7296,(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4534 u115 115),(R Z7578 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z982,Z5044,Z982,Z982⟩,⟨(R u7 Z1987 7),Z5522,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3577,Z6770,Z3577,Z3577⟩⟩,⟨⟨(R u71 Z361 71),(R Z4746 u115 115),(R Z7801 u52 52),(R u71 Z361 71)⟩,⟨Z1198,(R Z5142 u84 84),Z1198,Z1198⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5612 u115 115),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3824,Z6939,Z3824,Z3824⟩⟩,⟨⟨Z586,(R Z4857 u124 124),Z586,Z586⟩,⟨(R Z1600 u91 91),Z5241,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2715 u84 84) u115 115),(R Z5705 u124 124),(R (R Z2715 u84 84) u115 115),(R (R Z2715 u84 84) u115 115)⟩,⟨Z4094,(R Z7156 u52 52),Z4094,Z4094⟩⟩,⟨⟨Z758,(R Z4959 u91 91),Z758,Z758⟩,⟨Z1779,(R Z5425 u91 91),Z1779,Z1779⟩,⟨Z3325,(R (R Z5794 u107 107) u124 124),Z3325,Z3325⟩,⟨(R Z4326 u91 91),(R Z7333 u28 28),(R Z4326 u91 91),(R Z4326 u91 91)⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4582 u124 124),(R (R Z7623 u44 44) u108 108),(R Z192 u84 84)⟩,⟨Z1064,(R Z5066 u84 84),Z1064,Z1064⟩,⟨Z2024,Z5545,Z2024,Z2024⟩,⟨Z3619,(R (R Z6814 u44 44) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z418 65),(R Z4764 u84 84),(R (R Z7843 u44 44) u108 108),(R u65 Z418 65)⟩,⟨(R Z1230 u84 84),(R (R Z5162 u84 84) u107 107),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z5632,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3863,(R (R (R Z6997 u28 28) u44 44) u108 108),Z3863,Z3863⟩⟩,⟨⟨Z631,Z4883,Z631,Z631⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5259 u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z5726,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨(R Z4138 u84 84),(R (R Z7198 u44 44) u108 108),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩,⟨⟨Z796,Z4980,Z796,Z796⟩,⟨Z1854,(R Z5448 u91 91),Z1854,Z1854⟩,⟨Z3378,(R Z5821 u124 124),Z3378,Z3378⟩,⟨(R Z4358 u91 91),(R (R Z7407 u44 44) u108 108),(R Z4358 u91 91),(R Z4358 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4376,(R (R Z7419 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z802,Z4985,Z802,Z802⟩,⟨(R Z1866 u108 108),(R (R Z5455 u91 91) u107 107),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z3388,(R Z5829 u115 115),Z3388,Z3388⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4598 u107 107),(R (R Z7639 u44 44) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1075,(R (R Z5071 u84 84) u124 124),Z1075,Z1075⟩,⟨Z2043,(R Z5551 u107 107),Z2043,Z2043⟩,⟨Z3639,(R (R Z6835 u44 44) u108 108),Z3639,Z3639⟩⟩,⟨⟨Z453,Z4772,Z453,Z453⟩,⟨(R u57 Z1250 57),(R (R Z5170 u84 84) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2405,(R Z5638 u115 115),Z2405,Z2405⟩,⟨Z3881,(R (R Z7018 u44 44) u108 108),Z3881,Z3881⟩⟩,⟨⟨Z646,Z4890,Z646,Z646⟩,⟨(R u1 Z1672 1),Z5264,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z5732,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,⟨(R Z4150 u84 84),Z7215,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4438,(R (R Z7483 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R (R Z859 u89 89) u113 113),Z5009,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1920,(R (R Z5475 u91 91) u107 107),Z1920,Z1920⟩,⟨Z3445,(R (R Z5855 u115 115) u124 124),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z317 7),(R Z4654 u115 115),(R (R Z7714 u44 44) u108 108),(R u7 Z317 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5107 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2074,(R Z5570 u124 124),Z2074,Z2074⟩,⟨Z3713,Z6885,Z3713,Z3713⟩⟩,⟨⟨Z496,(R (R Z4811 u91 91) u124 124),Z496,Z496⟩,⟨Z1447,(R Z5209 u91 91),Z1447,Z1447⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5660,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z4018,(R (R Z7064 u44 44) u108 108),Z4018,Z4018⟩⟩,⟨⟨(R u110 Z685 110),(R Z4913 u84 84),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1736,(R (R Z5283 u107 107) u124 124),Z1736,Z1736⟩,⟨(R u127 Z2866 127),(R Z5755 u107 107),(R u127 Z2866 127),(R u127 Z2866 127)⟩,⟨(R Z4195 u91 91),Z7273,(R Z4195 u91 91),(R Z4195 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4494 u115 115),Z7547,(R u65 Z66 65)⟩,⟨Z926,(R Z5031 u115 115),Z926,Z926⟩,⟨(R u110 Z1955 110),(R Z5503 u91 91),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z3519,(R Z6738 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z334,(R Z4716 u124 124),(R (R (R Z7765 u28 28) u44 44) u108 108),Z334⟩,⟨(R u71 Z1169 71),(R (R Z5129 u84 84) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5598,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3764,Z6921,Z3764,Z3764⟩⟩,⟨⟨Z557,Z4843,Z557,Z557⟩,⟨Z1564,Z5229,Z1564,Z1564⟩,⟨(R (R (R Z2607 u113 113) u118 118) u122 122),Z5689,(R (R (R Z2607 u113 113) u118 118) u122 122),(R (R (R Z2607 u113 113) u118 118) u122 122)⟩,⟨Z4066,Z7121,Z4066,Z4066⟩⟩,⟨⟨(R u7 Z725 7),(R Z4932 u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1760,(R Z5304 u115 115),Z1760,Z1760⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z5777 u124 124),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨Z4229,(R (R Z7303 u44 44) u108 108),Z4229,Z4229⟩⟩⟩,⟨⟨⟨Z156,Z4542,(R (R (R Z7593 u28 28) u44 44) u108 108),Z156⟩,⟨(R (R Z996 u28 28) u52 52),Z5051,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),(R Z5530 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3593,Z6782,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4753 u84 84) u91 91),(R (R (R Z7813 u44 44) u52 52) u108 108),(R u71 Z366 71)⟩,⟨Z1205,(R (R Z5148 u84 84) u107 107),Z1205,Z1205⟩,⟨Z2336,(R Z5618 u107 107),Z2336,Z2336⟩,⟨Z3835,Z6963,Z3835,Z3835⟩⟩,⟨⟨(R Z597 u108 108),Z4865,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5247,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u54 Z2722 54),Z5713,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z4106,(R (R (R Z7168 u44 44) u52 52) u108 108),Z4106,Z4106⟩⟩,⟨⟨Z777,Z4967,Z777,Z777⟩,⟨(R (R Z1815 u107 107) u115 115),(R Z5433 u91 91),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨Z3339,(R (R Z5802 u107 107) u115 115),Z3339,Z3339⟩,⟨(R Z4342 u91 91),(R (R Z7360 u28 28) u52 52),(R Z4342 u91 91),(R Z4342 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4386 u107 107),(R Z7446 u28 28),(R u1 Z15 1)⟩,⟨Z806,(R Z4989 u124 124),Z806,Z806⟩,⟨(R Z1870 u108 108),(R (R Z5459 u91 91) u115 115),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z3417,(R Z5835 u124 124),Z3417,Z3417⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4610 u107 107),Z7654,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u54 Z1080 54),(R (R Z5092 u84 84) u91 91),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2053,(R Z5555 u107 107),Z2053,Z2053⟩,⟨Z3647,(R (R Z6859 u44 44) u108 108),Z3647,Z3647⟩⟩,⟨⟨(R Z464 u26 26),Z4777,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u90 Z1328 90),(R Z5175 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2423,(R Z5643 u115 115),Z2423,Z2423⟩,⟨(R Z3939 u107 107),Z7037,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨Z651,(R Z4895 u115 115),Z651,Z651⟩,⟨(R (R Z1706 u105 105) u113 113),Z5269,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R u54 Z2795 54),(R Z5736 u124 124),(R u54 Z2795 54),(R u54 Z2795 54)⟩,⟨(R Z4162 u84 84),Z7232,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4448,(R (R Z7497 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R Z885 u26 26),Z5015,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1924,(R Z5482 u91 91),Z1924,Z1924⟩,⟨Z3458,(R (R Z5864 u115 115) u124 124),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z321 71),Z4659,(R Z7725 u52 52),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R Z5112 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2078,(R Z5575 u124 124),Z2078,Z2078⟩,⟨Z3722,Z6892,Z3722,Z3722⟩⟩,⟨⟨Z515,Z4822,Z515,Z515⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5214 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u110 Z2495 110),Z5666,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z4034,Z7073,Z4034,Z4034⟩⟩,⟨⟨(R u110 Z696 110),(R Z4918 u84 84),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1743,Z5289,Z1743,Z1743⟩,⟨(R (R Z2903 u52 52) u64 64),Z5762,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,⟨Z4208,(R (R Z7279 u44 44) u108 108),Z4208,Z4208⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4506 u124 124),Z7567,(R u65 Z70 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z5036,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1963,Z5510,Z1963,Z1963⟩,⟨Z3525,(R Z6754 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z338 7),Z4734,Z7777,(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R (R Z5133 u84 84) u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,(R Z5603 u115 115),Z2207,Z2207⟩,⟨Z3786,Z6925,Z3786,Z3786⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4847 u124 124),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1581,(R Z5233 u124 124),Z1581,Z1581⟩,⟨(R (R Z2612 u118 118) u122 122),Z5694,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z4076,(R (R Z7141 u44 44) u108 108),Z4076,Z4076⟩⟩,⟨⟨(R u71 Z740 71),(R Z4952 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1764,(R Z5310 u124 124),Z1764,Z1764⟩,⟨(R u127 (R u123 Z3256 123) 127),Z5783,(R u127 (R u123 Z3256 123) 127),(R u127 (R u123 Z3256 123) 127)⟩,⟨Z4241,Z7311,Z4241,Z4241⟩⟩⟩,⟨⟨⟨Z163,(R Z4554 u107 107),Z7607,Z163⟩,⟨Z1046,(R Z5059 u84 84),Z1046,Z1046⟩,⟨(R u71 Z2012 71),Z5535,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3610,(R (R Z6802 u44 44) u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z370 71),(R Z4757 u84 84),(R (R Z7823 u44 44) u108 108),(R u71 Z370 71)⟩,⟨Z1212,(R Z5153 u84 84),Z1212,Z1212⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z5622 u107 107),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3841,Z6973,Z3841,Z3841⟩⟩,⟨⟨Z605,(R Z4872 u107 107),Z605,Z605⟩,⟨Z1638,Z5251,Z1638,Z1638⟩,⟨Z2761,(R Z5718 u107 107),Z2761,Z2761⟩,⟨(R Z4114 u124 124),Z7176,(R Z4114 u124 124),(R Z4114 u124 124)⟩⟩,⟨⟨Z783,Z4972,Z783,Z783⟩,⟨Z1819,(R Z5437 u91 91),Z1819,Z1819⟩,⟨Z3353,(R (R Z5807 u107 107) u115 115),Z3353,Z3353⟩,⟨(R Z4348 u91 91),Z7378,(R Z4348 u91 91),(R Z4348 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4408,Z7454,(R u65 Z21 65)⟩,⟨Z810,Z4998,Z810,Z810⟩,⟨Z1895,(R (R Z5464 u91 91) u107 107),Z1895,Z1895⟩,⟨Z3427,(R Z5841 u124 124),Z3427,Z3427⟩⟩,⟨⟨Z269,Z4625,(R (R (R Z7683 u44 44) u52 52) u108 108),Z269⟩,⟨(R u54 Z1092 54),(R (R Z5096 u84 84) u91 91),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2062,Z5560,Z2062,Z2062⟩,⟨Z3665,Z6869,Z3665,Z3665⟩⟩,⟨⟨(R u90 Z478 90),Z4781,(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5180 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u127 Z2437 127),(R Z5650 u124 124),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3984,Z7045,Z3984,Z3984⟩⟩,⟨⟨Z657,(R Z4901 u124 124),Z657,Z657⟩,⟨Z1717,Z5273,Z1717,Z1717⟩,⟨(R Z2849 u63 63),(R Z5741 u124 124),(R Z2849 u63 63),(R Z2849 u63 63)⟩,⟨(R Z4174 u84 84),(R Z7251 u28 28),(R Z4174 u84 84),(R Z4174 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4458,Z7505,(R u1 Z40 1)⟩,⟨Z897,(R Z5019 u124 124),Z897,Z897⟩,⟨(R u54 Z1930 54),(R Z5488 u91 91),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z3472,Z6715,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z326 71),Z4682,(R (R (R Z7737 u28 28) u44 44) u108 108),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R (R Z5118 u84 84) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2082,(R Z5582 u124 124),Z2082,Z2082⟩,⟨Z3739,Z6902,Z3739,Z3739⟩⟩,⟨⟨(R Z541 u107 107),Z4832,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z5219 u91 91),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R u57 Z2518 57),(R Z5674 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z4044 u124 124),Z7099,(R Z4044 u124 124),(R Z4044 u124 124)⟩⟩,⟨⟨(R u7 Z710 7),Z4924,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1750,Z5294,Z1750,Z1750⟩,⟨Z2923,Z5768,Z2923,Z2923⟩,⟨Z4214,(R (R Z7289 u44 44) u108 108),Z4214,Z4214⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4526,(R (R Z7574 u44 44) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,(R Z5040 u124 124),Z971,Z971⟩,⟨(R u7 Z1981 7),Z5518,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3550,Z6765,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z342 7),Z4740,(R (R Z7791 u44 44) u108 108),(R u7 Z342 7)⟩,⟨Z1194,(R (R Z5139 u84 84) u107 107),Z1194,Z1194⟩,⟨Z2295,(R Z5608 u107 107),Z2295,Z2295⟩,⟨Z3820,(R Z6936 u28 28),Z3820,Z3820⟩⟩,⟨⟨Z580,Z4853,Z580,Z580⟩,⟨(R u127 Z1589 127),(R Z5238 u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2638 u52 52) u59 59),(R (R Z5700 u115 115) u124 124),(R (R Z2638 u52 52) u59 59),(R (R Z2638 u52 52) u59 59)⟩,⟨(R Z4086 u107 107),Z7151,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4956 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1770,(R (R Z5422 u91 91) u107 107),Z1770,Z1770⟩,⟨Z3319,(R (R Z5791 u107 107) u115 115),Z3319,Z3319⟩,⟨(R Z4316 u91 91),Z7327,(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩⟩,⟨⟨⟨Z189,Z4574,(R (R Z7614 u44 44) u108 108),Z189⟩,⟨Z1056,(R Z5063 u84 84),Z1056,Z1056⟩,⟨(R u71 Z2019 71),Z5539,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3615,Z6810,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z398 1),(R Z4761 u84 84),(R (R Z7829 u44 44) u108 108),(R u1 Z398 1)⟩,⟨Z1224,(R (R Z5158 u84 84) u107 107),Z1224,Z1224⟩,⟨(R u126 (R u110 Z2390 110) 126),Z5628,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3860,Z6985,Z3860,Z3860⟩⟩,⟨⟨Z625,Z4879,Z625,Z625⟩,⟨(R (R Z1654 u94 94) u128 128),Z5255,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),(R Z5722 u107 107),(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩,⟨(R (R Z4132 u84 84) u91 91),(R Z7192 u28 28),(R (R Z4132 u84 84) u91 91),(R (R Z4132 u84 84) u91 91)⟩⟩,⟨⟨Z791,Z4976,Z791,Z791⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5443 u91 91),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z3373,(R (R Z5814 u107 107) u124 124),Z3373,Z3373⟩,⟨(R Z4354 u91 91),Z7399,(R Z4354 u91 91),(R Z4354 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4426,Z7469,(R u65 Z26 65)⟩,⟨(R u1 Z830 1),(R Z5003 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1909,(R Z5469 u91 91),Z1909,Z1909⟩,⟨Z3437,(R Z5848 u124 124),Z3437,Z3437⟩⟩,⟨⟨Z294,Z4636,Z7698,Z294⟩,⟨Z1114,(R Z5103 u84 84),Z1114,Z1114⟩,⟨Z2069,Z5566,Z2069,Z2069⟩,⟨Z3707,(R (R Z6878 u44 44) u108 108),Z3707,Z3707⟩⟩,⟨⟨(R u90 Z485 90),(R Z4802 u91 91),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1364 u28 28) u59 59),(R Z5187 u84 84),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨Z2454,Z5656,Z2454,Z2454⟩,⟨Z4002,(R Z7058 u28 28),Z4002,Z4002⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4908 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1726,(R Z5279 u107 107),Z1726,Z1726⟩,⟨Z2855,Z5747,Z2855,Z2855⟩,⟨(R (R Z4182 u84 84) u124 124),Z7265,(R (R Z4182 u84 84) u124 124),(R (R Z4182 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4478 u107 107),(R (R Z7518 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u90 Z910 90),(R Z5025 u107 107),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u54 Z1940 54),(R Z5495 u91 91),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3505,Z6726,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z330 71),(R Z4696 u115 115),(R (R Z7757 u28 28) u52 52),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R Z5123 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2099 57),Z5592,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3759,(R (R Z6913 u44 44) u108 108),Z3759,Z3759⟩⟩,⟨⟨Z546,Z4839,Z546,Z546⟩,⟨Z1554,Z5225,Z1554,Z1554⟩,⟨Z2560,Z5683,Z2560,Z2560⟩,⟨Z4056,Z7109,Z4056,Z4056⟩⟩,⟨⟨(R u7 Z719 7),(R Z4928 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1755,Z5299,Z1755,Z1755⟩,⟨(R (R Z2930 u118 118) u128 128),(R Z5772 u124 124),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,⟨Z4221,(R Z7297 u28 28),Z4221,Z4221⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4537,(R (R Z7584 u44 44) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z991 u28 28),(R Z5045 u124 124),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u7 Z1990 7),Z5525,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3578,(R (R Z6775 u44 44) u108 108),Z3578,Z3578⟩⟩,⟨⟨(R u71 Z362 71),Z4747,(R Z7806 u52 52),(R u71 Z362 71)⟩,⟨Z1199,(R (R Z5143 u84 84) u115 115),Z1199,Z1199⟩,⟨(R (R Z2320 u46 46) u61 61),Z5613,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3825,(R (R Z6942 u44 44) u108 108),Z3825,Z3825⟩⟩,⟨⟨Z589,Z4860,Z589,Z589⟩,⟨Z1606,(R Z5242 u115 115),Z1606,Z1606⟩,⟨(R (R (R Z2716 u84 84) u115 115) u124 124),(R Z5708 u107 107),(R (R (R Z2716 u84 84) u115 115) u124 124),(R (R (R Z2716 u84 84) u115 115) u124 124)⟩,⟨Z4098,(R (R Z7159 u44 44) u108 108),Z4098,Z4098⟩⟩,⟨⟨Z768,(R Z4960 u91 91),Z768,Z768⟩,⟨Z1782,(R Z5427 u91 91),Z1782,Z1782⟩,⟨Z3326,(R Z5796 u107 107),Z3326,Z3326⟩,⟨(R Z4327 u91 91),Z7334,(R Z4327 u91 91),(R Z4327 u91 91)⟩⟩⟩,⟨⟨⟨Z194,(R Z4584 u124 124),(R (R Z7627 u44 44) u108 108),Z194⟩,⟨Z1067,(R Z5067 u84 84),Z1067,Z1067⟩,⟨Z2030,(R Z5546 u115 115),Z2030,Z2030⟩,⟨Z3620,(R Z6816 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z424 65),(R Z4765 u84 84),(R (R (R Z7844 u44 44) u52 52) u108 108),(R u65 Z424 65)⟩,⟨(R Z1231 u84 84),(R (R (R Z5163 u84 84) u107 107) u124 124),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u110 Z2396 110),(R Z5633 u115 115),(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3864,(R (R Z7005 u44 44) u108 108),Z3864,Z3864⟩⟩,⟨⟨Z635,Z4885,Z635,Z635⟩,⟨Z1659,Z5260,Z1659,Z1659⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z5727 u115 115),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨(R Z4142 u84 84),Z7199,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩,⟨⟨Z797,Z4981,Z797,Z797⟩,⟨Z1856,(R Z5450 u91 91),Z1856,Z1856⟩,⟨Z3382,(R Z5823 u115 115),Z3382,Z3382⟩,⟨(R Z4360 u91 91),Z7411,(R Z4360 u91 91),(R Z4360 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4377,Z7427,(R u1 Z6 1)⟩,⟨Z803,(R Z4986 u115 115),Z803,Z803⟩,⟨Z1867,(R Z5456 u91 91),Z1867,Z1867⟩,⟨Z3390,(R (R Z5830 u115 115) u124 124),Z3390,Z3390⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4599 u107 107),(R Z7646 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R (R Z5088 u84 84) u91 91),Z1076,Z1076⟩,⟨Z2044,(R Z5552 u107 107),Z2044,Z2044⟩,⟨Z3642,(R Z6837 u52 52),Z3642,Z3642⟩⟩,⟨⟨Z458,Z4773,Z458,Z458⟩,⟨(R u57 Z1251 57),(R Z5172 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2406,Z5639,Z2406,Z2406⟩,⟨Z3895,(R Z7020 u52 52),Z3895,Z3895⟩⟩,⟨⟨Z647,Z4891,Z647,Z647⟩,⟨(R u65 Z1689 65),Z5265,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z5733 u115 115),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨(R (R Z4154 u84 84) u107 107),Z7221,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4442,(R (R (R Z7484 u44 44) u52 52) u108 108),(R u65 Z32 65)⟩,⟨Z864,(R Z5010 u124 124),Z864,Z864⟩,⟨Z1921,(R (R Z5477 u91 91) u107 107),Z1921,Z1921⟩,⟨Z3446,Z5857,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z318 71),(R Z4655 u115 115),(R Z7716 u52 52),(R u71 Z318 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5108 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2075,(R Z5572 u115 115),Z2075,Z2075⟩,⟨Z3715,Z6888,Z3715,Z3715⟩⟩,⟨⟨Z499,Z4815,Z499,Z499⟩,⟨Z1461,(R Z5210 u91 91),Z1461,Z1461⟩,⟨(R u110 Z2482 110),(R Z5661 u124 124),(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z4022,Z7069,Z4022,Z4022⟩⟩,⟨⟨Z689,(R Z4914 u84 84),Z689,Z689⟩,⟨Z1739,Z5286,Z1739,Z1739⟩,⟨(R Z2874 u115 115),(R Z5757 u107 107),(R Z2874 u115 115),(R Z2874 u115 115)⟩,⟨(R Z4196 u91 91),(R (R Z7274 u44 44) u108 108),(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4498,(R (R Z7548 u44 44) u108 108),(R u65 Z67 65)⟩,⟨Z928,Z5032,Z928,Z928⟩,⟨Z1957,(R (R Z5504 u91 91) u124 124),Z1957,Z1957⟩,⟨Z3521,(R (R Z6744 u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z335 7),(R Z4722 u124 124),(R (R Z7768 u28 28) u52 52),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R Z5130 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5599 u107 107),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3773,(R Z6922 u28 28),Z3773,Z3773⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4844 u115 115),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1574,(R Z5230 u115 115),Z1574,Z1574⟩,⟨(R (R (R Z2608 u113 113) u118 118) u122 122),Z5690,(R (R (R Z2608 u113 113) u118 118) u122 122),(R (R (R Z2608 u113 113) u118 118) u122 122)⟩,⟨Z4067,(R (R Z7124 u44 44) u108 108),Z4067,Z4067⟩⟩,⟨⟨(R u71 Z733 71),Z4933,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1761,(R (R Z5305 u115 115) u124 124),Z1761,Z1761⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z5779 u115 115),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨Z4231,Z7304,Z4231,Z4231⟩⟩⟩,⟨⟨⟨Z159,Z4543,(R (R Z7595 u28 28) u52 52),Z159⟩,⟨Z1023,(R Z5052 u124 124),Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z5532,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3595,(R Z6783 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z367 71),(R Z4754 u84 84),(R (R Z7814 u44 44) u108 108),(R u71 Z367 71)⟩,⟨Z1206,(R Z5149 u84 84),Z1206,Z1206⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z5619 u107 107),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3837,(R (R Z6967 u44 44) u108 108),Z3837,Z3837⟩⟩,⟨⟨(R Z598 u108 108),(R Z4866 u124 124),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5248,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u54 Z2725 54),Z5714,(R u54 Z2725 54),(R u54 Z2725 54)⟩,⟨Z4108,Z7173,Z4108,Z4108⟩⟩,⟨⟨Z778,Z4968,Z778,Z778⟩,⟨(R (R Z1816 u107 107) u115 115),(R (R Z5434 u91 91) u107 107),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨Z3341,(R Z5803 u107 107),Z3341,Z3341⟩,⟨(R Z4345 u91 91),Z7365,(R Z4345 u91 91),(R Z4345 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4394,(R Z7448 u28 28),(R u1 Z18 1)⟩,⟨Z807,Z4991,Z807,Z807⟩,⟨Z1871,(R Z5460 u91 91),Z1871,Z1871⟩,⟨Z3422,(R Z5838 u115 115),Z3422,Z3422⟩⟩,⟨⟨Z247,(R (R Z4614 u107 107) u124 124),Z7659,Z247⟩,⟨Z1082,(R (R (R Z5093 u84 84) u91 91) u107 107),Z1082,Z1082⟩,⟨Z2057,(R Z5556 u107 107),Z2057,Z2057⟩,⟨Z3653,(R Z6861 u52 52),Z3653,Z3653⟩⟩,⟨⟨(R u90 Z469 90),Z4778,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R Z5176 u84 84) u124 124),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2427 u63 63),(R Z5644 u115 115),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3974,Z7038,Z3974,Z3974⟩⟩,⟨⟨Z652,(R (R Z4896 u115 115) u124 124),Z652,Z652⟩,⟨Z1712,Z5270,Z1712,Z1712⟩,⟨Z2825,(R Z5738 u115 115),Z2825,Z2825⟩,⟨(R Z4166 u84 84),Z7241,(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4451 u115 115),(R Z7499 u52 52),(R u1 Z37 1)⟩,⟨Z887,(R Z5016 u115 115),Z887,Z887⟩,⟨Z1925,(R Z5484 u91 91),Z1925,Z1925⟩,⟨Z3469,(R (R Z5866 u115 115) u124 124),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z322 71),Z4662,(R (R Z7727 u44 44) u108 108),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R (R Z5113 u84 84) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2079,(R Z5577 u115 115),Z2079,Z2079⟩,⟨Z3733,Z6894,Z3733,Z3733⟩⟩,⟨⟨Z519,Z4823,Z519,Z519⟩,⟨(R Z1473 u61 61),(R Z5215 u91 91),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2505 u108 108) u128 128),Z5668,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z4036,Z7074,Z4036,Z4036⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4919 u84 84) u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1744,(R Z5290 u124 124),Z1744,Z1744⟩,⟨Z2910,Z5764,Z2910,Z2910⟩,⟨Z4209,(R (R Z7283 u44 44) u108 108),Z4209,Z4209⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4514,Z7569,(R u65 Z71 65)⟩,⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R Z5037 u115 115),(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,⟨(R u110 Z1965 110),Z5513,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z3545,Z6757,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z339 7),(R Z4736 u91 91),(R (R Z7778 u44 44) u108 108),(R u7 Z339 7)⟩,⟨Z1182,(R Z5134 u84 84),Z1182,Z1182⟩,⟨(R (R Z2210 u44 44) u59 59),Z5604,(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,⟨Z3789,(R (R Z6928 u44 44) u108 108),Z3789,Z3789⟩⟩,⟨⟨Z573,Z4849,Z573,Z573⟩,⟨Z1582,Z5235,Z1582,Z1582⟩,⟨Z2632,Z5695,Z2632,Z2632⟩,⟨Z4078,Z7146,Z4078,Z4078⟩⟩,⟨⟨(R u71 Z742 71),(R Z4953 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R Z5418 u91 91),Z1765,Z1765⟩,⟨(R u127 Z3257 127),(R Z5784 u124 124),(R u127 Z3257 127),(R u127 Z3257 127)⟩,⟨Z4242,Z7313,Z4242,Z4242⟩⟩⟩,⟨⟨⟨Z164,Z4566,(R (R Z7608 u44 44) u108 108),Z164⟩,⟨Z1051,(R Z5060 u84 84),Z1051,Z1051⟩,⟨(R u71 Z2013 71),Z5536,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3611,(R Z6804 u52 52),Z3611,Z3611⟩⟩,⟨⟨Z387,(R Z4758 u84 84),(R Z7825 u52 52),Z387⟩,⟨Z1217,(R Z5154 u84 84),Z1217,Z1217⟩,⟨(R u126 (R u110 Z2384 110) 126),(R (R Z5623 u107 107) u124 124),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3854,Z6976,Z3854,Z3854⟩⟩,⟨⟨Z609,(R Z4873 u107 107),Z609,Z609⟩,⟨Z1640,Z5252,Z1640,Z1640⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),(R Z5719 u107 107),(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩,⟨(R Z4116 u124 124),Z7177,(R Z4116 u124 124),(R Z4116 u124 124)⟩⟩,⟨⟨Z785,Z4973,Z785,Z785⟩,⟨Z1822,(R Z5439 u91 91),Z1822,Z1822⟩,⟨Z3355,(R (R Z5808 u107 107) u115 115),Z3355,Z3355⟩,⟨(R (R Z4350 u91 91) u115 115),(R (R Z7379 u44 44) u108 108),(R (R Z4350 u91 91) u115 115),(R (R Z4350 u91 91) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4414 u124 124),(R (R Z7457 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z4999,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1900,(R Z5465 u91 91),Z1900,Z1900⟩,⟨Z3428,(R Z5843 u115 115),Z3428,Z3428⟩⟩,⟨⟨Z270,Z4627,(R Z7689 u28 28),Z270⟩,⟨Z1103,(R (R Z5098 u84 84) u91 91),Z1103,Z1103⟩,⟨Z2064,Z5562,Z2064,Z2064⟩,⟨Z3666,(R (R Z6870 u44 44) u108 108),Z3666,Z3666⟩⟩,⟨⟨(R u90 Z480 90),(R Z4782 u124 124),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1355,(R (R Z5181 u84 84) u124 124),Z1355,Z1355⟩,⟨(R u127 Z2441 127),Z5653,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨(R Z3990 u91 91),(R (R Z7049 u44 44) u108 108),(R Z3990 u91 91),(R Z3990 u91 91)⟩⟩,⟨⟨Z663,(R Z4904 u84 84),Z663,Z663⟩,⟨Z1720,Z5274,Z1720,Z1720⟩,⟨(R Z2850 u63 63),(R Z5743 u115 115),(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨(R Z4176 u84 84),(R Z7252 u28 28),(R Z4176 u84 84),(R Z4176 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4462 u124 124),(R (R Z7508 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u90 Z899 90),(R Z5021 u107 107),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1931,(R Z5490 u91 91),Z1931,Z1931⟩,⟨Z3488,Z6716,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z327 71),(R Z4686 u124 124),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z5119 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),(R Z5584 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3756,Z6909,Z3756,Z3756⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4834,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5220 u91 91) u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2521 57),(R Z5676 u107 107),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨(R Z4050 u84 84),Z7100,(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩,⟨⟨(R u7 Z713 7),Z4925,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1751,Z5295,Z1751,Z1751⟩,⟨(R (R Z2925 u118 118) u128 128),(R Z5769 u115 115),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,⟨Z4216,Z7294,Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4529,(R Z7576 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,(R Z5042 u115 115),Z973,Z973⟩,⟨(R u7 Z1984 7),(R Z5519 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3572,Z6766,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z343 7),Z4741,(R (R (R Z7792 u44 44) u52 52) u108 108),(R u7 Z343 7)⟩,⟨Z1195,(R Z5140 u84 84),Z1195,Z1195⟩,⟨Z2310,Z5609,Z2310,Z2310⟩,⟨Z3821,Z6937,Z3821,Z3821⟩⟩,⟨⟨Z583,(R Z4854 u115 115),Z583,Z583⟩,⟨(R u127 Z1594 127),Z5239,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2704,Z5702,Z2704,Z2704⟩,⟨Z4090,Z7153,Z4090,Z4090⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4957 u91 91) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1771,(R Z5423 u91 91),Z1771,Z1771⟩,⟨Z3321,(R Z5792 u107 107),Z3321,Z3321⟩,⟨(R Z4322 u91 91),(R (R Z7328 u44 44) u108 108),(R Z4322 u91 91),(R Z4322 u91 91)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4576,(R (R Z7619 u44 44) u108 108),(R Z190 u84 84)⟩,⟨Z1058,(R (R Z5064 u84 84) u107 107),Z1058,Z1058⟩,⟨(R u71 Z2021 71),(R Z5540 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3616,Z6811,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z402 1),(R Z4762 u84 84),(R (R Z7837 u44 44) u108 108),(R u1 Z402 1)⟩,⟨Z1228,(R (R Z5159 u84 84) u107 107),Z1228,Z1228⟩,⟨(R u126 (R u110 Z2391 110) 126),Z5629,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3861,(R (R Z6988 u44 44) u108 108),Z3861,Z3861⟩⟩,⟨⟨Z626,Z4880,Z626,Z626⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5256 u124 124),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2771 u113 113) u125 125),(R (R Z5723 u107 107) u124 124),(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,⟨(R Z4134 u84 84),Z7193,(R Z4134 u84 84),(R Z4134 u84 84)⟩⟩,⟨⟨Z794,(R Z4977 u124 124),Z794,Z794⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5444 u91 91),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z3375,Z5817,Z3375,Z3375⟩,⟨(R Z4355 u91 91),Z7400,(R Z4355 u91 91),(R Z4355 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4430,(R (R Z7470 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),Z5006,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1911,(R Z5470 u91 91),Z1911,Z1911⟩,⟨Z3439,(R Z5850 u124 124),Z3439,Z3439⟩⟩,⟨⟨Z295,(R Z4642 u124 124),(R Z7703 u52 52),Z295⟩,⟨(R Z1123 u94 94),(R Z5104 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2070,(R Z5567 u115 115),Z2070,Z2070⟩,⟨Z3708,(R (R (R Z6879 u44 44) u52 52) u108 108),Z3708,Z3708⟩⟩,⟨⟨(R u90 Z486 90),(R Z4807 u91 91),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1365 u28 28) u59 59),(R (R Z5188 u84 84) u124 124),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨Z2463,Z5657,Z2463,Z2463⟩,⟨Z4006,Z7059,Z4006,Z4006⟩⟩,⟨⟨Z679,(R Z4909 u84 84),Z679,Z679⟩,⟨Z1729,(R (R Z5280 u107 107) u115 115),Z1729,Z1729⟩,⟨(R u127 Z2859 127),(R Z5748 u124 124),(R u127 Z2859 127),(R u127 Z2859 127)⟩,⟨(R (R Z4184 u84 84) u124 124),Z7266,(R (R Z4184 u84 84) u124 124),(R (R Z4184 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4484,(R Z7520 u52 52),(R u65 Z63 65)⟩,⟨(R Z913 u84 84),(R Z5026 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1951,(R Z5496 u91 91),Z1951,Z1951⟩,⟨Z3506,(R (R Z6727 u44 44) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z331 71),(R Z4700 u115 115),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R (R Z5125 u84 84) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,Z5594,Z2136,Z2136⟩,⟨Z3760,Z6918,Z3760,Z3760⟩⟩,⟨⟨Z547,(R Z4840 u107 107),Z547,Z547⟩,⟨Z1556,(R Z5226 u107 107),Z1556,Z1556⟩,⟨(R u54 Z2566 54),Z5684,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨(R Z4062 u91 91),Z7110,(R Z4062 u91 91),(R Z4062 u91 91)⟩⟩,⟨⟨(R u7 Z720 7),Z4929,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1756,Z5300,Z1756,Z1756⟩,⟨(R u57 Z2946 57),(R Z5774 u115 115),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4224,Z7298,Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4538,(R Z7586 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5047 u115 115),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1992 7),Z5526,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3579,Z6779,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z363 71),Z4748,(R (R Z7808 u44 44) u108 108),(R u71 Z363 71)⟩,⟨Z1200,(R Z5144 u84 84),Z1200,Z1200⟩,⟨(R u110 Z2323 110),Z5614,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3829,Z6947,Z3829,Z3829⟩⟩,⟨⟨Z593,Z4861,Z593,Z593⟩,⟨Z1614,Z5243,Z1614,Z1614⟩,⟨(R (R (R Z2717 u84 84) u115 115) u124 124),Z5710,(R (R (R Z2717 u84 84) u115 115) u124 124),(R (R (R Z2717 u84 84) u115 115) u124 124)⟩,⟨Z4100,(R (R Z7163 u44 44) u108 108),Z4100,Z4100⟩⟩,⟨⟨Z770,(R Z4962 u91 91),Z770,Z770⟩,⟨Z1787,(R Z5428 u91 91),Z1787,Z1787⟩,⟨Z3333,(R Z5798 u107 107),Z3333,Z3333⟩,⟨(R Z4330 u91 91),Z7337,(R Z4330 u91 91),(R Z4330 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4590 u107 107),(R (R (R Z7628 u44 44) u52 52) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,(R (R Z5068 u84 84) u115 115),Z1070,Z1070⟩,⟨Z2032,Z5547,Z2032,Z2032⟩,⟨Z3632,Z6818,Z3632,Z3632⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z4766 u84 84) u124 124),(R (R (R Z7849 u44 44) u52 52) u108 108),(R (R Z436 u89 89) u105 105)⟩,⟨(R Z1233 u84 84),(R Z5165 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2401,Z5634,Z2401,Z2401⟩,⟨Z3866,Z7009,Z3866,Z3866⟩⟩,⟨⟨Z637,Z4886,Z637,Z637⟩,⟨(R u1 Z1663 1),Z5261,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z5728,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨(R Z4143 u84 84),Z7203,(R Z4143 u84 84),(R Z4143 u84 84)⟩⟩,⟨⟨Z798,(R Z4982 u107 107),Z798,Z798⟩,⟨Z1860,(R Z5451 u91 91),Z1860,Z1860⟩,⟨Z3384,Z5824,Z3384,Z3384⟩,⟨(R (R Z4362 u91 91) u124 124),Z7412,(R (R Z4362 u91 91) u124 124),(R (R Z4362 u91 91) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4379,(R Z7434 u28 28),(R u1 Z7 1)⟩,⟨Z804,Z4987,Z804,Z804⟩,⟨(R Z1868 u108 108),(R Z5457 u91 91),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z3413,Z5832,Z3413,Z3413⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4603 u107 107) u115 115),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R (R Z5090 u84 84) u91 91),Z1077,Z1077⟩,⟨Z2047,(R Z5553 u107 107),Z2047,Z2047⟩,⟨Z3644,(R (R (R Z6844 u28 28) u44 44) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R Z461 u26 26),Z4774,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u57 Z1253 57),(R (R Z5173 u84 84) u115 115),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2408,Z5640,Z2408,Z2408⟩,⟨Z3899,(R (R Z7031 u44 44) u108 108),Z3899,Z3899⟩⟩,⟨⟨Z649,(R Z4892 u124 124),Z649,Z649⟩,⟨(R u65 Z1692 65),(R Z5266 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z5734,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨(R Z4158 u84 84),(R (R Z7223 u44 44) u108 108),(R Z4158 u84 84),(R Z4158 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4446,Z7489,(R u65 Z33 65)⟩,⟨Z876,(R Z5012 u107 107),Z876,Z876⟩,⟨Z1922,(R (R Z5478 u91 91) u107 107),Z1922,Z1922⟩,⟨Z3452,(R Z5858 u124 124),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z319 71),Z4657,(R (R Z7719 u44 44) u108 108),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R Z5109 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2076,Z5573,Z2076,Z2076⟩,⟨Z3716,Z6889,Z3716,Z3716⟩⟩,⟨⟨Z503,Z4819,Z503,Z503⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5211 u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u110 Z2484 110),(R Z5663 u107 107),(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨(R Z4030 u115 115),Z7070,(R Z4030 u115 115),(R Z4030 u115 115)⟩⟩,⟨⟨(R u110 Z691 110),(R Z4915 u84 84),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1740,(R Z5287 u115 115),Z1740,Z1740⟩,⟨Z2878,(R Z5758 u107 107),Z2878,Z2878⟩,⟨Z4200,(R Z7276 u52 52),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4500,(R (R Z7557 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z938,Z5033,Z938,Z938⟩,⟨(R u110 Z1959 110),(R (R Z5506 u91 91) u124 124),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z3522,Z6748,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z336 7),(R Z4724 u124 124),Z7769,(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z5131 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u110 Z2180 110),Z5600,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3776,Z6923,Z3776,Z3776⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4845,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1577 u63 63),Z5231,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2610 u113 113) u122 122),(R Z5691 u124 124),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,⟨Z4068,(R Z7126 u52 52),Z4068,Z4068⟩⟩,⟨⟨(R u71 Z736 71),Z4934,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1762,Z5307,Z1762,Z1762⟩,⟨(R u127 (R u123 Z3254 123) 127),(R Z5780 u115 115),(R u127 (R u123 Z3254 123) 127),(R u127 (R u123 Z3254 123) 127)⟩,⟨Z4237,Z7308,Z4237,Z4237⟩⟩⟩,⟨⟨⟨Z161,(R Z4546 u124 124),Z7605,Z161⟩,⟨Z1032,(R Z5054 u124 124),Z1032,Z1032⟩,⟨(R u71 Z2007 71),(R Z5533 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3596,(R (R Z6789 u44 44) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z368 71),(R Z4755 u84 84),(R (R Z7819 u44 44) u108 108),(R u71 Z368 71)⟩,⟨Z1207,(R Z5150 u84 84),Z1207,Z1207⟩,⟨(R u126 (R u110 Z2377 110) 126),(R (R Z5620 u107 107) u115 115),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3839,(R Z6969 u52 52),Z3839,Z3839⟩⟩,⟨⟨Z599,(R Z4868 u107 107),Z599,Z599⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5249 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2726 54),(R Z5715 u124 124),(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z4110,Z7174,Z4110,Z4110⟩⟩,⟨⟨Z779,(R Z4970 u107 107),Z779,Z779⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z5435 u91 91),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z3351,(R Z5804 u107 107),Z3351,Z3351⟩,⟨(R Z4346 u91 91),Z7370,(R Z4346 u91 91),(R Z4346 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4403 u115 115),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z808,Z4992,Z808,Z808⟩,⟨Z1879,(R Z5461 u91 91),Z1879,Z1879⟩,⟨Z3424,Z5839,Z3424,Z3424⟩⟩,⟨⟨Z267,(R (R Z4616 u107 107) u124 124),Z7668,Z267⟩,⟨(R u54 Z1086 54),(R (R Z5094 u84 84) u91 91),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2059,(R (R Z5557 u107 107) u124 124),Z2059,Z2059⟩,⟨Z3656,(R (R Z6865 u44 44) u108 108),Z3656,Z3656⟩⟩,⟨⟨(R u90 Z472 90),(R Z4779 u115 115),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R Z5178 u84 84) u115 115),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u127 Z2430 127),(R (R Z5645 u115 115) u124 124),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3976,Z7040,Z3976,Z3976⟩⟩,⟨⟨Z653,Z4898,Z653,Z653⟩,⟨Z1713,Z5271,Z1713,Z1713⟩,⟨Z2826,Z5739,Z2826,Z2826⟩,⟨(R Z4168 u84 84),(R (R Z7244 u44 44) u108 108),(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4453,Z7501,(R u1 Z38 1)⟩,⟨(R Z888 u26 26),Z5017,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u54 Z1927 54),(R Z5485 u91 91),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z3470,(R Z5869 u124 124),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z324 71),(R Z4666 u124 124),(R (R (R Z7728 u44 44) u52 52) u108 108),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R Z5116 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2080,(R (R Z5579 u115 115) u124 124),Z2080,Z2080⟩,⟨Z3735,(R (R Z6897 u44 44) u108 108),Z3735,Z3735⟩⟩,⟨⟨Z520,(R Z4824 u124 124),Z520,Z520⟩,⟨Z1487,(R Z5216 u91 91),Z1487,Z1487⟩,⟨(R u57 Z2509 57),Z5669,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4038,Z7075,Z4038,Z4038⟩⟩,⟨⟨Z705,(R Z4922 u91 91),Z705,Z705⟩,⟨Z1746,Z5292,Z1746,Z1746⟩,⟨Z2911,Z5765,Z2911,Z2911⟩,⟨Z4211,(R (R Z7287 u44 44) u108 108),Z4211,Z4211⟩⟩⟩,⟨⟨⟨Z88,(R Z4518 u107 107),Z7572,Z88⟩,⟨(R (R (R Z968 u84 84) u91 91) u115 115),Z5038,(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,⟨(R u110 Z1968 110),Z5515,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z3546,(R (R Z6760 u44 44) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z340 7),Z4737,(R (R Z7783 u44 44) u108 108),(R u7 Z340 7)⟩,⟨Z1187,(R (R Z5136 u84 84) u124 124),Z1187,Z1187⟩,⟨(R (R Z2212 u44 44) u59 59),Z5605,(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,⟨Z3816,Z6933,Z3816,Z3816⟩⟩,⟨⟨Z575,(R Z4850 u107 107),Z575,Z575⟩,⟨(R u127 Z1583 127),Z5236,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2635 u52 52) u59 59),(R Z5696 u124 124),(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,⟨Z4080,(R (R Z7148 u44 44) u108 108),Z4080,Z4080⟩⟩,⟨⟨(R u71 Z745 71),(R Z4954 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1766,(R Z5420 u91 91),Z1766,Z1766⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z5786 u124 124),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨(R Z4246 u124 124),Z7320,(R Z4246 u124 124),(R Z4246 u124 124)⟩⟩⟩,⟨⟨⟨Z185,(R Z4570 u115 115),Z7612,Z185⟩,⟨Z1053,(R Z5061 u84 84),Z1053,Z1053⟩,⟨(R u71 Z2016 71),(R Z5537 u115 115),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3613,Z6806,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4759 u84 84) u107 107),(R (R Z7827 u44 44) u108 108),(R u1 Z389 1)⟩,⟨Z1222,(R (R Z5155 u84 84) u124 124),Z1222,Z1222⟩,⟨(R u126 (R u110 Z2386 110) 126),Z5625,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3858,(R (R Z6978 u44 44) u108 108),Z3858,Z3858⟩⟩,⟨⟨Z620,(R (R Z4874 u107 107) u124 124),Z620,Z620⟩,⟨Z1649,(R Z5253 u115 115),Z1649,Z1649⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R Z5720 u107 107) u115 115),(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩,⟨(R Z4122 u84 84),Z7179,(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩,⟨⟨Z787,(R Z4974 u115 115),Z787,Z787⟩,⟨Z1825,(R Z5440 u91 91),Z1825,Z1825⟩,⟨Z3357,(R (R (R Z5809 u107 107) u115 115) u124 124),Z3357,Z3357⟩,⟨(R (R Z4351 u91 91) u115 115),(R (R Z7392 u44 44) u108 108),(R (R Z4351 u91 91) u115 115),(R (R Z4351 u91 91) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4416 u124 124),Z7461,(R u65 Z23 65)⟩,⟨(R u1 Z817 1),(R Z5000 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1903,(R Z5466 u91 91),Z1903,Z1903⟩,⟨Z3430,(R Z5844 u115 115),Z3430,Z3430⟩⟩,⟨⟨Z287,Z4628,(R Z7692 u28 28),Z287⟩,⟨Z1105,(R (R (R Z5100 u84 84) u91 91) u124 124),Z1105,Z1105⟩,⟨Z2067,Z5563,Z2067,Z2067⟩,⟨Z3668,(R (R Z6874 u44 44) u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u90 Z482 90),(R Z4799 u91 91),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1358,(R (R Z5183 u84 84) u115 115),Z1358,Z1358⟩,⟨(R u127 Z2443 127),(R Z5654 u107 107),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3994,Z7055,Z3994,Z3994⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4906 u84 84) u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1723,(R Z5275 u124 124),Z1723,Z1723⟩,⟨(R u127 Z2853 127),(R Z5744 u115 115),(R u127 Z2853 127),(R u127 Z2853 127)⟩,⟨(R Z4178 u84 84),(R (R (R Z7253 u28 28) u44 44) u108 108),(R Z4178 u84 84),(R Z4178 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4472,(R Z7510 u52 52),(R u1 Z42 1)⟩,⟨(R u90 Z907 90),(R Z5023 u107 107),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u54 Z1936 54),(R Z5491 u91 91),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z3489,Z6719,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z328 71),(R Z4688 u124 124),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R Z5120 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z5587,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3757,Z6911,Z3757,Z3757⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4835,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5223,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R u57 Z2522 57),(R (R Z5678 u107 107) u124 124),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨(R Z4052 u84 84),(R (R Z7103 u44 44) u108 108),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨(R u7 Z714 7),Z4926,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1752,(R Z5296 u124 124),Z1752,Z1752⟩,⟨(R (R Z2926 u118 118) u128 128),Z5770,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,⟨(R Z4217 u107 107),Z7295,(R Z4217 u107 107),(R Z4217 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4531,Z7577,(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,Z5043,Z976,Z976⟩,⟨(R u7 Z1986 7),Z5521,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3574,Z6767,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z344 7),Z4745,(R (R Z7799 u44 44) u108 108),(R u7 Z344 7)⟩,⟨Z1197,(R Z5141 u84 84),Z1197,Z1197⟩,⟨(R (R Z2316 u46 46) u61 61),Z5611,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3823,Z6938,Z3823,Z3823⟩⟩,⟨⟨Z584,Z4856,Z584,Z584⟩,⟨(R u127 Z1595 127),Z5240,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R (R Z2714 u84 84) u115 115) u124 124),(R Z5703 u124 124),(R (R (R Z2714 u84 84) u115 115) u124 124),(R (R (R Z2714 u84 84) u115 115) u124 124)⟩,⟨Z4092,(R (R Z7154 u44 44) u108 108),Z4092,Z4092⟩⟩,⟨⟨(R u71 Z751 71),(R Z4958 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,(R Z5424 u91 91),Z1773,Z1773⟩,⟨Z3323,(R Z5793 u107 107),Z3323,Z3323⟩,⟨(R Z4325 u91 91),Z7332,(R Z4325 u91 91),(R Z4325 u91 91)⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4578,(R Z7621 u52 52),(R Z191 u84 84)⟩,⟨Z1062,(R Z5065 u84 84),Z1062,Z1062⟩,⟨(R u71 Z2022 71),(R Z5542 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3618,Z6813,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4763 u84 84) u115 115),(R (R (R Z7838 u44 44) u52 52) u108 108),(R u65 Z415 65)⟩,⟨(R Z1229 u84 84),(R (R Z5161 u84 84) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z5630 u124 124),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3862,(R Z6990 u52 52),Z3862,Z3862⟩⟩,⟨⟨Z628,(R Z4881 u124 124),Z628,Z628⟩,⟨(R (R Z1656 u94 94) u128 128),Z5258,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z5725,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,⟨(R Z4136 u84 84),Z7195,(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩,⟨⟨Z795,Z4979,Z795,Z795⟩,⟨Z1850,(R (R Z5445 u91 91) u107 107),Z1850,Z1850⟩,⟨Z3376,(R Z5818 u115 115),Z3376,Z3376⟩,⟨(R Z4356 u91 91),Z7404,(R Z4356 u91 91),(R Z4356 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4432,(R Z7472 u52 52),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R Z5007 u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1914,(R (R Z5471 u91 91) u124 124),Z1914,Z1914⟩,⟨Z3441,(R Z5853 u115 115),Z3441,Z3441⟩⟩,⟨⟨Z296,(R Z4644 u124 124),(R (R Z7708 u44 44) u108 108),Z296⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5105 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2072,Z5568,Z2072,Z2072⟩,⟨Z3710,(R (R Z6880 u44 44) u108 108),Z3710,Z3710⟩⟩,⟨⟨Z488,(R Z4809 u91 91),Z488,Z488⟩,⟨(R u90 Z1432 90),(R (R Z5190 u84 84) u124 124),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5658 u115 115),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z4010,Z7060,Z4010,Z4010⟩⟩,⟨⟨Z680,(R Z4910 u84 84),Z680,Z680⟩,⟨Z1732,(R Z5281 u107 107),Z1732,Z1732⟩,⟨(R u127 Z2860 127),(R Z5750 u124 124),(R u127 Z2860 127),(R u127 Z2860 127)⟩,⟨(R Z4193 u91 91),Z7267,(R Z4193 u91 91),(R Z4193 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4486,Z7532,(R u65 Z64 65)⟩,⟨Z919,(R (R Z5027 u107 107) u124 124),Z919,Z919⟩,⟨(R u110 Z1952 110),(R (R Z5497 u91 91) u124 124),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z3512,Z6732,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4702 u115 115) u124 124),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R Z5127 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5595,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3762,Z6919,Z3762,Z3762⟩⟩,⟨⟨Z548,Z4841,Z548,Z548⟩,⟨Z1558,Z5227,Z1558,Z1558⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5685 u124 124),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨(R Z4064 u91 91),(R (R Z7114 u44 44) u108 108),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩,⟨⟨(R u7 Z722 7),Z4930,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,(R Z5301 u124 124),Z1758,Z1758⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z5775,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩,⟨Z4226,Z7299,Z4226,Z4226⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4539,(R Z7591 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5048 u115 115),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),Z5528,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3589,Z6780,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z364 71),(R Z4749 u124 124),(R Z7810 u52 52),(R u71 Z364 71)⟩,⟨Z1201,(R Z5145 u84 84),Z1201,Z1201⟩,⟨(R u110 Z2325 110),(R Z5615 u124 124),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3830,(R (R Z6955 u44 44) u108 108),Z3830,Z3830⟩⟩,⟨⟨(R Z594 u108 108),Z4862,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5244,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2718 u84 84) u124 124),Z5711,(R (R Z2718 u84 84) u124 124),(R (R Z2718 u84 84) u124 124)⟩,⟨(R Z4102 u115 115),(R Z7165 u52 52),(R Z4102 u115 115),(R Z4102 u115 115)⟩⟩,⟨⟨Z771,(R Z4963 u91 91),Z771,Z771⟩,⟨Z1792,(R (R Z5429 u91 91) u124 124),Z1792,Z1792⟩,⟨Z3335,(R Z5799 u107 107),Z3335,Z3335⟩,⟨(R (R Z4334 u91 91) u107 107),(R Z7341 u52 52),(R (R Z4334 u91 91) u107 107),(R (R Z4334 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4594 u107 107),Z7634,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1072,(R Z5069 u84 84),Z1072,Z1072⟩,⟨Z2041,Z5548,Z2041,Z2041⟩,⟨Z3633,Z6820,Z3633,Z3633⟩⟩,⟨⟨Z440,(R Z4769 u91 91),(R (R (R Z7851 u44 44) u52 52) u108 108),Z440⟩,⟨(R Z1234 u84 84),(R Z5166 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2402,Z5635,Z2402,Z2402⟩,⟨Z3868,(R (R Z7012 u44 44) u108 108),Z3868,Z3868⟩⟩,⟨⟨Z641,(R Z4887 u124 124),Z641,Z641⟩,⟨(R u1 Z1666 1),Z5262,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z5729,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,⟨(R Z4146 u84 84),Z7208,(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩,⟨⟨Z800,Z4983,Z800,Z800⟩,⟨Z1863,(R (R Z5452 u91 91) u124 124),Z1863,Z1863⟩,⟨Z3385,Z5825,Z3385,Z3385⟩,⟨(R (R Z4364 u91 91) u124 124),(R Z7413 u28 28),(R (R Z4364 u91 91) u124 124),(R (R Z4364 u91 91) u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27928 ok27928)
