import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s14650 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 1080980467258097748) (lf 1138821) (lf 1138821)) (lf 7010591510958326464662) (lf 1099008066820014244) (lf 1080989262411497483)) (node (node (lf 2214731785) (lf 7231979437793722482700) (lf 2214731785) (lf 2214731785)) (lf 117111478853827) (lf 1859763) (lf 9150395803058917769260)) (node (node (lf 50031738724379) (lf 891817186803892286) (lf 50031738724379) (lf 50031738724379)) (lf 1495237412451287052) (lf 3522861) (lf 918834384642506806)) (node (lf 96768164659336) (lf 66526963769369) (lf 774704900767711243) (lf 1080981565829988416))) (node (node (node (lf 11074084997) (lf 1117012562812010586) (lf 11074084997) (lf 11074084997)) (lf 12416639157) (lf 66528037642343) (lf 7379517368183718068248)) (node (node (lf 14295670931) (lf 8191210135125922136086) (lf 14295670931) (lf 14295670931)) (lf 118210990497987) (lf 16577781975) (lf 900814491930394668)) (node (node (lf 12684894365) (lf 108858631192646) (lf 12684894365) (lf 12684894365)) (lf 6107603027) (lf 3490121) (lf 963870384271835190)) (node (lf 1351106279510458380) (lf 15101305045) (lf 900818886352863243) (lf 1117024657037197376))) (node (node (node (lf 9740205138888510980100) (lf 6789122469836043321352) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 846779546229620890) (lf 129757540335786) (lf 7822320290746845429784)) (node (node (lf 47832447000599) (lf 855771896036704288) (lf 47832447000599) (lf 47832447000599)) (lf 57729796874311) (lf 2007261) (lf 918833285130879028)) (node (lf 11476967587) (lf 1098999269653364932) (lf 3514795) (lf 102263037624378)) (node (lf 16174686383) (lf 123160269340878) (lf 102263037575179) (lf 8486529204579442917448))) (node (node (node (lf 42334217805837) (lf 74773770731528) (lf 42334217805837) (lf 42334217805837)) (lf 12819284142) (lf 16175186156) (lf 8265123213309972791320)) (node (node (lf 31338296188937) (lf 891803991590617126) (lf 31338296188937) (lf 31338296188937)) (lf 99135754527523827993837576) (lf 3547567) (lf 7896161325630509187124)) (node (lf 8412526040113556504708) (lf 48934106603593) (lf 3539321) (lf 954875276826345536)) (node (lf 1482805) (lf 15369789635) (lf 1117002668079775816) (lf 9150621000632472748108)))) (node (node (node (node (lf 1138823) (lf 9150593984532266614870) (lf 1138823) (lf 1138823)) (lf 9076653869361651826838) (lf 57731273252903) (lf 136347898544139)) (node (node (lf 10805715081) (lf 8781559983183671934988) (lf 10805715081) (lf 10805715081)) (lf 117111747322053) (lf 2007269) (lf 9150404810258172526636)) (node (node (lf 981870491076804746) (lf 104460584615998) (lf 981870491076804746) (lf 981870491076804746)) (lf 1062970472097464460) (lf 3473717) (lf 1008906378532094006)) (node (lf 1400875) (lf 1558297154224209946) (lf 85771235622940) (lf 1026940568519524416))) (node (node (node (lf 13221601413) (lf 1117015861346893920) (lf 13221601413) (lf 13221601413)) (lf 136901614297241) (lf 62129454227529) (lf 837753102030815256)) (node (node (lf 14295441541) (lf 8781541974282720559126) (lf 14295441541) (lf 14295441541)) (lf 127008023060679) (lf 2039929) (lf 981879285223211052)) (node (node (lf 6375858207) (lf 122052099637328) (lf 6375858207) (lf 6375858207)) (lf 14295916739) (lf 3539277) (lf 1026920779055136822)) (node (lf 8707709976289488437388) (lf 14832803997) (lf 1116991672963498036) (lf 9150503904843137646664))) (node (node (node (lf 13490069641) (lf 7231979435594699227144) (lf 13490069641) (lf 13490069641)) (lf 12685107357) (lf 1941709) (lf 9150485864056349065240)) (node (node (lf 819738705199775878) (lf 7305676355290286866468) (lf 819738705199775878) (lf 819738705199775878)) (lf 57729259986953) (lf 134156258083004) (lf 1008905279020466228)) (node (lf 15235080355) (lf 48934106488855) (lf 3457381) (lf 1008908579568877626)) (node (lf 3691421747) (lf 53332690018337) (lf 116553870213131) (lf 8855473093253559795784))) (node (node (node (lf 7527046280383705464964) (lf 6125012663782550487052) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 14161584323) (lf 16175169712) (lf 1026904286380720152)) (node (node (lf 10330573028833030774806) (lf 7305703380186586021930) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 13490503816) (lf 3244303) (lf 981883683269722164)) (node (lf 15503646887) (lf 66526963769431) (lf 702645114081869848) (lf 963886874261880896)) (node (lf 169328549208100) (lf 15504007331) (lf 1008922871206674443) (lf 8412679184486756958292)))) (node (node (node (node (lf 1335443) (lf 1080981566769725526) (lf 1335443) (lf 1335443)) (lf 66524279136309) (lf 1108016365720846502) (lf 774702707247513624)) (node (node (lf 1269907) (lf 6272631657866327261206) (lf 1269907) (lf 1269907)) (lf 8412670172896167502018) (lf 8523800663) (lf 900814488306450476)) (node (node (lf 1279039888305635340) (lf 891820484265033796) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 14966972619) (lf 3408183) (lf 1116992771199598646)) (node (lf 11745452195) (lf 122610245001371) (lf 85770362912779) (lf 119855223881792))) (node (node (node (lf 73735) (lf 9150666049822886068324) (lf 73735) (lf 73735)) (lf 1116994424628740248) (lf 16040960171) (lf 963853888912883736)) (node (node (lf 14295670941) (lf 1071939182068957206) (lf 14295670941) (lf 14295670941)) (lf 8486466157489772093574) (lf 8120901689) (lf 819754092523339828)) (node (lf 123705863938201) (lf 14430134419) (lf 3490133) (lf 954865381221597242)) (node (lf 16040468655) (lf 53332690034775) (lf 100064886784054) (lf 8265105225299742343240))) (node (node (node (lf 221195) (lf 882780299124572168) (lf 221195) (lf 221195)) (lf 851282596235411612) (lf 16175177901) (lf 7896161310237346398232)) (node (node (lf 963870385950048390) (lf 7010591500505180471332) (lf 963870385950048390) (lf 963870385950048390)) (lf 57730333745221) (lf 1040481) (lf 7527172400960118521908)) (node (lf 55528894341157) (lf 103367511405016791359471638) (lf 3482023) (lf 954873077803057216)) (node (lf 12550840499) (lf 15101313244) (lf 123151745286155) (lf 1080973870188331080))) (node (node (node (lf 1187979) (lf 8781343810401557757964) (lf 1187979) (lf 1187979)) (lf 15235342531) (lf 811059) (lf 9150404801462079504412)) (node (node (lf 12416393367) (lf 101162049798200) (lf 12416393367) (lf 12416393367)) (lf 13758980291) (lf 3473693) (lf 7822257256844736544822)) (node (lf 11879637129) (lf 66526426882073) (lf 837753102903230488) (lf 1035944469373550656)) (node (lf 12685058213) (lf 1603338648727339076) (lf 1008926169741606923) (lf 981901275455766612)))) (node (node (node (node (lf 2483101701) (lf 9150612001129799385178) (lf 2483101701) (lf 2483101701)) (lf 35737953542169) (lf 9076870067985174806694) (lf 9150395792063801491480)) (node (node (lf 12147957907) (lf 7010591492808599076886) (lf 12147957907) (lf 12147957907)) (lf 8412670172895966150788) (lf 7986667575) (lf 1035922479140831276)) (node (node (lf 103914654638235) (lf 107759119564868) (lf 103914654638235) (lf 103914654638235)) (lf 16040845519) (lf 3440955) (lf 9150503894947532996662)) (node (lf 26941055131685) (lf 15101305051) (lf 1080958476085461003) (lf 1117018059967332416))) (node (node (node (lf 1368199) (lf 1117024657439916144) (lf 1368199) (lf 1368199)) (lf 105015911211163) (lf 15235375275) (lf 1080947480969347096)) (node (node (lf 954862087519273106) (lf 7010591495007622332442) (lf 954862087519273106) (lf 954862087519273106)) (lf 48933166964805) (lf 136905708437688) (lf 819754096684089396)) (node (lf 123156108116120) (lf 186922882998354) (lf 3359067) (lf 1026922976333267002)) (node (lf 12819226791) (lf 123710025195735) (lf 102258876825611) (lf 9150566955237920948296))) (node (node (node (lf 1269899) (lf 891787498916200456) (lf 1269899) (lf 1269899)) (lf 69823216705591) (lf 16175194287) (lf 8043744270026546003992)) (node (node (lf 48930482233367) (lf 90165859713060) (lf 48930482233367) (lf 48930482233367)) (lf 48933703852041) (lf 991297) (lf 900818889976905780)) (node (lf 15369347237) (lf 1108007568553951382) (lf 3252619) (lf 1035937872303685696)) (node (lf 12282388643) (lf 1859683) (lf 136347495432203) (lf 963882478899740748))) (node (node (node (lf 1695883) (lf 7453250294686092181516) (lf 1695883) (lf 1695883)) (lf 46734412161093) (lf 2023651) (lf 9150539909450900865052)) (node (node (lf 12416393353) (lf 882809987549134910) (lf 12416393353) (lf 12416393353)) (lf 14698504387) (lf 3375405) (lf 8486340043499488362550)) (node (lf 12416491657) (lf 48933972287513) (lf 1008889885857349643) (lf 981902372551442496)) (node (lf 93696104703966975552176150) (lf 1099008066820260036) (lf 119856096591962) (lf 9150611997831264501844))))) (node (node (node (node (node (lf 1204357) (lf 1117009264277127252) (lf 1204357) (lf 1204357)) (lf 9076653869361651925158) (lf 1892455) (lf 1117018061242564708)) (node (node (lf 9731940489) (lf 7453340366678639755276) (lf 9731940489) (lf 9731940489)) (lf 125907571876035) (lf 1728691) (lf 6863008545114027376684)) (node (node (lf 102814874558611) (lf 8781541996272953114686) (lf 102814874558611) (lf 102814874558611)) (lf 1062970472097464516) (lf 3375413) (lf 954863182198341686)) (node (lf 101166211170440) (lf 66526426767385) (lf 810733698323546123) (lf 1117010363385823296))) (node (node (node (lf 13221568645) (lf 1035951068054077536) (lf 13221568645) (lf 13221568645)) (lf 101717107974297) (lf 62129454243913) (lf 9150404799263056248856)) (node (node (lf 12147990681) (lf 882787996242837526) (lf 12147990681) (lf 12147990681)) (lf 127007083520195) (lf 16577781943) (lf 9150539918246993887276)) (node (node (lf 103914654638221) (lf 1071965570348023878) (lf 103914654638221) (lf 103914654638221)) (lf 6107619411) (lf 3440973) (lf 981884782781349942)) (node (lf 1351104630041640972) (lf 15101305037) (lf 963869282075574283) (lf 131949851967552))) (node (node (node (lf 10268778629) (lf 720650713075810312) (lf 10268778629) (lf 10268778629)) (lf 855786745484361882) (lf 130857051963562) (lf 7896107267041817853976)) (node (node (lf 100615582834835) (lf 8191210140623480274976) (lf 100615582834835) (lf 100615582834835)) (lf 44535120453641) (lf 1941725) (lf 954862082686713908)) (node (lf 12013838499) (lf 1761367) (lf 3375461) (lf 7822338323837052616762)) (node (lf 16174686381) (lf 122610177982670) (lf 102263910547514) (lf 8855464086054305038408))) (node (node (node (lf 112711552835717) (lf 6051207673089068548108) (lf 112711552835717) (lf 112711552835717)) (lf 105015844192430) (lf 132507124990128) (lf 981868290106933272)) (node (node (lf 48930482233353) (lf 8191246172719034187814) (lf 48930482233353) (lf 48930482233353)) (lf 13490503876) (lf 3383707) (lf 8412670159695316156468)) (node (lf 1324087979878400006) (lf 66526426882133) (lf 3187075) (lf 963882476215304256)) (node (lf 1387139475112869924) (lf 15369789603) (lf 109960223506504) (lf 1035940072937799756)))) (node (node (node (node (lf 1204363) (lf 1008923972731666518) (lf 1204363) (lf 1204363)) (lf 1515577) (lf 61029808136231) (lf 136348771008632)) (node (node (lf 11879456905) (lf 6789122477532624715798) (lf 11879456905) (lf 11879456905)) (lf 125908377215173) (lf 2007253) (lf 819749698637578284)) (node (node (lf 18143888236557) (lf 999903577189843006) (lf 18143888236557) (lf 18143888236557)) (lf 8707854107422429315212) (lf 3506485) (lf 1026920777310011446)) (node (lf 102815948431523) (lf 1558295504352788506) (lf 1026906483658555403) (lf 1035947767908483136))) (node (node (node (lf 1351813) (lf 8855473108646722584676) (lf 1351813) (lf 1351813)) (lf 12416622745) (lf 66527500738633) (lf 900803493190172696)) (node (node (lf 14295670937) (lf 82469278318614) (lf 14295670937) (lf 14295670937)) (lf 7896134315035445444742) (lf 8121147481) (lf 9150620983040286703660)) (node (node (lf 1318945) (lf 6980042832) (lf 1318945) (lf 1318945)) (lf 14295916691) (lf 3391829) (lf 1035927978309894198)) (node (lf 11879702699) (lf 14832738461) (lf 98964502642699) (lf 9150539933640156676168))) (node (node (node (lf 13490135177) (lf 7305766411889671651336) (lf 13490135177) (lf 13490135177)) (lf 12685058221) (lf 1941677) (lf 900803496814116888)) (node (node (lf 963853893275631750) (lf 7453250307880231714852) (lf 963853893275631750) (lf 963853893275631750)) (lf 48933703852101) (lf 8523735103) (lf 1080962874132135988)) (node (lf 15235113123) (lf 52232641372183) (lf 3506533) (lf 1026922978078392378)) (node (lf 3959857203) (lf 6510338129) (lf 116557561364544) (lf 9150620998433449492552))) (node (node (node (lf 7527046286980976582794) (lf 6272586616372495335436) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 15235326147) (lf 974931) (lf 1080947481909264408)) (node (node (lf 10330573028832560988168) (lf 7010591503803715354666) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 13490487432) (lf 3408153) (lf 1008905281033994292)) (node (lf 8486322024707295297670) (lf 53332287348761) (lf 774702701744422923) (lf 981901273039798336)) (node (lf 12685058227) (lf 1859779) (lf 1117009265149542484) (lf 9150548947436481200212)))) (node (node (node (node (lf 1597587) (lf 1117010363788755030) (lf 1597587) (lf 1597587)) (lf 35737953558553) (lf 1071983720075411622) (lf 6715425574329711493144)) (node (node (lf 1466515) (lf 6493992586751244533782) (lf 1466515) (lf 1466515)) (lf 7822338331541218279556) (lf 8523800631) (lf 954857684640202796)) (node (node (lf 156132597514252) (lf 891820485338775620) (lf 156132597514252) (lf 156132597514252)) (lf 16040714443) (lf 3424567) (lf 100064014368822)) (node (lf 12550791339) (lf 999920078253867210) (lf 810742494416699403) (lf 1080987063388209216))) (node (node (node (lf 319495) (lf 1117018060370149476) (lf 319495) (lf 319495)) (lf 1414164371814629418) (lf 15906463915) (lf 981868287690801176)) (node (node (lf 14295670917) (lf 6272631660065350516762) (lf 14295670917) (lf 14295670917)) (lf 8486466157489704943750) (lf 13872496543862660726840) (lf 7527091336166825705524)) (node (lf 123705863938193) (lf 14698569923) (lf 3539285) (lf 963872580610555962)) (node (lf 11745452199) (lf 69825498701915) (lf 1026920777309929483) (lf 9150548940839411433544))) (node (node (node (lf 352267) (lf 882780299661443080) (lf 352267) (lf 352267)) (lf 35738356244535) (lf 15906480301) (lf 8265096191712208519192)) (node (node (lf 1253401) (lf 7453340379872779288612) (lf 1253401) (lf 1253401)) (lf 48933166948361) (lf 1040449) (lf 7822320306140008218676)) (node (lf 12148056227) (lf 122609976631495) (lf 3359091) (lf 963880277192015936)) (node (lf 12148170915) (lf 123709958095008) (lf 125351036977163) (lf 1117002667207360584))) (node (node (node (lf 1433745) (lf 7231862344203410636812) (lf 1433745) (lf 1433745)) (lf 14161633475) (lf 679987) (lf 1116978477548437532)) (node (node (lf 101715631349911) (lf 7305793463174249873470) (lf 101715631349911) (lf 101715631349911)) (lf 14698520779) (lf 3490077) (lf 7896044233139708969014)) (node (lf 12416508041) (lf 66526963769429) (lf 83567178874891) (lf 1080980466318344256)) (node (lf 9002857885867424759972) (lf 1603338648727339044) (lf 1080983764853276683) (lf 9150593983432754987092)))) (node (node (node (node (lf 4630585349) (lf 1026940570264436826) (lf 4630585349) (lf 4630585349)) (lf 66524816023605) (lf 62129454243941) (lf 810731504266543128)) (node (node (lf 14295441555) (lf 828744800714293270) (lf 14295441555) (lf 14295441555)) (lf 8412670172896167501956) (lf 16712130791) (lf 1116987273641459756)) (node (node (lf 12684861595) (lf 108857557385286) (lf 12684861595) (lf 12684861595)) (lf 44535388905489) (lf 3506491) (lf 918834387998048310)) (node (lf 26941055131661) (lf 14832853205) (lf 1116987274916986924) (lf 125352782102592))) (node (node (node (lf 1630343) (lf 5903633718300100444168) (lf 1630343) (lf 1630343)) (lf 855787295844221098) (lf 130857723248842) (lf 1116976278525181976)) (node (node (lf 954862087250788484) (lf 7010591498306157215776) (lf 954862087250788484) (lf 954862087250788484)) (lf 57729259987013) (lf 136905708437688) (lf 837768491032854580)) (node (lf 123156108116112) (lf 186922681647172) (lf 3473755) (lf 1035930175722225722)) (node (lf 16040583343) (lf 123710025162959) (lf 102263910039610) (lf 981894678385999944))) (node (node (node (lf 1400971) (lf 891787499989942280) (lf 1400971) (lf 1400971)) (lf 105015844192430) (lf 132507192058063) (lf 8265105198911463276568)) (node (node (lf 31337759301641) (lf 7305766428382346068006) (lf 31337759301641) (lf 31337759301641)) (lf 57729796874249) (lf 925793) (lf 7822338320538517733428)) (node (lf 12148056197) (lf 1108003719927611542) (lf 3408249) (lf 1080973869248479296)) (node (lf 12282388627) (lf 6913040483) (lf 136348770959424) (lf 9150566957436944203852))) (node (node (node (lf 1695879) (lf 8191120057635816423436) (lf 1695879) (lf 1695879)) (lf 55530505183301) (lf 2023635) (lf 954848891365916700)) (node (node (lf 101715631349897) (lf 891817185193279550) (lf 101715631349897) (lf 101715631349897)) (lf 8043708269824413548682) (lf 3440941) (lf 9150422830154240180278)) (node (lf 12416589961) (lf 66526426865689) (lf 1026904284635267083) (lf 1008923970718318656)) (node (lf 101717107957911) (lf 1099008066820260004) (lf 1026943867054456843) (lf 1026937271729553492))))) (node (node (node (node (node (lf 1335429) (lf 9150566962934502342742) (lf 1335429) (lf 1335429)) (lf 9076653869361651925142) (lf 61029942616135) (lf 126452293746699)) (node (node (lf 10805715085) (lf 7305793435686459179020) (lf 10805715085) (lf 10805715085)) (lf 117111747289283) (lf 1108019663920054450) (lf 819749694476828716)) (node (node (lf 120409073885339) (lf 104459510874174) (lf 120409073885339) (lf 120409073885339)) (lf 990904631520952460) (lf 3391797) (lf 963870381587300406)) (node (lf 101166882275464) (lf 1794139) (lf 819740897712504843) (lf 117656200593472))) (node (node (node (lf 1155205) (lf 9150666047623862812768) (lf 1155205) (lf 1155205)) (lf 12416639129) (lf 66527500755017) (lf 819738703521300504)) (node (node (lf 14295474329) (lf 891795195497594902) (lf 14295474329) (lf 14295474329)) (lf 118211393167559) (lf 16577650871) (lf 954857687458938924)) (node (node (lf 121506840682637) (lf 999907975907491910) (lf 121506840682637) (lf 121506840682637)) (lf 14430150867) (lf 3457357) (lf 1008906380545622070)) (node (lf 1351106279510409228) (lf 15101304989) (lf 1026919677798285323) (lf 136347898544192))) (node (node (node (lf 13490004101) (lf 738665111585325064) (lf 13490004101) (lf 13490004101)) (lf 12685107381) (lf 1974509) (lf 8265042148516679974936)) (node (node (lf 118209782161559) (lf 999887084515426336) (lf 118209782161559) (lf 118209782161559)) (lf 57730333745223) (lf 1941693) (lf 963869282075672628)) (node (lf 11476983971) (lf 52232775721031) (lf 3391845) (lf 954865384040333370)) (node (lf 16174686353) (lf 1843297) (lf 109960223064128) (lf 9150611991234194735176))) (node (node (node (lf 6346382602072256233604) (lf 6272568601973985820684) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 13356277955) (lf 132507124990128) (lf 9150593950447406153752)) (node (node (lf 48932092911641) (lf 999890383721447462) (lf 48932092911641) (lf 48932092911641)) (lf 110514207752328) (lf 3178761) (lf 9150539922645040398388)) (node (lf 12282290339) (lf 48934106603545) (lf 3416479) (lf 1117004865827602496)) (node (lf 169328549208114) (lf 1892579) (lf 1080976068271767563) (lf 1117004866230616140)))) (node (node (node (node (lf 1335435) (lf 1026938371241181270) (lf 1335435) (lf 1335435)) (lf 35737953558581) (lf 108203214755541699262988326) (lf 6715389545532692463640)) (node (node (lf 11879587985) (lf 720658409657204758) (lf 11879587985) (lf 11879587985)) (lf 117111478853765) (lf 2007221) (lf 837764092986343468)) (node (node (lf 1279039888305635340) (lf 1071961172301643838) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 1062970472097415308) (lf 3522869) (lf 1035927976698970166)) (node (lf 11611234467) (lf 12765570287405265141786) (lf 1080949679992307723) (lf 1080983764853276736))) (node (node (node (lf 1613957) (lf 9150621013826612281444) (lf 1613957) (lf 1613957)) (lf 16711622837) (lf 66528037642313) (lf 918817891968090136)) (node (node (lf 12147990661) (lf 999881586957287446) (lf 12147990661) (lf 12147990661)) (lf 8486430125394151096454) (lf 8121147449) (lf 1035922480751755308)) (node (node (lf 35736342732825) (lf 122052770775128) (lf 35736342732825) (lf 35736342732825)) (lf 14698602707) (lf 3424597) (lf 1080963974583681078)) (node (lf 11879702695) (lf 8265136760400524181660) (lf 98965375664180) (lf 954873080621727816))) (node (node (node (lf 7379382255801213173892) (lf 855758701360300040) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12685058205) (lf 16175177957) (lf 9150503878454858579992)) (node (node (lf 7896026202252887867526) (lf 8191120070829955956772) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 57729796874309) (lf 1040505) (lf 1116991671687970868)) (node (lf 8338730055520019054755) (lf 103367511432038939215151174) (lf 3539301) (lf 1035930177333149754)) (node (lf 3959873587) (lf 53332689952801) (lf 117653516058635) (lf 1035937873914544200))) (node (node (node (lf 7527046286980775231620) (lf 7305604284502109274124) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 13624729795) (lf 974899) (lf 1116976278928293912)) (node (node (lf 10805780631) (lf 855785090176237624) (lf 10805780631) (lf 10805780631)) (lf 1663051) (lf 3375389) (lf 1080962875072053300)) (node (lf 11879637157) (lf 66526426882121) (lf 819738698689216523) (lf 1008922871206674496)) (node (lf 12148170917) (lf 1859747) (lf 116556688949259) (lf 963886876946251860)))) (node (node (node (node (lf 1597603) (lf 9150593986731289870426) (lf 1597603) (lf 1597603)) (lf 66524816023607) (lf 1108012517094375590) (lf 810731500105793560)) (node (node (lf 10403111059) (lf 7305658333195195957270) (lf 10403111059) (lf 10403111059)) (lf 8412634141899923931268) (lf 7986798679) (lf 963864884029161516)) (node (node (lf 156132798865420) (lf 107758045757508) (lf 156132798865420) (lf 156132798865420)) (lf 14966972615) (lf 3522871) (lf 900819989488533558)) (node (lf 12550758563) (lf 999920078253867162) (lf 819749693805658123) (lf 1117015860944044096))) (node (node (node (lf 1122439) (lf 9150666050922397696102) (lf 1122439) (lf 1122439)) (lf 1414164371814629402) (lf 16040878251) (lf 1026904284635594776)) (node (node (lf 810733705035399300) (lf 7453223280784909303834) (lf 810733705035399300) (lf 810733705035399300)) (lf 1646665) (lf 16712122612) (lf 7822239241346715402292)) (node (lf 123705863905425) (lf 14698569875) (lf 3359063) (lf 981886979388473402)) (node (lf 12819226795) (lf 69825498701911) (lf 1080963973643681803) (lf 963880279876485192))) (node (node (node (lf 614411) (lf 882780300735184904) (lf 614411) (lf 614411)) (lf 69823350956091) (lf 16175194343) (lf 9150539907251877609496)) (node (node (lf 18143619768329) (lf 891802892078989348) (lf 18143619768329) (lf 18143619768329)) (lf 57729259970569) (lf 991345) (lf 8412616116499787612212)) (node (lf 15369281699) (lf 1108007568553951430) (lf 3424627) (lf 981894675969933376)) (node (lf 12148170899) (lf 15101313184) (lf 126450682822667) (lf 8486457149184428113996))) (node (node (node (lf 1695889) (lf 7305649320498383061004) (lf 1695889) (lf 1695889)) (lf 15235375299) (lf 1666396739890462770) (lf 85770363207708)) (node (node (lf 10805780617) (lf 882809985938522174) (lf 10805780617) (lf 10805780617)) (lf 13893198019) (lf 3522845) (lf 8264979114614571089974)) (node (lf 12416589989) (lf 53332287332377) (lf 83572212367384) (lf 1117009263874179136)) (node (lf 1499191) (lf 1603336999258325028) (lf 1117012563684425818) (lf 1008922873220038740)))) (node (node (node (node (lf 9463472261) (lf 1035947769519194202) (lf 9463472261) (lf 9463472261)) (lf 66524279119897) (lf 66527500755045) (lf 6863008534118911098904)) (node (node (lf 12147990675) (lf 7305766419586253045782) (lf 12147990675) (lf 12147990675)) (lf 56630687899719) (lf 16712130775) (lf 94566456229932)) (node (node (lf 14832345243) (lf 108858631127110) (lf 14832345243) (lf 14832345243)) (lf 1728595) (lf 3522875) (lf 9150539923744552026166)) (node (lf 24741897609229) (lf 14832853197) (lf 819754091852234763) (lf 1117019159478976576))) (node (node (node (lf 1122313) (lf 6789077433839769534472) (lf 1122313) (lf 1122313)) (lf 855787295844221082) (lf 130857723248810) (lf 83571339952152)) (node (node (lf 954862087519223940) (lf 828750298272432160) (lf 954862087519223940) (lf 954862087519223940)) (lf 40136939708425) (lf 16712106168) (lf 837768495193604148)) (node (lf 123156108083344) (lf 186922882998340) (lf 3490139) (lf 1080966172667019322)) (node (lf 1450033) (lf 123160269373654) (lf 1080966172666970123) (lf 9150593976835685220424))) (node (node (node (lf 1663115) (lf 74772696924168) (lf 1663115) (lf 1663115)) (lf 12819316918) (lf 1080995317645164718) (lf 9150548914451132366872)) (node (node (lf 48929945346057) (lf 855775195645329446) (lf 48929945346057) (lf 48929945346057)) (lf 57730333745161) (lf 925761) (lf 8412634130898297126964)) (node (lf 15369412773) (lf 1108007568553853078) (lf 3424633) (lf 1117002666804314176)) (node (lf 12550824099) (lf 15504023779) (lf 8456241163) (lf 8486529206778466173004))) (node (node (node (lf 1695919) (lf 7305703363693911605260) (lf 1695919) (lf 1695919)) (lf 55531042054213) (lf 2023603) (lf 9150620974244193681436)) (node (node (lf 828750302635278472) (lf 891817185730150462) (lf 828750302635278472) (lf 828750302635278472)) (lf 1679437) (lf 3457325) (lf 837769594705231926)) (node (lf 828759099600830600) (lf 66526963769417) (lf 1080947480969019403) (lf 1026938369496236096)) (node (lf 100617327796375) (lf 1099004218327990436) (lf 1117015862219309152) (lf 9150621005030519259220))))) (node (node (node (node (node (lf 1597573) (lf 981902374967394390) (lf 1597573) (lf 1597573)) (lf 9076626847213796245654) (lf 61029942616103) (lf 131949851967499)) (node (node (lf 11879456909) (lf 882782498684698636) (lf 11879456909) (lf 11879456909)) (lf 125908377182403) (lf 2040053) (lf 7896026213243641315372)) (node (node (lf 837755303000948874) (lf 999903577189777470) (lf 837755303000948874) (lf 837755303000948874)) (lf 1062962225558880396) (lf 3424565) (lf 981884780365217846)) (node (lf 101166882259080) (lf 1558297154224275530) (lf 85766202163211) (lf 1008926169741606976))) (node (node (node (lf 11074117765) (lf 1080987064327864416) (lf 11074117765) (lf 11074117765)) (lf 16711622839) (lf 66528037642341) (lf 837753097870065688)) (node (node (lf 12147957893) (lf 891795196571336726) (lf 12147957893) (lf 12147957893)) (lf 127007486189767) (lf 1117028512710705334) (lf 963864886713696300)) (node (node (lf 8117414157133615939724) (lf 8781650087062056714310) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 14698586323) (lf 3490125) (lf 9150611981338590085174)) (node (lf 8707709976289488486564) (lf 14832804045) (lf 1080962874132037643) (lf 8486421118188385828936))) (node (node (node (lf 10268844169) (lf 828737104132898824) (lf 10268844169) (lf 10268844169)) (lf 12685107373) (lf 1941733) (lf 8412616101106624823320)) (node (node (lf 118209782145171) (lf 87967910264864) (lf 118209782145171) (lf 118209782145171)) (lf 48933166964745) (lf 1810621) (lf 981883680853590068)) (node (lf 12013854883) (lf 52232775720983) (lf 3424613) (lf 963872583295090746)) (node (lf 1080961229026328720) (lf 53332690018385) (lf 112155286831115) (lf 1026930674659786824))) (node (node (node (lf 7526974222789667537028) (lf 6493929530858903093260) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 13624713411) (lf 16175186096) (lf 1008889887871205400)) (node (node (lf 48932092846089) (lf 8781650069469870669862) (lf 48932092846089) (lf 48932092846089)) (lf 110514207752328) (lf 3227913) (lf 954862085505450036)) (node (lf 12282355879) (lf 53332287348809) (lf 3383707) (lf 112158642372672)) (node (lf 169328347856932) (lf 15504007363) (lf 1117004867103031372) (lf 8265105231896812109908)))) (node (node (node (node (lf 1597579) (lf 1035945570495938646) (lf 1597579) (lf 1597579)) (lf 31339772813337) (lf 1108016365720846534) (lf 774702703086764056)) (node (node (lf 1237139) (lf 720658410730946582) (lf 1237139) (lf 1237139)) (lf 125907571875973) (lf 8121147447) (lf 837764097147093036)) (node (node (lf 156132798865434) (lf 891820483728162884) (lf 156132798865434) (lf 156132798865434)) (lf 13893198023) (lf 3359031) (lf 1080963973643763766)) (node (lf 12550774955) (lf 122610379350171) (lf 1116978478823964700) (lf 1117012562409111616))) (node (node (node (lf 13221798021) (lf 1035953267077333092) (lf 13221798021) (lf 13221798021)) (lf 16711622809) (lf 16040960227) (lf 954846689523925016)) (node (node (lf 14295474309) (lf 82470352125974) (lf 14295474309) (lf 14295474309)) (lf 8486466154191170060422) (lf 8121032761) (lf 1116987274044571692)) (node (node (lf 53330676293657) (lf 1071978764487688286) (lf 53330676293657) (lf 53330676293657)) (lf 14430134467) (lf 3473749) (lf 1116992771602710582)) (node (lf 12819243183) (lf 1826911) (lf 100059853537291) (lf 8043744296414825070664))) (node (node (node (lf 106507) (lf 855758701897170952) (lf 106507) (lf 106507)) (lf 12684992669) (lf 16175177933) (lf 918817895323631640)) (node (node (lf 963870386017198214) (lf 7305703376888051138596) (lf 963870386017198214) (lf 963870386017198214)) (lf 44535120437257) (lf 1040497) (lf 98964502741044)) (node (lf 1351717) (lf 103367511432038939215151126) (lf 3359079) (lf 1116994970625966138)) (node (lf 12282405043) (lf 53332287299617) (lf 119852807749643) (lf 9150666034429723279432))) (node (node (node (lf 9961593097067841011718) (lf 7453178237092054122508) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 14161600707) (lf 811091) (lf 6715425576528734748700)) (node (node (lf 10268893321) (lf 8191210153817619808312) (lf 10268893321) (lf 10268893321)) (lf 13893214411) (lf 3440925) (lf 1116991672091082804)) (node (lf 11208532105) (lf 48934106505241) (lf 819738704393715736) (lf 1026937269984591936)) (node (lf 12685090997) (lf 1876069) (lf 117656200593419) (lf 9150566961834990714964)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008926171754922074) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 66524279136281) (lf 1108016365720617126) (lf 7527082313574408159256)) (node (node (lf 14161207443) (lf 6494019608349008805910) (lf 14161207443) (lf 14161207443)) (lf 8412670170696942895236) (lf 7986798647) (lf 981879282807078956)) (node (node (lf 10805813403) (lf 107759119499332) (lf 10805813403) (lf 10805813403)) (lf 16040714439) (lf 3359035) (lf 7822338321638029361206)) (node (lf 6862972516324592599178) (lf 990912328639266970) (lf 1008900880973791243) (lf 123153758814272))) (node (node (node (lf 1237127) (lf 1117019159881777254) (lf 1237127) (lf 1237127)) (lf 1414162721943142426) (lf 16040681643) (lf 1035911484024553496)) (node (node (lf 954848893111255172) (lf 7453250302382673575962) (lf 954848893111255172) (lf 954848893111255172)) (lf 44535120453701) (lf 136905708437688) (lf 9150404814656219037748)) (node (lf 88521156264080) (lf 1531272257522516036) (lf 3408215) (lf 1008908577555349562)) (node (lf 16040452267) (lf 69825364451415) (lf 1116992772475125814) (lf 8265123239698251857992))) (node (node (node (lf 1155211) (lf 891787498379329544) (lf 1155211) (lf 1155211)) (lf 69823350956087) (lf 16175194319) (lf 954846692342661144)) (node (node (lf 31338296188951) (lf 8781559996377811468324) (lf 31338296188951) (lf 31338296188951)) (lf 57730333810761) (lf 991329) (lf 9150485879449511854132)) (node (lf 12148121765) (lf 999917328870719638) (lf 3506547) (lf 1026930672914726976)) (node (lf 12550856883) (lf 15101296800) (lf 131948912050187) (lf 9150539935839179931724))) (node (node (node (lf 1433739) (lf 7305676342096147333132) (lf 1433739) (lf 1433739)) (lf 1613893) (lf 2007267) (lf 9150485866255372320796)) (node (node (lf 12416458905) (lf 882809986475393086) (lf 12416458905) (lf 12416458905)) (lf 14698537163) (lf 3162407) (lf 8412553067204515938358)) (node (lf 11879620745) (lf 66526426865737) (lf 981868290979348504) (lf 116556688949312)) (node (lf 93696104730989123407855638) (lf 1603338648727093284) (lf 119855223881739) (lf 8486529211176512684116)))) (node (node (node (node (lf 1122437) (lf 1080983765792981082) (lf 1122437) (lf 1122437)) (lf 66524816023577) (lf 57731273498697) (lf 819738699360550936)) (node (node (lf 14295474323) (lf 855766398478565398) (lf 14295474323) (lf 14295474323)) (lf 56630687948871) (lf 16712130743) (lf 9150485875051465343020)) (node (node (lf 10805813389) (lf 999907975236354118) (lf 10805813389) (lf 10805813389)) (lf 5839167571) (lf 3547567) (lf 954863185017077814)) (node (lf 26941055082509) (lf 14832853149) (lf 98960341893131) (lf 126452293746752))) (node (node (node (lf 9739988966106397196292) (lf 675614716802023432) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 855787295844155546) (lf 130857723052202) (lf 7527172385566955733016)) (node (node (lf 954862087519273092) (lf 855771895499833376) (lf 954862087519273092) (lf 954862087519273092)) (lf 48933703852103) (lf 2007277) (lf 900818886352961588)) (node (lf 2617548835) (lf 14295916741) (lf 3539291) (lf 1116994970222854202)) (node (lf 62126769446957) (lf 123160269373646) (lf 1116994971498381370) (lf 1008916276150272072))) (node (node (node (lf 1155085) (lf 74773770665992) (lf 1155085) (lf 1155085)) (lf 12819316910) (lf 132507192107185) (lf 963853891597418520)) (node (node (lf 48932092846103) (lf 8781505954281794551846) (lf 48932092846103) (lf 48932092846103)) (lf 99135754527527676485877828) (lf 794689) (lf 9150503893848021368884)) (node (lf 15369281669) (lf 53332287348821) (lf 3449251) (lf 109959619084352)) (node (lf 12550824083) (lf 1876195) (lf 9329164352) (lf 9150611993433217990732))) (node (node (node (lf 927837190414745734) (lf 7010591487311040937996) (lf 927837190414745734) (lf 927837190414745734)) (lf 55531042086981) (lf 1859795) (lf 1116978477951549468)) (node (node (lf 1269787) (lf 8191246185913173721150) (lf 1269787) (lf 1269787)) (lf 1495239061920104460) (lf 3506477) (lf 900819985864589366)) (node (lf 101166882275492) (lf 53332287234073) (lf 1116976279800709144) (lf 1035945568885194816)) (node (lf 135801968320663) (lf 9003074083391570215076) (lf 123153758814219) (lf 1035944470984310868))))))
set_option maxRecDepth 524288 in
private def p14650 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14b419d496b800625c24a2c9b50a9923ae03c807700ba016c23c849b10fd16ee1d185ba88eb11d4468c531066d21fe2208443088a1172231c45508c516ee22785ba8c070fcc2fec5490a11170e0e481e48b7f12844b545bb80ba015c18440d180ba01641cd80d08b6f12644ac4339863e0d9419c45b1867216260f285638a1a14ca2b0c0570016000402c894481a30c9c1cb40c98192002c4bc80d101e204a4270c5db09a6182a131c54907e1042e2708560819301dc131800b0ac625e407880c9021613642d8410b821613642c4410b8216096a064c0c90acf136412dc4cd0bbd0326005897901e216ec068807701921314127824d04b6017402b800100b604a42db85db0b3616a4129820d11d621fc0ce856711a10326005897901a216ec2df80c9026204a42ed84df0bf916fe005897901a2029402b8059024e028c07883ab073e04a42f385f50b6e17ac2d485bf041a176a2dfc32100ba016c4b1850b0a620cec13f897f0c0516ee005897901a203c42df84d90b7516fe2df8129893a12da085c057042a170c094887f021622ea2e1c059117204a612982570b8501be094806e93b30c5c15849d78282065a010c02100991f2626684d90f3d1f0e21584270f9110862108425083a1f0a454c1811152133c26987a0915320e426e87a48303135426684d90f4503ce0798180914f229c45484071129228e16c82cf11452756224843c93a70f9c251848493a30c5415849bb861e26ea4e7c3db07e527361d084c893970e841a049c9893e12da4e3c32d072902fe0488106817302fc00180b8938b11fc1fc49c3864e14524e0c1b504c126fe1938340937b111426449bb84da0ab24dcc1e708e20fd214dc44d08d10a461488007053526de4aa847902d526d628681e2936714ec292830093630744120452b8a5615141f8846f066d26be13f8300871b0edc1c649ad894a08124d5c4a5018a08124d4c3df0875269e02582ea929f0a2c4a749a587c60f8400b49a3848e1322294c5290a02068a302c15d03e513b628b84ec846f072c11b45d58baa134c30249a186420e2a4cfc39d072d26761f2843a80cf0074033499b812a041a4ccc0f112f1265e196839907720e4a4bfc44712fd25ee1f6897a932b1314230499384e209bc2424991849a07ca4a2c0bb0752049a272c3250681058e4a283d0827f023409b403f827e00fc2728162931f073c0f9498d862a0aca4c5c449088126261ed83f4812702dc05f809303e5261e1928514930b115c03f4983811e03424c0c547052d25fe1ef844092fb11142204233839608ca4a9c0150529252e24384c88acf11041ef83ed02c1157e13282b28aaf154c2814123824601922aac1bb00fd138e27185028aa3099414a412582460494264454784d609a42424209819612941014201840211f4104435786ae0d62020c2d9129500c6018804082c700cc0b144b5890e12d22a0c55f0aa9144e2af85128a3f157c2a3451d8a3e1472286c51f0a19140628f850089eb147c27a453d8a8214f2298c5410a61149e2a085268a43150429044f38a8213ca292c5510a4915262a885488aa7159c2a9454f8ace153a23ac55708e9154e2a98474829312740a444bb80b6254a1fdc48709750bee02e82fa80db015c036406980ae01a20b5c48907f500e601c816a832f016c0cb414580b60512156c03b0559033e01b80ce81a300dc068404d806a0132033c05700cd019602b806480d7015c03540cd806e0332065c03701950fe624483f88803122420043fd89120ff21ffc48907fd0d06245834083e712340f9410980b20422083c059020d0abe01d82ae856300ec15842ab80760aaa4a4c49b12a9251e2468948926309b44a340f3807224c2064c03701e603222b1c03701da158a4bdc3eb002d25e601b80c892ef068c4bac50909fb154427e4973888a11a225ac49d09690ace01d82b292e3004c14c496f8122005a4b6c81709a61e1a4b5c2a906b525a60e0807e92cf023403f496580ea04f201fc031003200fa2b2c1b108c115762af855c8a5715942954963839607924b0c1cb03c513a604184e88ab3136434e44e78ab2139a28bc5670a2d03d600f80f489d3015c00e806480df13a403744f7836a097a272c4e509ed06e60dc8206835f06bc12f4563811e0322272c56309c9257618a83c28a2b122c14483a70681138627085148973257428b4149891612e20a3c147029212124afc0c5040d043e080810e8a0b1594282450f8ace143a4aec5670a05256e190833892b303040fb45558aaa11d2296c4ef0abe14b229cc5390ace13b225bc487096d138e2718539070d255e2b3853892ab121c25a45358ace14d2283c55f0a0d254e0da819692a311e423b84b4929f12241fc84c3068125361b0831f066d24f600180130525050e0a1814104812166136893c90af215c42e82c110b1215e4a5885f058a215a4a5c2d7057e216a07ac035011203d40264949848a07440f9407b80f201ec00b435789420d5c01d830f0559251e01d830f05552516230846903620c6403f494387460c224a0c47908fe0d6225dc49b097524fe04780b6861b0e8c18644bd890e12f249ec05d061e0bea1aec35d08f60d5a49dc48d02ba100249cc3ab049e132249bc3ab099105160a281968a8b15942a2493587461322499c3290656005a498c145036605aa16fc29d05bd) (q (ReplayFast.packedGroup 6 0x77a2b0c05900b608fa1b4c38106d20df432143cf80e204f42b043c987920dc41c187b0879319141b6865a878f0f1c48383cf11850f1e1e483c7117d23064608905079a242a0efc1dd03be005a50cc13d024d188e10d820d0432188a50bc711041e18ea50ac211043a086c30f4a13882a104418b82aa86ab0c941aa4a11822e0422507c451134528362618460937f0e6c4df4a0b89460fa42424a09876e0ecc404482587522092503c3a107a1243e16b82d1058a243a502c39b064e0d04133802d05290f8e1f1815502d5280e106868894030c8429649ff9066134c3cc452b84fe14aa4fec04b05d127ee030811493f31364349876f0ee21c0c0a8841d0392084442049f7841612f22c4c7fb09a61dba19ec589067927d626c8766919b23342a5417582ea11a24f9c1c9092e154a4f8c1c508d127be0e481e293db17f40f445658aca11a24f5c4a3040d27a62c4833892d307144b449e7839208340f149a9839208340a881e2928b09fc0a883db039208344a283f4804f009c03649998732252a4b7c3dd082605b42334559899a15624aec061060125360a880610345249e28681e691af0544465c1c903cd1bb646584d90dd9234e2a5854d0a1a14c40f3847306752336298833c919719fc2698672916f1d9426987e48353061c03381a8916b070c234440f8942103a459c1bb08c9222626f84d10bb9220e08984ed046d209602e89330682099c3d0c09f002d1e5602e834104ce25ba2e2c85b0b891e4e3c984d3099a1e3a3c9c79109b22082219c79309a610ca3c9c77709b2200a26dc4db09ba136426f882489b7136c26b84d50f25136e3d084db0f2921ee1d183d0904f209c43cc4d709b213343cb4827904e134c26f8828904f1e94268879490032004037c4d900dd200637784d30d9912e61d1894a846712e411947f586761f0e298854a8f4702540844355893a0d523b9c50703d10b26198848480830b2402046ed899a19d2375c48711511b2e26984d90e9d1b263648777099e1dca364c4d309ba2002300c6010ca3134c26f87f48c031db426887768be71da426987ec89f317cc26e84df09f117ce2f984d1099e1e4a2f9c7a309b61e5a2f2c78509a21dea1e5c3cb0dd6134c36445bd84fa25322d8c20b096d166610685c28b2f165c26784dd0d9d165e37684d30d95145e0e182fc89f3209c269879289971ddc219c4cd0ee910c6266879a8797137c26886ce873b137c3d1439586d219421c8c6cd00df13343674033806601ba0c7c44b031d0a3e1ce828e871b122c2d84389883a1f0a17fc32307190bf622784688473106c4e741b3888e26a20a2c1b30289050e3e5805100aa013c0298857088a112c22385990c0205440d184f90a2e08dc2de814305fa21e443784310472222417f888285fb050c2228857088e18043e585e5009e0154029844b0b3205440d184f90a2e08dc2de895705fa01441c888b711960e5401383af00da0e2408285f28723050c2228857088e18043e5804f00aa014c225859902a2068c27c8517046e16f40288431032a233446b88b50472234c17fc4cb0c0d050e2228857088e18043e585e5009e0154029844b0b3205440d184ff0a4e0bfc27c895700a210cc0a1886b07960ebc1c883890be50f2e02780530bf621ec1e58596828710cc2228857088e18043e5804f00aa014c225859902a2068c27c8517046e16f44ab84c500a20e541d783890be60e444598143119b009c0b0439580aa013c2f280530b32068c27f852705fe13e428b82370b7a13cc4ab82fd00a217ec2cb88cd072a17cc1e58388919b014402780530b1a01b40888027079a2332492c17b08cd0e5626284c3020a0e542418240846f014402982368bf7130c1e845f1863206dc03f45e982a2068a2cbc5e50986015402780530896111c2cb85fb02a2068c27c84ff12ae149c180827704fe17a41a0805100aa0c74193838b0be1215e26784dd0bb9179642b8449088a179242bc4dd10ad15ae117856a90af11242e347cb888a1f2c2d3482d88f625523e5c4cf0b55048e04281228f830f7c223816a885b0744122823c885300ac05e408d811a0f52211c429084610b441642c98592215a020c2c910be010443042c985922492213c41b0852109c3e544218f8a10843e0435386a62572033c08300cd03be00f808f01de02da13ac327072907fe1f4801683fb11241f582f1087507ee1d2824f124d00de02e803703fe07f40a3848504ea005a0d3c08f03f626620c7c18f034d279601480648fe70d941b583710fe50cde1908336925f14cc28681e890b7216c164892e93c705440f483f78bfa0fda164c2c705920b0c495492f90b600ec492485b807600d442b885b007600d442b8861007600d442b82bf10bd249e22884c8924b249416c82db1241249648d82dd12390f761ee816a882f11fc23c835a8827105c23c841291cf05441fb48e587b60fc2114c49f045212da420c945139d08be11784bc907720ec06f884091c7249447288e3080a239a492c92f124a101c493492f8812102c49749e18a0a07924efc9630a1614c419c4439886e10e420749dd80f60ab24edc317055926d613382fa926f092449b40ed81da032a4b8c02d05d20a5229cc539022114b6030852c8b630c94252848488db127c11384b688d711ac23685b0851f0bcc185428385060a3c00b452d822a) (ReplayFast.packedGroup 6 0x130c2344617862e0aca022c04505d5087e30b821f043a08643b2421f8d82087c36f468f907a1d34129872a8d1b1ca43cd82530e951a0e341870b04b21ce2341c25704aa1bda330c83d04ae095437c46258c4a1a1434682590d391896341868b04a61a3a30ec0e70cc218f2073c61d0c49037606e8843117a036c44640dd90760374073888a87930f2445f47098e12096439b486390c606740cc886690c7218c0cd8892951f29344d6462d87560c0a30bc64d0c2e086c31649c5805e0a6248dc0250179187e133829688231154208461d8c3a187a37ac25504ae1bd23a3c1510d391d1638f874504a61dda390c7470e42094c3c246bf8db2134c35f462b89a618aa475c2cd12350e7e02e805b12f902ee14589c5139502762b388ea801303440048057001e002c000800d016e02ec1cf809c9273114c49c4a8d864627ca475c4e111d6255243fc07900ee017402d887e9363016c02c8245136122d626288b4942f070c228846892ff016c02e897e941b28341e841a5834a285c1fa4a8b81120082544c3b907a12a1e26687848c8711c40f1463b8cda134c31d43cd8c860f3438e820d0ee922ce12f81c111652a16243882692cf134c40946678382059c0c244c1898212fc0b1465f92ce118232cc6590cbe199a04bc48b040e025c1c680ca933f02fc4cf4953800a254a541c02500d90b26164801692cf0c644b34a81864a1294062835a80d30e641d28108803b00740344a61874226760168340931f0f94530489b8442263a423c455133920f63cf873b04b21c32071c27b07e1035606a80e301b2035c42340e381aa20f4072883e81ab038c07080d5113529fe00880b494fb003c14a49b5862226d2460c26b05290f1e00183c6846b073411a43c780260a52127c24f0896252a187c3c7118104f6044813c84db0c3c13682b28d6729f4380821b0d6529f610a82110d8129ee06280fc94f300bc0b0416b889a05741f1893b02d609ac0168a778132005a53ac31105f5274e24689d288230f942084a7388ae10f2538c02f14b5052e0cb814b087509d61cd827494c311145304a6787460f5a0c7c247031d0a3e224828e860f0e6453340ed811e03b2182c30709860c12537c3a107ad29b6016893d016d007e00f804c94d7092c0ab81f294d30fe41f1828294bf092c26449678362259a50cc05900ae28620b1c469038a058a185c05700ba0c2a509c05900ba0e5a164ca4d05911ae635c871304221b3a061c0c3040d188e0b3825e8b53288c266857f0bb608642d44613894605a450940838e5e1e9410686ee80d3020c03443e19002133426c82110e250a4e200816b07c20a4a109c2130c46184a35cc21504361ae2321c6430799290e1d48a429497120423c8204948704841eb4127824e290a504c3210675049e26684d3024e10ca30ec2550c3920560238184900b28244028814917f292c3d24103802e040c11f41d783ae257a3aec4a5117d049e3ae83610f0502761268127013a297a4e9c1cf13a50f4e1dc8a6702320f4a533c3b9138d299626684d90c79298e1248a4694c3115421e4a5f80b2005a209c14508252976226816a943301c450c4a5b80ba296a341c25704aa1a0a520c2530d71104e2098a41126106ae0d58196812b02544bc4a5b84ce005a52cc07d032d295e065820694ab0c541564a4b8e9e094c39742098412080237dc24914690f2637d8a4a86d30da41e44097840e025c24242c9894a0b22529c16b090207ca528c44108b2065a527c09d002d07560e981d5002d29360ec81db002d292e39f82590e2113de27b8202900b0ed44024331894a0cc40ed8484946b13241d2882692bf12944af4a23949628d451186ee949718f43d2821d0d9d28d610d8a348de7095412b86f28cc3094c31446598cb219841db865a8cbf198c1d8865e949300b414980bb039e151a398c73104b21c0a37dc25704aa1bea4a5c3a512951aee22584c88d631ac412c86ba948f0e942644a458cc60de43dd4a43948a290c1bc83610cbd29163f6865706de1eb2521c7b506ca192a335c46d115118e631c84dd09a619aa31cc639099e18f2515c31505d1190e32184a904220f32098c131145529062508410947f0f0c1e94a3d8cbe134c3184a3b85420ba251cc3c307a10fde1fb81e2946f25e41ad4a358d9e087c30d46138952184c10f82170d611b3623d83408d6f099415742138c46184c36682130d6d20d620f88349467156c2594a318f8607ca513c27f144d1d6e3e884d30eb528be34d84d30d5d1f4e3e984d30eb9089e1138128945b04c41eb49b98a5e14cc2a4850d137128ae1d283d6945301d41e14a2784fa1ea22abc4990aae26a2512c4a1090a07fe1f381fe820b041411e4a238f4a086433647c382a6056c00b42a985520b8a197c32f13a50cde3e1833694430dec1b1865a8ac7158c19d4a1f8cc628760e4820f13d1155e0e48556896f08b425b465987660ed432c4a1b82a2068c4ba81e8942f14042a64a158a0a13aa4e0c41f139d26de0a889ee920f11344db817582ea12f2461c075078122fe19784848dcb11f425b423d8482270411e440f8552103a1eec44d07b91ad622684008c8b057c200464384361c0a30cc64904321d72309c6230c26185410a8618879b1b9436182150d6908ee49588c7079a24b20efc1df0475188e50a8623142d08fe11e823f00b6))) (q (ReplayFast.packedGroup 6 0x1b3c3c2863d13be1d020c2c18512f10a9e0e282a700fd26ae1268a46934b0e8418c83d0933f159403f497b926a25ea4c2c1c50fcd08960258225030d0cc624483df0661260630b846092f7133426c879f084a1d7a09dc0750275253e215894e92df136420e896e923f247c218c4d9086125e64fe89a70abe0c5418b8a0c923f136420e891f12df13343cf418f8386063a4b4c3990991253e26687c7084a20ba0a5c14b087d2506193839b127b041c048839690b7216c1034935888a11542304795933a1e520edc0b303b50fa61d383e906820a1404d43e98652026a1f3c3e907ce026a499c08d0d831b041e8492f813a113c43d865f14cd24a624082950fe5247e0c0891b82d2128c20841d784da0b920c2c0c5044a012c53d81351236059c10081d7035e061248dc09d00fe0a9615289fc8aab04d42aa41db8142005a061c1db018524360b281530305242e26183408f63240c3e9432d87720cb221cc4a10871042e08584b2876f0be421d43b3871e0ecc1db87b09207133426c875e8a570e8c2954539839220aa1c5c539071523ae19288ea8c2701d409b40db90c2036c457417f830605fc045804c8be311fc30943a9875228b2135c12d04d500d601a85f0866700d419942c9806a0b22139c03504e5026e01a809a82c700d40b141b9806a06e232fc0350cbd23fe01a8968906b00d441a4147806a051a188c035062107fe01a81fe91d700d451247e7806a1f9a46fc03514e1155601a8554918300d44d241df806a077a260c035098105ae01a816a917f00d453b4283806a0a0a081c035020522f601a8a5a8f4300d43d041d5806a07523e1c0350f8508fe01a823e8f2b00d43ca4825806a209203fc03500fd005e01a8016916b00d449946e3891a1b8a31fc3a5049226f210cc339043224ba310c27f0c7d14ae22987ce892b0c7c24a83db08e90876246824d137908462958a32824708741088620805300a409148b18f56289c3e248a1806a25ea44fc0990f6700d451846498c921eca08bc117026d227601a80571236005c49984ed850a13b244bc035015a293a42dc08f0195178e1bd888a84c709f41ed82628b8b0e644de403b82ba1f0201ac85b007600d42e282e90bc5102648688df0812240a2e2c4d30b890bce17988a0912709dc4df489188a21f3a446c34b116121be179889e88370f6c20d83f08b8b00d42e246e3848a191236ec19504811b4e36986e304f21b72408c2bb11d51d7648c8921056e24aa1c0c91f12520b04496435f809e015443743499362097a164c75d05910cd61c0835e85e70bcc1a5834711f90bce47f8349121509ce02e827305e50cce24283350666005a139c27313a51f76229830c8fab134c40847bd87322a220c6c44b07da063421e45f180b617c23d3c7a70faa09f43ee441787660ec43da4359882e2502196c32d06b119261a183690f7a0dac324430982a220aa043c4690612021c432488b84fe233432a47b386d219743d9837f1011219e1a283471139219618489e50605058e26384c502c5218e4da83d081c7107c1ed80e280c70cac0314847845e18ba421c00114f9210645a84b51151176e0c4898e882f295420b45c580760ba42e2425b84b6176a0dcc077149a06e241ec713099a1c42337c66f043619c20dcc4a503722a3a414c13707ad1fce19289ca80630ad401846df896a1e4a35ec4b5104d1ace52086bc86af0cb41ab839280c7018c05a468d8d661b7c3b2820d0e310d5e19689c713360d5a341c6830d19041e08383968f6f11143d7861708750d3619183b7069902a640288208137026c054801687a70e941e9414988ee05223d7c445108d12061928a6088b724f452441038492040a1dac44514a107660ec8a0a871f1ebc3dd83b50f6d0476048811d071d0a9e226845b054e25ba0a4c47909021fca078c0f102911b96175855f05d116f60e685b684c7098c2de46b989162732131c2630a5d14b613f831f0a59020e35c808285e7029c53b428f85e6267c19a80b7005a0094147465f8cbe11a2276c3a70681017e02f886310c90d6e1ad808f146d07e606081f884d70304414423993da08e2087c101025a094c08784ed0469069e37281f281e30c941a0802d052a004c135826506b603c44bc81a7071920ee2248936888f111c200464382a21514282864307e520d64bd897c9063117c26443f783960fda415c41d1081017e02f88631122067c44b46d5800a004405b46d38daa1b46368827f0da50216016898080d70214035414785421294192848b051a293404d895f028e005a414c20f01d228542e147f393260aba3f5c6f30e09108e402882887130e2421187eb0856109441547eb884620c41f78423106906de00a8197036e07f2322c44f1269184e19283290c2510e62228847131e216421c428394d20f8c4d282830c891f9e22c89848cab09fc1f84223839e088c4d54653839e088c4af43958496055c44d43818fe60e541bd83810fcd0c4602e831100fd0e563f988090fe60dd43f54373812204221afc3730cca19541af865c86e70dcc510865286e70dcc1ca40dd888a06cc460843a81ab035406e47cf891a297a3a5c47908f6253a30ec2f31315109e0488a108843120423c820281cf039c30e825704b2189a1c4c4210712109c3e7473988ba0c4c220438f871e042237cc6c107ad1bde003804c8d83) (q (ReplayFast.packedGroup 6 0x265c17c82b680730f8c01c42d5883e23920a5c9bb02960b3600a81a6859702ac15142c191fe05f2138c26d0c2e005413883b4855b1904310864680d3011403484250ac90a8e00480c9049a131c262804d0a8d098e413804d827e11a2011c023009903961f680e484c31d6c26784dd0ebd04a63418661055a0954131815681cb2284151805b087d002624680090a8e0e944de80c881bf04a406f80e5111d01f603e82608577101c20288da80b3024402c88f3059a23ea048c9010122242215cc0a3143102b605683eb036f06dc16b42538e921e5c12987248547228421a842f00ee0b720d3c3eb0769055e39087eb04b21bcc39940d58576221a036c79d09a620da034c42508561fda004c0c9054601b44d88009113e004c0e8848d047a01a44de408b81aa243c0458917057e244a06ac75d10222454160891081170b2c15c891c80db01b40ab81a700da209c295806d02ae03544544045808a022c3fc406d819212f4036815d0cb901b60648547091a191400480a70a8e02ac06482d500da0cde475897880db01b410bc43113fd01b63d880090a8e02ac14880c9091a26f41cc82d5014e01b412e8217066e10cc13e88f8866f10ac20f804511021f8435580610cf9085e3d886610352095412b821704fa0cdc3c942e780961a3a16ac93501910aee37684d30d3601843b242b787720d5a12bc3c906ee09563a2873104aa095c378418787f622a201cc1870072060a151c009045e209a049c4d30ead022e13c827d0fbd011613d827d0fad002625e808b001201140ae8092852b115c37240938012022c2a388a9008a056c246852d12e6191414c835a808b2734022809284cb11241864129915e0b54478408b8012022c0a9815b0a8e04a411dc049042907b645a8742825312f40f6812900e2085609b8a6e83e70f0c1ea41d388fe21fc45a41a98d06225c1e44129891a076c45a8281054608ec17340d5838611440d4408b83e6074c241800901160e843a180711051022e0f9847d096e209a004c5470012007c07a808b0df2032625e88a881230adc47c405985820aec47a402d89ba134c3e84009897a00240e8894702b602442a3848d07421962004c547005a0004005807100f204dc00480b7074201640948a3e80b300b4038813704ba0024064805901aa15d42b780e70ae215a42bb857f0202085445c402d84ca00b40ae89cd088d00b61328007005a12f416787b0842f0f6c1f880e304fa085c38b82530ec109962a383a1014202cc32d834106a612bc14a864904ca18143098a39025201043d8460594de151a257c4af0c09196e241891e86a70a141a94659937a22a2324ca051281151e25e8826866301f419842ad8cc2107c341414b855a276c4dd807d0295104e4c783e50f5e1154209452d802602da1dac445076a10ea06ec8bd076a0372083c01307360be40834427856229641c740fd884e1e8c07e4197832e1992221c2b305c5108e40987e51066200c296867e85e321fc16442dd87d610fc03d845c85af0bc44c542a385020a84173423b854609c425384848153201421180a90762204a06bc8af11e2231c490823b125a0d2c06b865a85ab035c46342d38fe6151c49442d18fe6099449442cf85a60b5416e82d105ae214215ec64908860af416788fa8c9323d442482c311e50b4e16a864905a60b2c42f464990aa0b6448b42db9156228c41f40ed8cb224b2070c86101c2036c07688c685ab0b6c16a82cd059e218216ac85d05aa24aa221c84b056e21321c7c93108850bee53982fa86cf0d9c32443698c920e3c1de892c86cf0da41b341d580ba0bc40ea444393b2110a332c739087910fe21e843f00ba228232ec44d14a50b6e48c891505b6214a14bc84511b20b0c46a402d805a0a5a06dc0db11e1105e48c8861059e24aa003c013000e02da1d9c1cf0946216a1c7c3b3071e105c3df448986520d021b3c48906fe0d9c32e44898cca0dbc404435389121eca015c1f3005624fa196c4a5018a0cb209fc13f07ad057e145815e8627272c503835305c50c1618988fe80cb0194182418b848e062a120c0750dc9062e0ee818b06e60902460ca1711512246057809f118106b61cc8890807306b401c49ab819e22ba486c48d135509be157826f0681227e0e8889e8ac30884486434d89220d32107c20f0b850d7e028835e81e3127407841df8ac2077a4e6c02d0125271e22886b8812302dc048823c936b151c4bdc02d053122fe50b81808e87242c4e542118422240a10bc27d04f61d0a108c4a909b2133421984310e7a18f43b38377091e085c108434980ee0d22197c1cf094608840b48207091a031c19787c28b7b09642de41d58456075445f491f86521eca485c28103b522fe45f80110f6523ae02589a714760a6244fc22b048a227a44bc41d0cc11bee24686fa8d1f0ba417582a305311986330868e86b705dc1754325864a0d6a3d3c7130f0a1d042de863c815b02b40a98896815b264405681d480cb001c032473d89b21334389456584f21e9a257c2870913074c0ed4401891623aa1fec645104d0cc603a81c6854f136439e418580920baa0afc9cb030a0ca4195815e8507057444d40bb817606020afc15f02aa005a0c2c3fd080211fc48540bb923e00ec48f844d10f225ec234809d050615941538331030a02ec24484af0172298c26c84cd0eee) (ReplayFast.packedGroup 6 0xd9c1c08368816f02ac1d080b6821700241ca889b098a05fc076c16502ce065a06fc23b01bd038614184c5091a116c49d40df8482085200ac015072a013206dc4a914ba22a205bc10b07a1005601d80590302005448d8008814712940e7801702ca22cc1014091899a13640da402182ce097c11140158952060401081ef004200540c0804d00b202440b681d48007000c05b40918042028c00a815b02a6013402c8091014206bc0db40918042028c00a804d095201640c080bb039e12340f88645066a0244478828f005604e41de80df01d9035e222883105ca09b421d40218302111423481810042028c0e280b1042a21e2010c059009a005411581d5014602ec0e78181095203841228253024e095c003802b055e036c545802102ee1be446180d681b70a4448c841701b60ab212bc4a900b2013400a822b03aa03840c084450df5094e02c804d002a08ac0ea8181088a08d62348153088a05dc1ad897b12d6237c1f58295087507560ad8153039e123425282f1040e080c1f580c706921f0a070c181002a054c0ad822d0146013405d8059095225cc0bb835b01c1000e24681cf05e20fac00140e1824e105c478891901c20ab2051c0a3009a00540c08059095207540f7c6e3104d07560ad815302da07c404c81d5036e0ed41a4842082db05b417e40a3809a064c05580a28327088c32981ef0692059c009889f04bd028e00a815b0302016404c822b014626c444f819308ae08d43f341939142111421f843b03260bd403f823591fe2052051c181002a054c0ad822d0146069c11a808b1205028e02680a30456026400a815b02a606042228059087e275c25d820101de199a0d3c61704da069a11ac04b008d08b64b5829911be069a115c015030205b44b9421d932a111445989ad018e02dc000817c823b073c4c8811c8423059c12f89ad13360c1c4134209814202cc45081cf1322251c193810703b605940a68191041100560268059002a073c4c8889b098e060422284a904c5082612f82088197097c065417185ca05c44b94015809a226c2638059039e26444a38181088a029c04c81ef002a021e10888a1036e05940a684c7088a265421b8086842301740388864836f22840db801683df029c0e7848d0446194c1a4816511420b2200ac059128e12340c0804d039e264444d84c7014e02ac04c8101043a00541f6844503de084421d41ef94ea07ba10ec059128e12340c0804d039e264444d84c7014e02ac04c8101088a043c21f821188ae0f0c0f7c3d110f105f64f887e6821f051425d81ab021e0802080c101114205f423d893d05f20bdc00b8165029a064412f820101de0b02080c101073d07ae00b82f91069073621f805b11420edc00b40e5814202cc0e7889b098a03941c641af869221fc065c0cb149504760e78203128e06bc08e41b98f0a0d8c3bb41b58c7a0dec3bb40038006031c4d681b904bd06a60dd81b5087905f6199816509ee053208ec207021f03bc0be410b945220a2080c47f142502b626a82a6812309341d582b901590166110804d8076040402c8009045a0f2426c800900b2040411683c90d06024408e8445121a24d40d48661099a0f6c11580e702161d9c2f1843307420132085c091023a07ac004410182160404048811d039a043c1d2821c821f0024115822d0cda19fc39780590e9e02442468445021e1e4c0f7896883d712340f78644839b134c080410b89b2040608e8091088a24340858009045a19cc3cc80590e7e1c441158091023a111449a879d07b604043c98399088a0132080c1cd0f4a124c08082350a321504190843303de1ae2085c11d00b20244004822b045a082c222890d099a1e6c389848f0cea1d0431e89350f3e10740f58519046a03fc0808793060e1e143d38371021507ae20e8713091e18f42ae851f0a2612cc47287a706f609dc0b5c7f30865058e12986f50e11025622a83e5081d016602c8009048a0244116848d088a28d202cc03b001208b40488445048a0164034c6b9104d01660488059088a00241158007023a1b8c234817b12f60baa02cc091048a123408e89bd088a25a43718009045a058c04a822b03a201a4003805913b605ac0f589ff08661e4c0368a2712b614bc2a488e5083e1f4a0f5c0090456024408e80950dc6240c4a7821082d70d740934163812211142304149898620a2094c3a1139626742a8411d801208b44134095926a0246004822d1151021613f87f50ca901a604a823c80b3047411e40438cda19fc35787a5025a108a01cc149071d002600484c501920a8c021804b00b205741ee803880b3002402182a3015603242a38163000216ec1738336808f09c417240438546032400484c50596151c021815d02d600042dd82928087002412280c90546151c25e87b1098a131c126824b059602142748043008e0adc148812904ba095c02c81eb012201a447982c511ed0ade186861f10c902160648547097a095c02c84a70012131c122824d04960b2c09487b104ba13140f58085057907ae4ec8460810b12340f5808480b3095c00484c7048a093412580c905460b2c2a384bd02521ec412e84c5056e0a440a58058856f16ec533887b026a0eec4cf425780120914064824b082504a63d882550792095c34184cd04fa1cf426c8413091e1d043308129039a0f6c23a83210f26)))) (q (q (ReplayFast.packedGroup 6 0x2b64b3878281571a840a886d881472694232406380060a2428a87dd134e018a037c1d70c5901a60fe89d5032a005a026c04d0205012e02584cd0952000c041404b8006012a02cc90108162372025c181117e012a026c19503bd012e266893500b100fe4a98a78807b00dc21880b310f21334037804d018602dc25684b1006e02ac034820b095222a401e804b12f100f601b80ad0ace136406980bb03ea240c01e84a302d20f9c20a85f1025100f63c2879f07b6038c14e85430a96153c290840d05be0b8418d803d007e281c4e8829680d3082c3f980a300d2177c10d85ac81871364266806f009a12a425880c3094605a420888a88187013405d84a908661e7c1ed888a816f133403784a90006288a053c27f0675028e1688a8080df02cc001804d014602ec25484cd014e122c03784d91152209c1d08a0f0d3a278c056c4a904ee09ec0568902814f013405d84cd09b222fc05340a389b2028a056c9bf0626209a051c8bf099a094405b80ad09521b3c0e580a3017f24d445440ad89ae02b439b84450d7102de02680bb099a029e367869d0eee09fc4f1404d90f20604254800307c2013449a896e809b029c02640b3899a27d2053c935099a063c001805881471e7c184869c80b312a426c873d10021e7c02c869c809b13344fa8a17009902862228462809b111400182510d720274050804d09b21d1a050c4a90d961d0204ec00300dd012e0b4804a813306440a6404b8096060a04bc15100c221ca047c32909d9021e3a5895480d3051c5404025804a227202cc1510a7101360e583f7105609fc49a87fe808717f4473403b937e0c4a01bc3df01b500ae2b185c2804f04d43f340218fae0184351401580d60f5a001c003002a26c412281d1009a0884251816913d6226c0478153065e295c13987af030d00560268221039e000c0b480150942080c1a48003039e1284110816913d6031c197811d0166100200ac0210006013425181cf00b205a4101848d002a029c061811d0692097c3e181ff0376264c20c402181560056026800300b205a41d94003809a11b4454800303de000c00a88a9104e113c48640159152000c246801503e20ff200ac0031152113c0268395039e226c26380150132029c04340159152013444d84c70006209c09f82fc801314dc1a8400794561b92001c0590006001c00440038006093402c848d074a26f400a8008800f11b4413400380b2002404b846d091a000c12280070b8a209a00ac9c91151001e001805900120744003894702a6056c4d8848d05e2228406383eb03b605744bd81d502de0fac1758358800f016401b80070042130c00a800300b2251c0ae82351151008600a80590006251c0a9815b136201a200ac00300b2251c0e88a6b004e05744d88015000e130c01583ad00120084454803b08c2115c2aa81f28077251c21687a301fa05bc100402b800e0e844134021808e0a4409380d50085001e2468003048a1962001c0590012000c01b802b000e073c252809d0422008201bc46d001100ae001802b0732209a015c48d016e123402c8009039e0e5401d8003013a02844da802b113604742628167028a188c102803708fe110413680a2806f023c0e7848d127a121401b80a70195028624680a1016f07c432c40a180b2000c04e8009072a00ec23d893d05f225ec13684790056226c26280a1014608040778182814705c407640a188f206a412f409d80120c9c06880ab020e02843e1820880570164004846d000600ac41380bf060d00ae015809900b200241ca8003014e028c0a988a9088a073422c89d7013a07aa051c02b0132016400480030156029c0e7848d1136131c08088a88057005402c8009072a00ac09380a30522011c0218a8301a9028e01580590012057414184c514da0ffc23c80e08057000c01d864880070164004846d0005001e00481cf000d008600481cf023a081c0f8802a800f00844af400381460164004800703261b5405b815b000502de02c8009000e028c4548193039e087444d40a380b2002400381cf002a02dc23680a109c2028c27284c70f660a8417140a3801202cc05081cf12160a040a987b301ca131405140b780b2002400384a5039e123401d82d3071a028405983eb07da277403d83bf06aa209a034c1ed104d011e02288b0800f0164004846d01ba01a402c8009072a00ec00a848d09c2011c0a9815b03e222a41168007009602644bc88a1075a035c4b9400781ba01640048395007601a402388a902b6054c11681f1039e001c01582eb02de0322023c01500b200241ca84e101ba226c26288a9016e012c0538099044a1584450801703560ed421e8267008d02de45480590012226c2628069072a00ec06e86d5000e043c4bd80b708f204744ca81a702e1037602c800908da01640048015072a00ec03488a9088a052c148808b0fa503262228207040211e425d80b785f60ed204bc059019101a602c8009039e123403480a1015602cc0d788a1012e127c06f882680d3016400481cf091a028405580b3035e228405b844508da025c06e81f100d1025e04b848502ca074a06ec0590012226c2638395007602dc05980ab014206bc450847b021603741a0410b92a60d0205bc0b300b2002405580a1035e22841ca803b039e0054246810b02a6109c0e98485093e0e2405b80a9077a) (q (ReplayFast.packedGroup 6 0x201c01b848102aa026a078c2b507de04343318a4507060dfc1b787f11042205c40383a1129212743f980f1044e0c941e8828514a90436117879282071e4c00186e9096a11b41178807143e1c8a02ac0c3041a1c8a029c4df102d01460cd819f1191013e02784d9009e13342ee404f80a601542b980030b3e046402784ef0a0e083c23685ae809f013c081805102250156117811880a70154029810d0006164a086c05300aa04642b5805300aa040c08c8051009e04b408684ef0a0e083c236859480a704641178053028a014c00181250795014e08c8115026613740a18053045e056a029c04f00a617a44ba89a8828711b4117856c82670454092c103023201440278053025a03b426e8a1b021a13bc283820f024a11b407e85b2824b11b42da4115823211b400187cb0232167411780bd09ba169c07e84b50b4a168c01080c10b420dbc4a485d5083e0452081c103024a16142368118824b040c00185830b0e01542c0804f00a60494099897713cd04ce0df858d02a203f42c54125820601542c085870006160c0278053034213ec283859880ab0494081805100aa013c09985f70b22050c2f689a10a7e13d40894143911204cc2ff81030b2204942fb805100aa013c05a85ef06460e2c0958a6e8267222409984d30ba104ce09980fd09a6215c2eb4133824a050c444816502d2134c0288055009e174c099816682d30464243805100aa013c17f853b0a4a05a435d83a109a6174c4d785c882d3014402a82ff0a7e1474125824709a6167c11b85b882cb112c08c805100aa134c2e384b9048e21040b285cd0a3614f417f41678b9202d42e6414389a6173a092c169024a05a40a185ab035a215c303414382d204940b381690b82091c0f08119028626620b3c16902061644028804f02ce05a411b80030b5505a6444844b0232121c0818051009e134c2c385d10732268c3e785b91106167a0b3c51b09e6044a0b2c5b90b8e174411b852b0b3d040e08181198bb2134c3044103820604620a2c4df0af1046644481188267268413f89b2824b22242ff41198ba2134c2ff4103849e000c0a181031292252c12485d5074a121c028804f00a60f5c1e88133024a0464435835f006a05144388869081621b413683d310b105761eb865f0239040e0a18a67090e252c49b810282b715ec07e857c8027033c00988a4829702f44b1814a816b12d400bc8410d7a271c454400b801a002c00b83cf0169010e02189b68083010435b82ce82b303f44544153901e134c3bf406380c60342010c46908c212f44a4817b000e00820a7c0030461052e31484d30c4d051e50b861109a6183a0a0c62b0c9504fe061866e826b030c34640838186020a08ec0211419045606989aa8127024c3e340d1930e034206ec44d01b903c61d080f0820318bc269865681fb0a6c07e897f130a06ca076c0d301bd038e268871281a3270c06840df93ee032600180ec817b1854269861a80cf19443b6401d80ce07ec00e40a7870a0f0a04bc38506e501ae06181e8808f0f2402586828043000c43d83d1074a008401e8a07126603243f3402180d600841e884c302e90086035814f00fe0f441cc8a0710f60f5401083ef008e200404b85e70fb61f5c190833b0a661434013821f03d1025e4008a0710f601fc01083ef008e01ac0a789b9012e029c23788d307e9025e3d580970a9a14340f481e70186072438e409781c611543fe40219002281c035814f00fe0f441cc887b012e01ac0a783d1074a281c43d83d50256008443d83d100fe01ac0a783a507aa04ac05e87a90cee037c08e81e90a1613cc4fd81590d3d037e2f0802707a902f643d8a0707a20e6403f80df020201ac1d283d504f2179c05e853312b60de4013864c82031fbc3ed82790f71037e1e8839901be1e3c269882081bf281c03583d110f60f540a783a5025602f42998a09004319e406681e90a1613cc08a81590041033606183cc817b053c09584f50a1a07a40f380c3039205640804097808e20643fc8321067614cc28681e903ce030c0e48726811b037c437406b8f820f441d283d50d820234035822f026d01ae1e883a510f60f5436081c300d601fc5038291012e0c5c05e88fe812f022c35a86d70f8a1ea433b869f008e025a03fc87b07a20e640a083d5074a09dc09f8135019a00f42618a070256285c234822f038227f418b807f0b1e179c2f585f51402166a0a0c9a7027d02f6000800b017904fe1e883a509860f5423481c5026d03361e883a507aa1b0404681370d8202341e883a50362281c4fe831700fe0326005842880270ad406486b7055e004c06682da8253000c4004127800a29fa091c3850779047606181230c31043e119896282171ed42698752820f0d141a588ae8207048412841018ce21a244fd871881fb0174226829b060a1182072c8e1068e2252017c02f05160392077c98105c903b6061821281cb0504001816081c305444c440df90ce0bca064c2b1055e01d437b40c38192030c114856709c1032600180c881bb0a2c44883f881370e8404d88b5050e0d02068c3a3140e03441e140db833a23a206bc8cd11c90356269880a8193030c06485a881a3112403a82ef10c9032e13e86da8187030c064c49f0b61031e47f82fc818722a4222817d08c101260248240816f1114537865f140d02ce04780af0f41) (ReplayFast.packedGroup 6 0x4e1cb801280a30e6c00940298052014443b819910f9014602880da812b1ca4269870a81170254050808b114d02862028106812b031445383471245022e0728347080e248201ec03d020901ae171808b0059011600b821680830104016403789be0172014c8c910ea066c4674017915200a441387bd002d00a6413806b005a09dc13e816a802f0114413806b005a02542198017125e028200bc827088a1ae400b87f3002601142a1854d12ae1404286803710f6299c1d7802912860bb41c3847303ce04a201bc827002e04c422286b909020e843f9806b07de04b44318929078e210c1668835048a00dc0c48801129a1bb204ac013008a000c04a88008143270421c806c812b234c504806387ea14cc2388926808b209c035802d07de22a422280930262210400b80c700c610cc0098045012604c450481c3014214bc036854905a901ae4138003115204cc400892f028202d43f98095026209dc03680e10a9a14340f481e7010611cc26983db01c2150c2a689f30a1a01ac41e4141886604b413f88d307ea24d41ed806c826722a450b813101270544094403d807a024a036c03d00d904c601e8a2e815b00f4056412d807a22da022c03d0089049601e860a823f00f439f411d807a1d9208cc03d0d35045601e86ae822700f43d2410d807a20e2085c03d0ddd042601e8672820b00f43404103883e00b201ec18101fa00f2078c3270025013e02788a8807b10c40c08a17007902ee1c98012813b09d4009404b874a11145218010807b00f404e81510ab100f6001804b007a156c28285450176030c25483f308e2078c40040ed86c200b2049c0c30125037609880c881b3234428540d182a207a202ec05d01da18c411780d080bb1e14068805d0f0211b438280030d8a036422780dd0efa13443bd80210a2e00b434a8151136e14242a489c100d103662f2876301b201743c080f1142e1a52078c0d1129203743be80d102a60f6c2368705136e1424281854913e6038418e827704fe272c04240dd81a2241c02e878081b3000c36240d1950e1e0a02ec4cf0f09007602e801c818f01744b440b380ba18fa054c05d03f5018e02e8644809f01744de404780ba24e201bc05d14c5009602e81d880230174264400b801620b428a400f893207e2005c82700c600444e18013006e0a241d38987014a033c00589cb016211241328303063a03240a7811f05da0f5412e83af001e011c45d889911da0364271814a801f0a241d384490616057a005c4db1386261c1de800b001a0294008803701ba02a412e80c90049002e14483a700160c2c059400b815e02c405284c50166003c0054025829e011c477401180ba20ec4e18289104e03444e5808f08a6091c3ee818b065600941d3830b0022076a01bc3a70512112418182ef006e246c3354037811e0a244c384428027031c081878d0f2608bc02e80f1018e1c1c00186c70392004c01b863301da1b7c3bc84d113c21e1c288863f009e1cd2078c46d0f2501a64a48152807709dc13d803b005900de0638069006e08bc3c7406980d2031c31940d384fa00b2034c0130f26031c0698789120e01a2069c003018e1b1c082869701e21e4c4a4878b01da034c0a8823903d21e3428584b50a6204743bc83391452085404241058026285c03440c789a6004a034c4cf09a61e32008c3ed00220654063861d021100161f68011000a0634034825081bf299431d40ab89a6021202ec0ab00b612fc23b805d0881033633484d30c6902ae54284c10dd502a643c80a88127280c34d404f892209644ac402d805a25243d8402d809e00b4066404f8f6225243e6802d8f6200b44838260805b000c04986bf005a133c269875b01560f6c3d8846d045e12d437f814101be042c4f78a1d0a12140c0278549151a0fd44498754815700b4267875b09a61afc0498151142e1a42016c6bf01261d7c0168105142e02aa082c09307b61ec4236822f096a1c540a0810b13ce287428485030f5a152454683f51126004a066c4d30eb1031e0ee86dc818b0d14446409b811a054c02cc0590811024603c83c080b30aec02c404d84920132042c6c9009f180450b80fd01221dd402780ed108d013e07e876f0d26000c361815101221dd4042877107b6172c2368703096a08bc0e489b7092e1da431785090a062a3406085490a1e1dac0fb80e113820e6412a82770ea205744aa84c508fa0414027409180061dbc0428771083a12a434986c3019a190c4fc855b007902164a484ca809f0614414403d895222a44138567016e02ec06184cd09b212a4454882701fa1e6c3bb804f096602440dc8377018a0cb4481809b02620c8401e87c907b612a445484d90eee03f43cd8567010a1d9c15280c6807b03f42df892f055209a44e2803c809f136406184cd0eee12a4255800308d62002019c04f0065032e368827b0195040e267801281e3004c268896c80ab054430189e680a7054410c40138f22014c01b882100261eec07880871036000c374879100aa026c3918949103a255423d89cb0b8609dc28485490836038440f8a170d5103c608187f0813700dc23688208027004c04d803789521e4a009c793096a25242368807103a0a7433180370e4603040094037806e198c1c1836f104212d44034037806e026e1178820806f03c440d85f906ee0df41b687f1102e))) (q (q (ReplayFast.packedGroup 6 0x134402380e1004e189405d85090a92106c50b839c806f01440aa803700450046011825d061e012c00f8005007a01c401183c502aa055c1d880f1013a014c1a0879504ee005c02c80b102360384008862508a213e202cc003024d012e011825d061e016412e802302aa260c187815706d62314456812f0182038a00fc023078a0554033805b0096260c02080c5017e032400f807300ea230c4b9845d0115008e011816314de008c034816280b3005c073402380b201a4011405994de008e0aa802301aa0172005c00b00b1008e028802300d300f41d083d1010601ac016c00b0151008e028825d007a055404780690016012c046802d1186030c0114069800a00f40aa834101e2024c09180770119014612e815514de13e4028803d00d2019c02c828108f2260c046826d0f6d01a601e81550096260c046405189f209740aa8123118603c4028803d0682020c2228069005a03140114069807a11a405f805680b3019c00286cc801b11842fd800d00ad00fe0aa805c802700e4079400b8502055401e80af00160acc4c68a0712c9002e14080af067e0014146828b04ee002c05b80bf0192022401c8003022e004c01f8121013e0164503813c80b3055404d80a700d2019c008823f063201ec23e8467029a0624225803d010e038402c80990e76134c3a640e18cc21a0c0528046813303842cb4087807a189402c80868027001404e8013062204dc0348067104a11f404c40a5814a041a021c0a50085003e052800e81c30294087402b814a00aa06fc0a50679037605285b681b702944f040d1814a27a2006c9250019032e05280e8819305cc00640c581f20032061c0fb001902fe0bd800c817702940f240b782f20032057c0f7001902b605280ea801702a4005828100e225c2054c155007a03d4020403f82aa04e401f8a06814b082c00640a3848e08f204dc07d014d024e4b280a50275023e0aa898281170974045402d8126023c062802d1095024e42688fb01b62412023c0470d661b3a047c84f01ca23f2045c09b0cc2055c04588e2810f1a6426986ac81070c5403bc00502aa0acc2af84888043133c387400180420002038c087000101b6416800080d32544000406792aa0002031c49f0001018624e800080b7126c0004057800212d4003404f800212d4034404b800a055435b826e808f134c358403f8c26029a01ec949000100ee04286510d92000405580030dce00e438f802906860214117803b0cae02d4135403b800225240108049029100e62368000805305542f940278396072437e402581961b4a00ac36b06ca019a002c3a109f2000425e8155098611a400a817b0009005600084c308d212f40bd8014802f08bc00040158002255424d81550986118417483170dc9003625e8000800b00044aa849b008100060ac800109a6005c41380b7115100064608827000222a402580168003000c10b8001023a209c08c810900c2005c1c888a9007600140c4894d09f613fc28f852701c2054c18040058002085c08e882702320e4400b83a102120184454803b000a00540a8803d02aa263c4bc803910ea00fc44240058192286c08381448003209c45485170006005c005803d02aa023c0988005001a016c000805700e201dc03c85bb02c2071c1558028800b005c02383e9004a0e9c0138005009d009e02380271151011e0988801017e085c0648017001601b408283db028500960948827004a005c00580dd008e020c04980bb12c214242a48063126a1374086409389a60092041c14f0d960092023c0a911510096023882701ba053c08f81cb0226005c0aa805d04b6002c01e821702320ea40a880df03c602d428485030a92143c29a85bd069a20f407880af013e018c01281b680c7018c10b403d807a005c454804b104d018e0368105139d00f610b80170126030c0018083118200f44008151014603c4454882709a620f44e581c904ee079c284854901c2018a051c8a9104e24bc0498003118200f409f88a9014604d2049c8c1115204c437680ad025a085c00b80930076209a049c0930256005c5378826812701840858217002e209c04980a3074203c406882ed002603fc08884ef09e2147c27e83f503460f640c4897c8177045405d82168217005c41380b7824a02da051c217002e209c01d809300c21114051806d0f5e263c17681890a522572051c217002e05541ed81a5140e06f405180a681a3005c413803b09a62574291877300060e4205dc151021502b600b800b02aa22a405680a100c5014e07880ba808b0c7c2488552802f22a402280530006200421984d3002e03f40418533042e143446080d10261018e49a806c802f005c0a580ac808b0214460804500ba0c7c08c80030722014c07e821702a2234c031833a80a7014c042882701fa085c13f892f0239014e21980fd042e285c001814101be2004098801700a602b20a0c27701fa269c0a041458bb601b2013c02714cd042e001810a802f005c0a24155896a011602284b502b104fe084820d027d054e03682ed0f5d053e41380b31151052e18f833a828b03f410b414382a2180c068414181a6085a076c0ed01a6125205dc051017504ce269805c820f03442fe80e0820b01b40818216805b0afc01640e5858600b206dc2c70059031e1bc802c818b0b6401640b586de00b2050c29d0059) (ReplayFast.packedGroup 5 0xdd44058a17125e1a9c4a287d88003003c00483db002200bc0e4800b002e00041b2831f000e01142698022800f002c00b80110c7a285c2ab861080030014005800f08060554024802f0072005c0098657002a030450b800d000224bc03f86a508be033c0038035016e007402f400f800a002401780170022003c080800b00320f6c0e48017004218f40228023942e140c46b860e804300641ed849709a60c7c0e480170aae11d4308827f0a2e193a00cc155002e28f2007c00b02aa00bc0088019001e0174269815500ba137c013880a8033001400581550012004401781c90072021426987ed0046006406e85110a0a26a400dca170d490066002825501661802004c005005e009400b80110012055401080cd0032003c2c4401982662032007c49703920c7c06080db09d6144429b80ad01960374007834f06a2020414f803309ce00c400c801b01b2232a010c0cd000a008426987fb06ca2032004c005004a00dc00480c7016a05543f44037804a005c0664009800a00942c48011005e0094004803702aa203201bc011005e134c01f8009892e072418f80c10142036c004402f8072009404a8039005e0014055871e805f100c017827701a609fc023803a805f002c50b802f00ce018400880a50072005c30683650d0d00be00580390806004401780370a2e011c13b80a500821a2a023c00b05fa071405f844f0a2e055403782e501de09b403240378072004402380a504fe00da023c00b008200e450b868a8083002c2698039142e1a1201dc039006f1c6c2698700805f034c08180d6805b005c0a3401f81a6037a008c3cb000a005c05c800b125e002c0598005001603f4016801f0522005c05e8155002200e4023825d11ed00b61e5800b02aa009e2228000804b03f4005c0170015008e002803b0cf5002e005863880430014042836500b9004600280c7016a1b82005c00b0021007e00280248023000c2cb400b8072004400f800b0041007e26980108027001405540118016004401c87128023002c26e80390e59002e0e4800b000a0214068803e8017001436485990a1614c419c815509ba1f52002c03d002229bc00280bf12e613e2002c023003e01b40058155000a019c1a0899d00c611f414086e505d201e403e8617009a025c11e899500ce018c03e847d00da00141a0800b0146090c198802f0025007e0aa801f00a609b4174802382aa010200fc15500ae0102008c06d000a00b41a0400b80720044005801e8023008c1e28155003e00140088091024603c41a08281002e009c058805903b5009e011801f000a00440aa83c5024603c41a08277006e01c4341803d0cc2)) (q (ReplayFast.packedGroup 2 0x1e00280850002004401e8017007218dc3868a1d007d0006008802f039200240008103000e03b400283db0016021400980550035001e00380050051001e0048001005e004400380090002040c008802f01a6010c016800a800f031c0e4801e80030014004802f001600440aa800f0002017400c84d30fda) (ReplayFast.packedGroup 1 0x18007007a00042698025001200144178823000600440058039009e24bc395831f0fc609fc01540098006137c003400180060002002c0050ffd)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14650 : (runProg 6 (evenMask 217) (s14650,get4 s14650 0) p14650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h23 h64 h74 h79 h84 h96 h104 h108 h116 h117 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s14650 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5787 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1388,(R Z2612 u116 116),Z4683⟩,⟨⟨(R u7 Z339 7),Z7001,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1740,(R u121 Z2962 121),Z5206⟩,⟨⟨Z609,(R Z7780 u116 116),Z609,Z609⟩,(R (R Z1949 u46 46) u54 54),Z3534,(R Z5432 u96 96)⟩,⟨(R (R u84 Z1019 84) u116 116),Z2261,Z4055,(R Z5622 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5837 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z1422 84),Z2671,Z4801⟩,⟨⟨(R u74 Z476 74),Z7262,(R u74 Z476 74),(R u74 Z476 74)⟩,Z1793,(R u121 Z3058 121),(R Z5257 u127 127)⟩,⟨⟨(R u74 Z690 74),(R (R Z7828 u108 108) u116 116),(R u74 Z690 74),(R u74 Z690 74)⟩,(R u57 Z2089 57),Z3658,(R Z5480 u127 127)⟩,⟨(R (R Z1100 u30 30) u54 54),(R u126 Z2386 126),Z4267,(R Z5650 u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6783,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1498 u125 125),(R (R u117 Z2770 117) u125 125),Z4839⟩,⟨⟨Z503,(R Z7457 u108 108),Z503,Z503⟩,Z1824,(R u126 Z3205 126),(R Z5341 u96 96)⟩,⟨(R u65 Z843 65),(R Z2183 u108 108),Z3763,(R (R Z5520 u96 96) u127 127)⟩,⟨(R u84 Z1215 84),(R (R Z2452 u79 79) u127 127),(R Z4419 u127 127),Z5693⟩⟩,⟨⟨⟨Z267,(R (R Z6879 u108 108) u116 116),Z267,Z267⟩,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z2925 u104 104) u116 116) u128 128),Z4876⟩,⟨⟨Z563,(R Z7614 u108 108),Z563,Z563⟩,Z1842,Z3339,Z5373⟩,⟨Z915,Z2244,Z3864,(R Z5598 u96 96)⟩,⟨Z1288,(R u121 Z2541 121),Z4508,Z5745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5800,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1392,Z2623,(R Z4731 u127 127)⟩,⟨⟨(R u71 Z365 71),Z7026,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1749,(R u126 (R u121 Z2996 121) 126),Z5220⟩,⟨⟨(R Z647 u79 79),(R (R Z7789 u104 104) u116 116),(R Z647 u79 79),(R Z647 u79 79)⟩,(R Z1974 u104 104),Z3568,(R Z5436 u96 96)⟩,⟨Z1023,(R (R Z2319 u46 46) u61 61),(R Z4072 u96 96),(R Z5626 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5852 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1430,Z2678,(R Z4825 u127 127)⟩,⟨⟨(R u74 Z481 74),Z7277,(R u74 Z481 74),(R u74 Z481 74)⟩,Z1799,Z3071,(R Z5291 u127 127)⟩,⟨⟨(R u7 Z725 7),(R (R Z7843 u104 104) u108 108),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u121 Z2117 121),Z3679,(R Z5498 u127 127)⟩,⟨Z1128,(R u126 Z2393 126),Z4308,Z5661⟩⟩,⟨⟨⟨(R u84 Z186 84),Z6848,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u126 Z1536 126),(R u126 (R u117 Z2806 117) 126),Z4847⟩,⟨⟨(R Z540 u79 79),Z7505,(R Z540 u79 79),(R Z540 u79 79)⟩,Z1828,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z5345 u96 96)⟩,⟨(R u65 Z853 65),Z2198,Z3780,(R Z5571 u127 127)⟩,⟨(R u57 Z1239 57),Z2461,(R Z4431 u96 96),Z5699⟩⟩,⟨⟨⟨Z296,Z6919,Z296,Z296⟩,(R u65 Z1694 65),(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z4893 u127 127)⟩,⟨⟨(R Z569 u10 10),Z7636,(R Z569 u10 10),(R Z569 u10 10)⟩,(R (R (R Z1869 u104 104) u108 108) u116 116),Z3385,(R Z5396 u127 127)⟩,⟨(R u84 Z952 84),Z2248,Z3976,(R Z5608 u96 96)⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),(R u121 Z2548 121),Z4563,Z5755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5815 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1398,(R Z2661 u116 116),(R Z4783 u127 127)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z7203,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1759,(R u57 Z3030 57),(R Z5235 u96 96)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z7799 u108 108),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R u71 Z2018 71),Z3574,(R Z5441 u96 96)⟩,⟨(R u117 Z1062 117),Z2336,(R Z4119 u127 127),(R (R Z5631 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5860,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1443 u96 96),(R u117 Z2749 117),(R Z4829 u96 96)⟩,⟨⟨(R u74 Z485 74),(R Z7289 u108 108),(R u74 Z485 74),(R u74 Z485 74)⟩,Z1816,(R u64 Z3090 64),(R Z5314 u96 96)⟩,⟨Z797,(R u121 Z2125 121),Z3713,(R Z5511 u96 96)⟩,⟨(R u71 Z1165 71),Z2402,(R Z4320 u96 96),Z5673⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6858 u104 104),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1547 u96 96),(R u126 Z2813 126),Z4859⟩,⟨⟨(R Z545 u79 79),Z7522,(R Z545 u79 79),(R Z545 u79 79)⟩,Z1832,(R u64 (R u62 Z3267 62) 64),Z5352⟩,⟨Z882,Z2213,Z3830,(R Z5588 u96 96)⟩,⟨(R u121 Z1268 121),(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z4443 u96 96),(R Z5706 u127 127)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z6931,(R u71 Z318 71),(R u71 Z318 71)⟩,(R u65 Z1701 65),(R u57 Z2946 57),Z4964⟩,⟨⟨(R u74 Z575 74),(R (R Z7764 u108 108) u116 116),(R u74 Z575 74),(R u74 Z575 74)⟩,(R u117 Z1903 117),Z3455,Z5421⟩,⟨(R u84 Z1002 84),Z2252,Z3996,(R Z5612 u96 96)⟩,⟨(R u74 Z1331 74),(R (R Z2581 u54 54) u58 58),Z4623,(R Z5767 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5826,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1406,Z2665,Z4797⟩,⟨⟨(R u74 Z469 74),Z7248,(R u74 Z469 74),(R u74 Z469 74)⟩,Z1763,(R u57 Z3034 57),(R Z5242 u96 96)⟩,⟨⟨Z681,(R (R Z7813 u108 108) u116 116),Z681,Z681⟩,(R u71 Z2023 71),Z3593,Z5462⟩,⟨Z1077,(R u126 Z2377 126),Z4243,(R Z5641 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5872 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1487,(R u117 Z2764 117),(R Z4835 u96 96)⟩,⟨⟨(R u74 Z489 74),Z7353,(R u74 Z489 74),(R u74 Z489 74)⟩,Z1820,(R (R Z3120 u108 108) u128 128),(R Z5326 u127 127)⟩,⟨(R (R Z807 u79 79) u96 96),(R (R (R Z2159 u10 10) u46 46) u58 58),Z3733,(R Z5515 u96 96)⟩,⟨(R u71 Z1172 71),Z2428,(R Z4371 u96 96),Z5685⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6865 u108 108),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1566,(R u117 Z2855 117),Z4868⟩,⟨⟨Z553,(R (R Z7557 u104 104) u108 108),Z553,Z553⟩,Z1836,(R u64 (R u62 Z3277 62) 64),(R Z5362 u127 127)⟩,⟨(R u84 Z903 84),(R Z2238 u108 108),Z3854,(R Z5593 u96 96)⟩,⟨(R u121 Z1276 121),Z2507,(R Z4463 u96 96),(R Z5724 u127 127)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z6976,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1723,(R u121 Z2955 121),Z5019⟩,⟨⟨(R u74 Z586 74),(R Z7774 u116 116),(R u74 Z586 74),(R u74 Z586 74)⟩,(R u117 Z1914 117),Z3527,Z5426⟩,⟨(R u84 Z1010 84),Z2257,Z4023,(R Z5617 u96 96)⟩,⟨Z1365,(R Z2607 u116 116),(R Z4648 u127 127),Z5777⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5788 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1389,Z2613,Z4688⟩,⟨⟨(R u71 Z361 71),Z7003,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1741,(R u121 Z2963 121),Z5208⟩,⟨⟨Z631,Z7781,Z631,Z631⟩,(R Z1971 u104 104),Z3563,(R Z5433 u96 96)⟩,⟨(R (R u84 Z1020 84) u116 116),Z2262,Z4059,(R Z5623 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5846 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1423,Z2672,Z4811⟩,⟨⟨(R u74 Z478 74),(R Z7268 u108 108),(R u74 Z478 74),(R u74 Z478 74)⟩,Z1794,(R u121 Z3059 121),Z5275⟩,⟨⟨Z692,(R Z7829 u108 108),Z692,Z692⟩,(R u57 Z2095 57),Z3674,(R Z5487 u127 127)⟩,⟨(R (R Z1101 u30 30) u54 54),(R u126 Z2388 126),Z4279,(R (R Z5651 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z6789 u108 108),(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z1499 u125 125),(R (R u117 Z2771 117) u125 125),Z4840⟩,⟨⟨Z522,Z7458,Z522,Z522⟩,Z1825,(R u126 Z3207 126),(R Z5342 u96 96)⟩,⟨(R u65 Z845 65),Z2189,Z3775,Z5532⟩,⟨(R u84 Z1221 84),(R (R Z2453 u79 79) u127 127),(R Z4420 u127 127),Z5695⟩⟩,⟨⟨⟨Z292,Z6903,Z292,Z292⟩,(R (R Z1605 u79 79) u127 127),(R (R Z2926 u116 116) u128 128),(R Z4882 u127 127)⟩,⟨⟨Z564,Z7615,Z564,Z564⟩,(R (R (R Z1865 u104 104) u108 108) u116 116),Z3341,Z5376⟩,⟨(R (R Z938 u20 20) u23 23),Z2245,Z3866,(R Z5599 u96 96)⟩,⟨(R (R Z1310 u30 30) u58 58),(R u121 Z2542 121),(R Z4510 u127 127),(R Z5746 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5801 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1394,Z2632,(R Z4732 u127 127)⟩,⟨⟨(R u71 Z366 71),Z7192,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1752,(R u126 (R u121 Z2997 121) 126),(R Z5221 u127 127)⟩,⟨⟨Z654,(R Z7791 u108 108),Z654,Z654⟩,Z1975,Z3569,(R Z5437 u96 96)⟩,⟨Z1054,(R (R Z2320 u46 46) u61 61),Z4099,(R Z5627 u96 96)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5854,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u84 Z1434 84),Z2680,(R Z4826 u96 96)⟩,⟨⟨(R u74 Z482 74),(R (R Z7283 u104 104) u108 108),(R u74 Z482 74),(R u74 Z482 74)⟩,Z1813,(R u64 Z3077 64),Z5305⟩,⟨⟨Z758,(R (R (R Z7844 u104 104) u108 108) u116 116),Z758,Z758⟩,(R u121 Z2119 121),Z3708,(R Z5502 u127 127)⟩,⟨(R u71 Z1158 71),(R u126 Z2394 126),(R Z4311 u127 127),Z5670⟩⟩,⟨⟨⟨(R u84 Z187 84),Z6849,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u126 Z1544 126),(R u126 (R u117 Z2807 117) 126),(R Z4848 u127 127)⟩,⟨⟨(R Z541 u79 79),Z7506,(R Z541 u79 79),(R Z541 u79 79)⟩,Z1829,(R u64 Z3220 64),(R Z5349 u96 96)⟩,⟨(R u65 Z856 65),Z2207,Z3782,(R Z5576 u127 127)⟩,⟨(R u57 Z1242 57),(R u64 Z2462 64),(R Z4432 u96 96),Z5700⟩⟩,⟨⟨⟨Z297,Z6920,Z297,Z297⟩,(R u65 Z1695 65),(R u57 Z2940 57),(R Z4902 u127 127)⟩,⟨⟨(R Z570 u10 10),Z7643,(R Z570 u10 10),(R Z570 u10 10)⟩,(R (R (R Z1870 u104 104) u108 108) u116 116),Z3433,(R Z5402 u127 127)⟩,⟨Z969,Z2249,Z3983,(R Z5609 u96 96)⟩,⟨(R u74 Z1320 74),(R u121 (R u117 Z2550 117) 121),Z4584,Z5759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5816 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1400,(R Z2662 u116 116),Z4784⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z7204,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,Z1760,(R u57 Z3031 57),(R Z5237 u96 96)⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z7801 u116 116),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,(R u71 Z2019 71),Z3575,(R (R Z5442 u96 96) u127 127)⟩,⟨(R u117 Z1064 117),(R Z2342 u125 125),Z4191,(R Z5635 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5862 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1469 u30 30) u61 61),(R u117 Z2755 117),(R Z4830 u96 96)⟩,⟨⟨(R u74 Z486 74),Z7308,(R u74 Z486 74),(R u74 Z486 74)⟩,Z1817,(R Z3095 u58 58),Z5316⟩,⟨Z799,(R u121 Z2126 121),Z3715,(R Z5512 u96 96)⟩,⟨(R u71 Z1167 71),Z2404,Z4347,Z5678⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6859 u108 108),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1554,(R u126 Z2818 126),Z4861⟩,⟨⟨Z546,Z7533,Z546,Z546⟩,Z1833,(R u64 (R u62 Z3268 62) 64),Z5353⟩,⟨(R u84 Z892 84),Z2226,Z3833,(R Z5589 u96 96)⟩,⟨(R u121 Z1270 121),(R (R Z2503 u108 108) u128 128),(R Z4447 u96 96),(R Z5707 u127 127)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6951,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u65 Z1703 65),(R u57 Z2947 57),(R Z4989 u96 96)⟩,⟨⟨Z578,Z7769,Z578,Z578⟩,(R u117 Z1905 117),Z3456,Z5422⟩,⟨(R u84 Z1004 84),Z2254,(R Z3999 u96 96),(R Z5614 u96 96)⟩,⟨Z1336,(R (R Z2582 u54 54) u58 58),Z4639,Z5772⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5827 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1407,Z2667,(R Z4798 u127 127)⟩,⟨⟨(R u74 Z470 74),(R Z7253 u108 108),(R u74 Z470 74),(R u74 Z470 74)⟩,Z1764,(R u121 Z3046 121),(R Z5245 u96 96)⟩,⟨⟨(R u74 Z684 74),(R (R Z7823 u104 104) u108 108),(R u74 Z684 74),(R u74 Z684 74)⟩,Z2043,Z3595,(R Z5463 u127 127)⟩,⟨Z1079,(R u126 Z2380 126),Z4248,(R (R Z5642 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6749,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1495 u125 125),(R (R u117 Z2766 117) u125 125),(R Z4836 u96 96)⟩,⟨⟨(R u74 Z490 74),Z7444,(R u74 Z490 74),(R u74 Z490 74)⟩,Z1821,(R (R Z3121 u108 108) u116 116),(R Z5327 u96 96)⟩,⟨(R (R Z808 u79 79) u96 96),(R (R (R Z2161 u10 10) u46 46) u58 58),Z3738,(R Z5516 u96 96)⟩,⟨(R u71 Z1175 71),Z2432,(R Z4372 u96 96),(R Z5686 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6867 u116 116),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R Z1600 u79 79) u96 96),Z2857,Z4869⟩,⟨⟨Z554,Z7598,Z554,Z554⟩,Z1837,(R u64 (R u62 Z3278 62) 64),Z5363⟩,⟨(R u84 Z904 84),(R Z2239 u108 108),Z3859,(R Z5595 u96 96)⟩,⟨(R u121 Z1277 121),(R u57 Z2509 57),(R Z4464 u96 96),Z5730⟩⟩,⟨⟨⟨(R u71 Z329 71),Z6979,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1724,(R u121 Z2956 121),(R Z5020 u127 127)⟩,⟨⟨Z589,(R Z7777 u104 104),Z589,Z589⟩,Z1919,Z3530,Z5429⟩,⟨(R u84 Z1013 84),Z2258,Z4027,(R Z5618 u96 96)⟩,⟨Z1370,(R Z2608 u116 116),Z4651,(R Z5778 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5794,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1390,Z2619,(R Z4707 u127 127)⟩,⟨⟨(R u71 Z362 71),Z7009,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1743,(R (R u121 Z2964 121) u125 125),(R Z5209 u96 96)⟩,⟨⟨Z635,(R (R Z7787 u104 104) u108 108),Z635,Z635⟩,(R Z1972 u104 104),Z3564,(R Z5434 u96 96)⟩,⟨(R (R u84 Z1021 84) u116 116),Z2295,Z4063,(R (R Z5624 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5850,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u84 Z1428 84),Z2674,(R Z4812 u127 127)⟩,⟨⟨(R u74 Z479 74),(R Z7274 u108 108),(R u74 Z479 74),(R u74 Z479 74)⟩,Z1796,(R u121 Z3060 121),(R Z5276 u127 127)⟩,⟨⟨Z693,(R Z7830 u116 116),Z693,Z693⟩,(R u121 Z2112 121),Z3675,(R Z5493 u127 127)⟩,⟨(R (R Z1102 u30 30) u54 54),(R u126 Z2390 126),Z4291,(R (R Z5652 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z6802 u108 108),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u126 Z1533 126),(R u126 (R u117 Z2800 117) 126),Z4842⟩,⟨⟨Z529,(R Z7483 u108 108),Z529,Z529⟩,Z1826,(R u126 Z3208 126),(R Z5343 u96 96)⟩,⟨(R u65 Z849 65),Z2194,Z3776,(R Z5550 u127 127)⟩,⟨(R u84 Z1227 84),Z2454,(R Z4422 u96 96),Z5696⟩⟩,⟨⟨⟨Z294,Z6905,Z294,Z294⟩,(R u65 Z1689 65),(R (R Z2928 u104 104) u128 128),Z4887⟩,⟨⟨Z565,(R Z7630 u116 116),Z565,Z565⟩,(R (R Z1867 u104 104) u116 116),Z3351,Z5380⟩,⟨(R u84 Z945 84),Z2246,Z3875,(R Z5606 u96 96)⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),(R u121 (R u117 Z2544 117) 121),Z4543,(R Z5752 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5806 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1395,Z2637,Z4769⟩,⟨⟨(R u71 Z368 71),(R Z7198 u108 108),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1753,(R u126 (R u121 Z2998 121) 126),(R Z5222 u96 96)⟩,⟨⟨(R (R Z673 u10 10) u30 30),(R Z7796 u116 116),(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,(R Z1976 u104 104),Z3570,(R Z5438 u96 96)⟩,⟨(R u117 Z1056 117),(R Z2321 u61 61),Z4111,(R Z5629 u96 96)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5855,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u84 Z1435 84),Z2683,(R Z4827 u96 96)⟩,⟨⟨(R u74 Z483 74),(R Z7287 u108 108),(R u74 Z483 74),(R u74 Z483 74)⟩,Z1814,(R u64 Z3078 64),(R Z5306 u127 127)⟩,⟨⟨Z770,(R (R Z7849 u108 108) u116 116),Z770,Z770⟩,(R u121 Z2121 121),Z3710,(R Z5507 u127 127)⟩,⟨(R u71 Z1161 71),Z2396,(R Z4312 u127 127),(R Z5671 u127 127)⟩⟩,⟨⟨⟨Z189,(R Z6851 u104 104),Z189,Z189⟩,(R u126 Z1545 126),(R u126 Z2809 126),Z4857⟩,⟨⟨Z543,Z7509,Z543,Z543⟩,Z1830,(R u64 (R u62 Z3265 62) 64),(R Z5350 u96 96)⟩,⟨Z859,Z2210,Z3783,(R Z5580 u127 127)⟩,⟨(R u57 Z1248 57),Z2463,(R Z4435 u96 96),(R Z5701 u127 127)⟩⟩,⟨⟨⟨Z298,Z6925,Z298,Z298⟩,(R u65 Z1698 65),(R u57 Z2941 57),(R Z4903 u127 127)⟩,⟨⟨(R u74 Z573 74),(R Z7737 u108 108),(R u74 Z573 74),(R u74 Z573 74)⟩,Z1871,Z3451,(R Z5416 u127 127)⟩,⟨(R u84 Z997 84),Z2250,Z3991,(R Z5610 u96 96)⟩,⟨(R u74 Z1322 74),(R u121 (R u117 Z2551 117) 121),(R Z4587 u127 127),(R Z5760 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5821,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1401,(R Z2663 u116 116),(R Z4786 u96 96)⟩,⟨⟨(R u65 Z424 65),Z7220,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1761,(R u57 Z3032 57),(R Z5238 u96 96)⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R (R Z7808 u104 104) u108 108),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,(R u71 Z2021 71),Z3579,(R Z5453 u127 127)⟩,⟨(R u117 Z1067 117),(R Z2344 u125 125),Z4195,(R Z5636 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1470 u30 30) u61 61),(R u117 Z2758 117),(R Z4832 u96 96)⟩,⟨⟨(R u74 Z487 74),Z7314,(R u74 Z487 74),(R u74 Z487 74)⟩,Z1818,(R (R (R Z3118 u108 108) u116 116) u128 128),Z5317⟩,⟨Z802,(R u121 Z2128 121),Z3716,(R Z5513 u96 96)⟩,⟨(R u71 Z1169 71),Z2407,Z4359,(R Z5679 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6861 u116 116),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1557,(R u117 Z2852 117),Z4866⟩,⟨⟨Z551,(R Z7548 u108 108),Z551,Z551⟩,Z1834,(R u64 (R u62 Z3275 62) 64),Z5357⟩,⟨(R u84 Z894 84),(R Z2236 u108 108),Z3837,(R Z5590 u96 96)⟩,⟨(R u121 Z1271 121),(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z4451 u96 96),Z5712⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6952,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u65 Z1704 65),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4990 u96 96) u127 127)⟩,⟨⟨(R u74 Z583 74),(R Z7771 u104 104),(R u74 Z583 74),(R u74 Z583 74)⟩,(R u117 Z1909 117),Z3458,Z5424⟩,⟨(R u84 Z1007 84),Z2255,(R Z4000 u96 96),(R Z5615 u96 96)⟩,⟨Z1341,(R (R Z2585 u54 54) u58 58),Z4644,(R Z5773 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5831 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1410,Z2668,Z4799⟩,⟨⟨(R u74 Z472 74),Z7258,(R u74 Z472 74),(R u74 Z472 74)⟩,Z1773,(R u121 Z3047 121),(R (R Z5246 u96 96) u127 127)⟩,⟨⟨(R u74 Z685 74),(R (R Z7825 u104 104) u116 116),(R u74 Z685 74),(R u74 Z685 74)⟩,Z2083,Z3596,Z5471⟩,⟨Z1082,(R u126 Z2382 126),Z4255,(R Z5645 u96 96)⟩⟩,⟨⟨⟨Z141,Z6754,Z141,Z141⟩,(R Z1496 u125 125),(R (R u117 Z2767 117) u125 125),(R (R Z4837 u96 96) u127 127)⟩,⟨⟨(R u74 Z491 74),(R Z7449 u108 108),(R u74 Z491 74),(R u74 Z491 74)⟩,Z1822,(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z5339 u127 127)⟩,⟨(R (R Z809 u79 79) u96 96),(R (R (R Z2162 u10 10) u46 46) u58 58),Z3739,(R Z5518 u96 96)⟩,⟨Z1182,(R (R Z2450 u79 79) u127 127),Z4411,Z5691⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z6874 u104 104) u108 108),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z2876 u127 127),Z4874⟩,⟨⟨Z555,(R Z7603 u116 116),Z555,Z555⟩,Z1838,(R u64 (R u62 Z3279 62) 64),Z5367⟩,⟨(R u84 Z905 84),(R Z2240 u108 108),Z3860,(R Z5596 u96 96)⟩,⟨(R u121 Z1279 121),(R u121 Z2535 121),(R (R Z4467 u96 96) u127 127),Z5738⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6985,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1726,(R u121 Z2957 121),Z5049⟩,⟨⟨(R Z597 u108 108),(R Z7778 u108 108),(R Z597 u108 108),(R Z597 u108 108)⟩,Z1924,Z3531,(R Z5430 u127 127)⟩,⟨(R u84 Z1017 84),Z2259,Z4039,(R Z5619 u96 96)⟩,⟨Z1381,(R Z2610 u116 116),Z4668,Z5781⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z5795 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1391,Z2620,(R Z4727 u127 127)⟩,⟨⟨(R u71 Z363 71),(R Z7012 u108 108),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1746,(R u126 (R u121 Z2992 121) 126),Z5213⟩,⟨⟨(R Z646 u79 79),(R Z7788 u104 104),(R Z646 u79 79),(R Z646 u79 79)⟩,(R Z1973 u104 104),Z3566,(R Z5435 u96 96)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z2316 u46 46) u61 61),(R Z4071 u96 96),(R Z5625 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5851 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z1429 84),Z2677,(R Z4813 u96 96)⟩,⟨⟨(R u74 Z480 74),(R Z7276 u116 116),(R u74 Z480 74),(R u74 Z480 74)⟩,Z1797,(R Z3069 u127 127),(R Z5284 u127 127)⟩,⟨⟨Z702,Z7831,Z702,Z702⟩,(R u121 Z2115 121),Z3677,Z5497⟩,⟨Z1124,(R u126 Z2391 126),Z4303,Z5658⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z6844 u108 108),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u126 Z1535 126),(R u126 (R u117 Z2803 117) 126),Z4843⟩,⟨⟨Z535,(R (R Z7484 u108 108) u116 116),Z535,Z535⟩,Z1827,(R u126 Z3209 126),(R Z5344 u96 96)⟩,⟨(R u65 Z851 65),Z2196,Z3778,(R Z5558 u127 127)⟩,⟨(R Z1232 u96 96),Z2459,(R Z4427 u96 96),(R Z5697 u127 127)⟩⟩,⟨⟨⟨Z295,Z6906,Z295,Z295⟩,(R u65 Z1692 65),(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z4888 u127 127)⟩,⟨⟨Z566,Z7631,Z566,Z566⟩,(R (R Z1868 u108 108) u116 116),Z3353,(R Z5381 u127 127)⟩,⟨(R u84 Z948 84),Z2247,Z3881,(R (R Z5607 u96 96) u127 127)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),(R u121 Z2547 121),Z4548,Z5754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5810 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1397,(R Z2660 u116 116),(R Z4771 u96 96)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z7200 u116 116),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1754,(R u57 Z3022 57),(R Z5234 u127 127)⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R Z7798 u104 104),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,(R u71 Z2016 71),Z3572,(R Z5440 u96 96)⟩,⟨(R u117 Z1058 117),Z2325,Z4116,(R Z5630 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5856 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1440 84),(R u117 Z2746 117),(R Z4828 u96 96)⟩,⟨⟨(R u74 Z484 74),(R (R Z7288 u108 108) u116 116),(R u74 Z484 74),(R u74 Z484 74)⟩,Z1815,(R u64 Z3089 64),(R Z5312 u127 127)⟩,⟨⟨Z777,(R Z7852 u116 116),Z777,Z777⟩,(R u121 Z2123 121),Z3712,(R Z5508 u127 127)⟩,⟨(R u71 Z1163 71),Z2401,(R Z4319 u96 96),Z5672⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6852 u108 108),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u126 Z1546 126),(R u126 Z2812 126),(R Z4858 u127 127)⟩,⟨⟨(R Z544 u79 79),Z7515,(R Z544 u79 79),(R Z544 u79 79)⟩,Z1831,(R u64 (R u62 Z3266 62) 64),(R (R Z5351 u96 96) u127 127)⟩,⟨Z864,Z2212,Z3784,(R Z5586 u127 127)⟩,⟨(R u121 Z1265 121),Z2472,(R Z4439 u96 96),Z5705⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),Z6926,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,(R u65 Z1700 65),(R u57 Z2945 57),Z4937⟩,⟨⟨(R u74 Z574 74),Z7738,(R u74 Z574 74),(R u74 Z574 74)⟩,(R u117 Z1900 117),Z3454,(R Z5417 u127 127)⟩,⟨(R u84 Z999 84),Z2251,Z3992,(R Z5611 u96 96)⟩,⟨(R u74 Z1326 74),Z2560,(R Z4619 u127 127),Z5766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5822 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1404,(R Z2664 u116 116),Z4788⟩,⟨⟨(R u65 Z428 65),Z7227,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1762,(R u57 Z3033 57),(R Z5239 u96 96)⟩,⟨⟨(R u74 Z679 74),(R (R Z7810 u104 104) u116 116),(R u74 Z679 74),(R u74 Z679 74)⟩,(R u71 Z2022 71),Z3589,Z5454⟩,⟨Z1070,(R Z2346 u125 125),Z4227,(R (R Z5637 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5868 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1472 u30 30) u61 61),(R u117 Z2761 117),(R Z4833 u96 96)⟩,⟨⟨(R u74 Z488 74),Z7337,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1819,(R (R Z3119 u116 116) u128 128),Z5325⟩,⟨(R (R Z805 u79 79) u96 96),(R (R Z2157 u46 46) u58 58),Z3718,(R Z5514 u96 96)⟩,⟨(R u71 Z1171 71),Z2413,Z4364,Z5680⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6864 u104 104),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1560,(R u117 Z2854 117),(R Z4867 u127 127)⟩,⟨⟨Z552,Z7556,Z552,Z552⟩,Z1835,(R u64 (R u62 Z3276 62) 64),Z5361⟩,⟨(R u84 Z901 84),(R Z2237 u108 108),Z3840,(R Z5592 u96 96)⟩,⟨(R u121 Z1274 121),(R (R (R Z2506 u104 104) u108 108) u128 128),(R Z4459 u96 96),Z5715⟩⟩,⟨⟨⟨(R u71 Z325 71),Z6975,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1712,(R u121 Z2951 121),Z5000⟩,⟨⟨(R u74 Z584 74),(R Z7772 u108 108),(R u74 Z584 74),(R u74 Z584 74)⟩,(R u117 Z1911 117),Z3498,Z5425⟩,⟨(R u84 Z1008 84),Z2256,Z4020,(R (R Z5616 u96 96) u127 127)⟩,⟨Z1364,(R (R Z2586 u54 54) u58 58),(R Z4647 u127 127),Z5774⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z5836 u127 127),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1413,Z2669,(R Z4800 u96 96)⟩,⟨⟨(R u74 Z473 74),(R Z7261 u108 108),(R u74 Z473 74),(R u74 Z473 74)⟩,Z1782,(R u121 Z3048 121),Z5256⟩,⟨⟨(R u74 Z689 74),(R Z7827 u108 108),(R u74 Z689 74),(R u74 Z689 74)⟩,(R u57 Z2086 57),Z3620,(R Z5472 u127 127)⟩,⟨Z1088,(R u126 Z2384 126),(R Z4263 u96 96),(R (R Z5646 u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z6760 u108 108),(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1497 u125 125),(R (R u117 Z2769 117) u125 125),Z4838⟩,⟨⟨(R u74 Z492 74),(R Z7456 u104 104),(R u74 Z492 74),(R u74 Z492 74)⟩,Z1823,(R u126 Z3204 126),(R Z5340 u96 96)⟩,⟨(R u1 Z814 1),(R u74 Z2171 74),Z3741,(R Z5519 u96 96)⟩,⟨Z1197,(R (R Z2451 u79 79) u127 127),Z4416,(R Z5692 u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z6876 u104 104) u116 116),Z247,Z247⟩,(R (R (R Z1603 u79 79) u96 96) u127 127),Z2908,(R Z4875 u127 127)⟩,⟨⟨Z556,Z7604,Z556,Z556⟩,Z1839,(R u64 (R u62 Z3280 62) 64),Z5371⟩,⟨(R u84 Z906 84),Z2243,Z3861,(R (R Z5597 u96 96) u127 127)⟩,⟨(R u121 Z1280 121),(R u121 (R u117 Z2538 117) 121),(R (R Z4468 u96 96) u127 127),Z5741⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u79 79),Z6992,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,Z1729,(R u121 Z2961 121),(R Z5056 u127 127)⟩,⟨⟨Z599,Z7779,Z599,Z599⟩,(R (R Z1948 u46 46) u54 54),Z3533,(R Z5431 u96 96)⟩,⟨(R (R u84 Z1018 84) u116 116),Z2260,Z4044,(R Z5620 u96 96)⟩,⟨Z1387,Z2611,(R Z4671 u127 127),(R Z5782 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14650 ok14650)
