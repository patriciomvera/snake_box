import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s24289 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 819740902544556060) (lf 155653) (lf 155653)) (node (lf 12282290339) (lf 1035947768579670106) (lf 12282290339) (lf 12282290339)) (node (lf 1531272257522515988) (lf 74772696875016) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3260687)) (node (node (lf 112161730035853) (lf 1053936879261270060) (lf 112161730035853) (lf 112161730035853)) (node (lf 11216124826914795126800) (lf 1103475376589717516) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14832803997) (lf 738671708655091732) (lf 14832803997) (lf 14832803997)) (lf 3211583)) (node (node (lf 963870386017198226) (lf 1035927977370370102) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9224227824150620029098) (lf 137999447474208) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13282160193960349040712) (lf 91266444886054) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3506547)) (node (node (lf 103914654638221) (lf 1117002667207360584) (lf 103914654638221) (lf 103914654638221)) (node (lf 8412670172895966150788) (lf 138001863344196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7986798647) (lf 8633886957998994522136))) (node (node (node (lf 1409359877) (lf 9150593952646429409308) (lf 1409359877) (lf 1409359877)) (node (lf 58827831877675) (lf 1117015861346893920) (lf 58827831877675) (lf 58827831877675)) (node (lf 103367511405016791359471638) (lf 666609715630997516) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3293467)) (node (node (lf 1812127763) (lf 8265096207105371308084) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 1103475377126588436) (lf 12550824099) (lf 12550824099)) (node (lf 7181492323) (lf 720658410059857942) (lf 7181492323) (lf 7181492323)) (lf 3162443)) (node (node (lf 48930482233365) (lf 8486484160886587736122) (lf 48930482233365) (lf 48930482233365)) (node (lf 11732412989545260630046) (lf 1130507971215212582) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15906676941) (lf 96762929397808) (lf 15906676941) (lf 15906676941)) (lf 94566456066059)) (node (node (lf 6375596055) (lf 963886876006727764) (lf 6375596055) (lf 6375596055)) (node (lf 57729259970569) (lf 16845176920) (lf 57729259970569) (lf 57729259970569)) (lf 16712122612) (lf 8265042148516679974936))) (node (node (node (lf 11074183301) (lf 8486313016404165951532) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 1117021358502314090) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426882073) (lf 738667310608580620) (lf 66526426882073) (lf 66526426882073)) (lf 3309863)) (node (node (lf 83417800140907063963435012) (lf 1026919679543509044) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638441930775) (lf 1130496975025029142) (lf 34638441930775) (lf 34638441930775)) (node (lf 1603338648727339044) (lf 720660606532976666) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3490135)) (node (node (lf 87971199090824) (lf 918844282663174216) (lf 87971199090824) (lf 87971199090824)) (node (lf 5033746499) (lf 134701583761450) (lf 5033746499) (lf 5033746499)) (node (lf 811091) (lf 6980042808) (lf 811091) (lf 811091)) (lf 1117018059967332363)) (node (node (lf 2886000675) (lf 1053958869493825620) (lf 2886000675) (lf 2886000675)) (node (lf 182524098150412) (lf 5903633718300100444168) (lf 182524098150412) (lf 182524098150412)) (lf 8523800671) (lf 963853890657894424))) (node (node (node (lf 109961364447364) (lf 9150548925446248644652) (lf 109961364447364) (lf 109961364447364)) (node (lf 8707655931444491223180) (lf 1130507969201946632) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 50033349713947) (lf 882782500161093644) (lf 50033349713947) (lf 50033349713947)) (lf 3424565)) (node (node (lf 7822122132367603810436) (lf 900819989488533558) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653868811560468630) (lf 1130507970409906202) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16510673122) (lf 87968313049120) (lf 16510673122) (lf 16510673122)) (lf 3539301)) (node (node (lf 981886983818403986) (lf 9150593976835685220424) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 117111747289283) (lf 16442277944) (lf 117111747289283) (lf 117111747289283)) (lf 1859795) (lf 7895909108658213191704)) (node (node (lf 12148121765) (lf 1026938370301657174) (lf 12148121765) (lf 12148121765)) (node (lf 6107619411) (lf 747672309632122888) (lf 6107619411) (lf 6107619411)) (lf 3318163) (lf 1053925884144992280)))) (node (node (node (node (lf 548883) (lf 8412616103305648078876) (lf 548883) (lf 548883)) (node (lf 11879637157) (lf 1117012562409291866) (lf 11879637157) (lf 11879637157)) (node (lf 1098999269653364932) (lf 74774173515784) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3195157)) (node (node (lf 385041) (lf 8412535051706494795828) (lf 385041) (lf 385041)) (node (lf 3691421747) (lf 137998104985612) (lf 3691421747) (lf 3691421747)) (node (lf 69825498701911) (lf 855765297222058004) (lf 69825498701911) (lf 69825498701911)) (lf 3547567)) (node (node (lf 18143619768341) (lf 1053942376819408950) (lf 18143619768341) (lf 18143619768341)) (node (lf 1548475) (lf 1130500274499485732) (lf 1548475) (lf 1548475)) (node (lf 61030076604459) (lf 91266445148198) (lf 61030076604459) (lf 61030076604459)) (lf 3408249)) (node (node (lf 8117288054694580748428) (lf 9150548943038434689100) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736542807803314182) (lf 16844931142) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16712130743) (lf 7527091320773662916632))) (node (node (node (lf 2483134469) (lf 9150611967044938924060) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 1035953267077333092) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135254360342678) (lf 666609718046916620) (lf 135254360342678) (lf 135254360342678)) (lf 3490077)) (node (node (lf 14161191059) (lf 8043744285419708792884) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 137998641856532) (lf 31339638464533) (lf 31339638464533)) (node (lf 15772459235) (lf 792716003695263766) (lf 15772459235) (lf 15772459235)) (lf 3342667)) (node (node (lf 31338296188937) (lf 8634085135074296856634) (lf 31338296188937) (lf 31338296188937)) (node (lf 12819341489) (lf 137999850127398) (lf 12819341489) (lf 12819341489)) (node (lf 62129856929895) (lf 104460584468536) (lf 62129856929895) (lf 62129856929895)) (lf 1116992771199516683)) (node (node (lf 10625473221738958618640) (lf 981901275455766612) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13490495625) (lf 16442572904) (lf 13490495625) (lf 13490495625)) (lf 2056411) (lf 900803496814116888))) (node (node (node (lf 188423) (lf 810742499382820908) (lf 188423) (lf 188423)) (node (lf 1351106279510458380) (lf 1103458883646619656) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 66526426865737) (lf 765688908372852748) (lf 66526426865737) (lf 66526426865737)) (lf 3244331)) (node (node (lf 99516339626131) (lf 1053941276368257076) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 1130507970141470742) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1099008066820260036) (lf 84668301377562) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3391835)) (node (node (lf 50029725442067) (lf 954873079682203720) (lf 50029725442067) (lf 50029725442067)) (node (lf 1613893) (lf 138000520904752) (lf 1613893) (lf 1613893)) (node (lf 2023669) (lf 107758045675588) (lf 2023669) (lf 2023669)) (lf 128650377510923)) (node (node (lf 11476983971) (lf 8412697199984778100822) (lf 11476983971) (lf 11476983971)) (node (lf 14832738445) (lf 7010438362724686807048) (lf 14832738445) (lf 14832738445)) (lf 69826438225983) (lf 981868290106933272))) (node (node (node (lf 614411) (lf 9150566939844758159404) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 137997836697608) (lf 3288719403) (lf 3288719403)) (node (lf 137453719216338) (lf 76972122898444) (lf 137453719216338) (lf 137453719216338)) (lf 3359031)) (node (node (lf 7822230220957885309060) (lf 954863184077553718) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 66524279119897) (lf 137999044821018) (lf 66524279119897) (lf 66524279119897)) (node (lf 16510673062) (lf 792723700276658212) (lf 16510673062) (lf 16510673062)) (lf 3178857)) (node (node (lf 18143888236557) (lf 1026930673720262728) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840344261) (lf 16442441784) (lf 125907840344261) (lf 125907840344261)) (lf 2040053) (lf 702645113209454616)) (node (node (lf 15369412773) (lf 9150621006130030886998) (lf 15369412773) (lf 15369412773)) (node (lf 14698586323) (lf 882780298319167496) (lf 14698586323) (lf 14698586323)) (lf 3178761) (lf 6641602571436743295004)))) (node (node (node (node (lf 1335429) (lf 900805695837372444) (lf 1335429) (lf 1335429)) (node (lf 96768164659336) (lf 1026943867859796064) (lf 96768164659336) (lf 96768164659336)) (node (lf 1098999269653250196) (lf 6051198665889813790732) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3227927)) (node (node (lf 2214731789) (lf 7822257255745224917044) (lf 2214731789) (lf 2214731789)) (node (lf 3959840787) (lf 137998105133068) (lf 3959840787) (lf 3959840787)) (node (lf 1843297) (lf 81371242889236) (lf 1843297) (lf 1843297)) (lf 3162439)) (node (node (lf 18143619768329) (lf 9150503897146556252218) (lf 18143619768329) (lf 18143619768329)) (node (lf 1548469) (lf 137999715745828) (lf 1548469) (lf 1548469)) (node (lf 1630361895557480490) (lf 93464797052970) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3187075)) (node (node (lf 8117414157133615890572) (lf 1035940071998275660) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 48933166964805) (lf 16442523718) (lf 48933166964805) (lf 48933166964805)) (lf 1117028512710705334) (lf 819738703521300504))) (node (node (node (lf 4630814725) (lf 1053928082228723740) (lf 4630814725) (lf 4630814725)) (node (lf 102266125508770) (lf 1117018059967430756) (lf 102266125508770) (lf 102266125508770)) (node (lf 48934106603593) (lf 6272586616372495335436) (lf 48934106603593) (lf 48934106603593)) (lf 3244321)) (node (node (lf 12013756563) (lf 8265123228703135580212) (lf 12013756563) (lf 12013756563)) (node (lf 1387139475112755220) (lf 134700107366420) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 15504007363) (lf 82469680775190) (lf 15504007363) (lf 15504007363)) (lf 3490125)) (node (node (lf 84628054252196339615170568) (lf 8634112156672061128762) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12752224432) (lf 1130500274902138922) (lf 12752224432) (lf 12752224432)) (node (lf 69826438324271) (lf 5906153528) (lf 69826438324271) (lf 69826438324271)) (lf 112157702848523)) (node (node (lf 10805813401) (lf 1008922873220038740) (lf 10805813401) (lf 10805813401)) (node (lf 58829979623499) (lf 5682227753418909384712) (lf 58829979623499) (lf 58829979623499)) (lf 2056381) (lf 8634031073187070640152))) (node (node (node (lf 9739988966106397196292) (lf 8633913990591875072044) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390292621) (lf 1130491476527284232) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287234073) (lf 76970512023564) (lf 53332287234073) (lf 53332287234073)) (lf 3506477)) (node (node (lf 117108525703317) (lf 98964503134260) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015642742935) (lf 137998776516630) (lf 105015642742935) (lf 105015642742935)) (node (lf 1099008066820014244) (lf 84669375381530) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3277151)) (node (node (lf 85232590831888008332066826) (lf 8486466154184659615816) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042054213) (lf 138000521166896) (lf 55531042054213) (lf 55531042054213)) (node (lf 2007219) (lf 6980042822) (lf 2007219) (lf 2007219)) (lf 8456634375)) (node (node (lf 55528894341157) (lf 9150566962934502342742) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679561) (lf 675614717204676616) (lf 1679561) (lf 1679561)) (lf 991345) (lf 1008889887871205400))) (node (node (node (lf 81000833945388945089052676) (lf 9150611975841031946284) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 137997836943368) (lf 4228243499) (lf 4228243499)) (node (lf 15101305051) (lf 675621311724306452) (lf 15101305051) (lf 15101305051)) (lf 3227961)) (node (node (lf 84023517438318590189256710) (lf 9150548930943806783542) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1531963) (lf 1130494776672829472) (lf 1531963) (lf 1531963)) (node (lf 57731273498697) (lf 90167335911460) (lf 57731273498697) (lf 57731273498697)) (lf 3457387)) (node (node (lf 1279038238836817932) (lf 1035937872975020104) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377247941) (lf 16845226040) (lf 125908377247941) (lf 125908377247941)) (lf 8523817079) (lf 8633850929201975492632)) (node (node (lf 8412526040113556504708) (lf 1117010363788755030) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430134467) (lf 74773770469384) (lf 14430134467) (lf 14430134467)) (lf 3293449) (lf 7379508363183486566428)))) (node (node (node (node (lf 1597603) (lf 954848891365916700) (lf 1597603) (lf 1597603)) (node (lf 11812520072) (lf 1035951068054077536) (lf 11812520072) (lf 11812520072)) (node (lf 48934106488855) (lf 666609714423037964) (lf 48934106488855) (lf 48934106488855)) (lf 3490073)) (node (node (lf 3288604689) (lf 8265042163909842763828) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 1130485979774369812) (lf 12148170899) (lf 12148170899)) (node (lf 1859683) (lf 81370840498196) (lf 1859683) (lf 1859683)) (lf 3293511)) (node (node (lf 48929945346057) (lf 954865384040333370) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058205) (lf 1130496976098770982) (lf 12685058205) (lf 12685058205)) (node (lf 137454725906602) (lf 93465468403754) (lf 137454725906602) (lf 137454725906602)) (lf 1116978477548142603)) (node (node (lf 2080595991) (lf 1117004866230616140) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964745) (lf 16845176906) (lf 48933166964745) (lf 48933166964745)) (lf 8120901689) (lf 9150422813661565763608))) (node (node (node (lf 13221568645) (lf 85770363600924) (lf 13221568645) (lf 13221568645)) (node (lf 128655344099490) (lf 9150639029324633423974) (lf 128655344099490) (lf 128655344099490)) (node (lf 66526963769431) (lf 720652909951582220) (lf 66526963769431) (lf 66526963769431)) (lf 3162407)) (node (node (lf 29139004497941) (lf 8486529193584326639668) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 1130488178931875862) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8634112179769926238370) (lf 82469278236694) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490133)) (node (node (lf 88520954912905) (lf 1053944575842664506) (lf 88520954912905) (lf 88520954912905)) (node (lf 12617908384) (lf 138000118366250) (lf 12617908384) (lf 12617908384)) (node (lf 7584161841) (lf 6308839480) (lf 7584161841) (lf 7584161841)) (lf 1117010363385823243)) (node (node (lf 123156108116120) (lf 1026937271729553492) (lf 123156108116120) (lf 123156108116120)) (node (lf 1679437) (lf 5903624711100845686792) (lf 1679437) (lf 1679437)) (lf 1941725) (lf 8043744270026546003992))) (node (node (node (lf 9740205143287027277830) (lf 9150503889449974857772) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 103915460010125) (lf 1130496974085505032) (lf 103915460010125) (lf 103915460010125)) (node (lf 103971162662587912732344344) (lf 76973196378124) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3244337)) (node (node (lf 99516339626117) (lf 8264979114614571089974) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107989974220161190) (lf 1130496975293464602) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 57731273252903) (lf 87967238914080) (lf 57731273252903) (lf 57731273252903)) (lf 3391845)) (node (node (lf 120409073868947) (lf 963880279876485192) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926681079912863791333380) (lf 138001460478008) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2023603) (lf 6715317487938654404632)) (node (node (lf 12148056227) (lf 8634085150467459645526) (lf 12148056227) (lf 12148056227)) (node (lf 15034056904) (lf 720650713478463496) (lf 15034056904) (lf 15034056904)) (lf 3195139) (lf 1026904286380720152))) (node (node (node (lf 112711552966797) (lf 9150620983040286703660) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449600047) (lf 1130488178260787212) (lf 7449600047) (lf 7449600047)) (node (lf 15101305045) (lf 693635712381304852) (lf 15101305045) (lf 15101305045)) (lf 3391803)) (node (node (lf 118209782161559) (lf 8486529194683838267446) (lf 118209782161559) (lf 118209782161559)) (node (lf 1414164371814563866) (lf 137999447162912) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66528037642341) (lf 91264163184678) (lf 66528037642341) (lf 66528037642341)) (lf 3482023)) (node (node (lf 121506840682651) (lf 9150639012831959007304) (lf 121506840682651) (lf 121506840682651)) (node (lf 8412670172896167502018) (lf 138001460822078) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8523800679) (lf 6862999526919656341528)) (node (node (lf 10847144907794593103878) (lf 9150593986731289870426) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1744981) (lf 882780299661443080) (lf 1744981) (lf 1744981)) (lf 3244301) (lf 9150395794262824747036))))) (node (node (node (node (node (lf 286725) (lf 7822257242551085383708) (lf 286725) (lf 286725)) (node (lf 15503515811) (lf 1035947769519194202) (lf 15503515811) (lf 15503515811)) (node (lf 1531270608053633044) (lf 74773099642888) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293455)) (node (node (lf 918828892453707908) (lf 1116987273641852972) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1369155862660497424) (lf 1130496974353940492) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14832738461) (lf 747678905762365460) (lf 14832738461) (lf 14832738461)) (lf 3244351)) (node (node (lf 117659959230615) (lf 1035927978309894198) (lf 117659959230615) (lf 117659959230615)) (node (lf 9224227824150620029082) (lf 137999447605280) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13282196222757368004680) (lf 91266847539238) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3539315)) (node (node (lf 121506840682637) (lf 8043735291414593568844) (lf 121506840682637) (lf 121506840682637)) (node (lf 8412670172896167501956) (lf 134703328591940) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 7986667575) (lf 810731503327019032))) (node (node (node (lf 2483101701) (lf 1008892086894460956) (lf 2483101701) (lf 2483101701)) (node (lf 58827831894059) (lf 8634112179761805312100) (lf 58827831894059) (lf 58827831894059)) (node (lf 16510542034) (lf 666609716570521612) (lf 16510542034) (lf 16510542034)) (lf 3375389)) (node (node (lf 10134659219) (lf 954862084565925940) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 1130496974890811412) (lf 12550824083) (lf 12550824083)) (node (lf 6913024067) (lf 720658410730946582) (lf 6913024067) (lf 6913024067)) (lf 3195211)) (node (node (lf 31337759285257) (lf 8634058113476532584506) (lf 31337759285257) (lf 31337759285257)) (node (lf 11732696719070564040734) (lf 137999849930790) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15906676909) (lf 96763332198448) (lf 15906676909) (lf 15906676909)) (lf 98963563118603)) (node (node (lf 6375858207) (lf 9150548947436481200212) (lf 6375858207) (lf 6375858207)) (node (lf 57730333745161) (lf 16845226072) (lf 57730333745161) (lf 57730333745161)) (lf 16712122612) (lf 8633977029991542095896))) (node (node (node (lf 13221666949) (lf 8633886968994110799916) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 128651317084266) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287332425) (lf 738667311682322444) (lf 53332287332425) (lf 53332287332425)) (lf 3326247)) (node (node (lf 83418980732527781374738436) (lf 8634112153373526245428) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339772698647) (lf 1130500273559961622) (lf 31339772698647) (lf 31339772698647)) (node (lf 1603336999258325028) (lf 720660607472500762) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3178841)) (node (node (lf 1269787) (lf 7896161336625625464904) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 138000118644778) (lf 14161584323) (lf 14161584323)) (node (lf 811059) (lf 7382695992) (lf 811059) (lf 811059)) (lf 125352782102539)) (node (node (lf 3422871587) (lf 1117009263874408532) (lf 3422871587) (lf 3422871587)) (node (lf 14832738501) (lf 6124994647185017716744) (lf 14832738501) (lf 14832738501)) (lf 8523735135) (lf 9150548914451132366872))) (node (node (node (lf 106507) (lf 8486484153190006341676) (lf 106507) (lf 106507)) (node (lf 8707709976289488486540) (lf 1103489669972656136) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1558297154224275530) (lf 76971720097804) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3473717)) (node (node (lf 7822230220957885309074) (lf 8486421108292781178934) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772813337) (lf 137999044624410) (lf 31339772813337) (lf 31339772813337)) (node (lf 135255434215590) (lf 747687701855387684) (lf 135255434215590) (lf 135255434215590)) (lf 3359079)) (node (node (lf 119859250946194) (lf 1008916276150272072) (lf 119859250946194) (lf 119859250946194)) (node (lf 125907840311491) (lf 16844931128) (lf 125907840311491) (lf 125907840311491)) (lf 1859763) (lf 8043483061248158040088)) (node (node (lf 11611185285) (lf 9150611998930776129622) (lf 11611185285) (lf 11611185285)) (node (lf 5839151171) (lf 747672310840082440) (lf 5839151171) (lf 5839151171)) (lf 3326211) (lf 1116976278525575192)))) (node (node (node (node (lf 548899) (lf 8486403079600620503068) (lf 548899) (lf 548899)) (node (lf 11208532105) (lf 119855224062042) (lf 11208532105) (lf 11208532105)) (node (lf 1098999269653364884) (lf 5534689831825006821388) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3227925)) (node (node (lf 385055) (lf 8633895980591412068404) (lf 385055) (lf 385055)) (node (lf 3959857203) (lf 1130507969470382092) (lf 3959857203) (lf 3959857203)) (node (lf 69825364451415) (lf 81369766494228) (lf 69825364451415) (lf 69825364451415)) (lf 3178821)) (node (node (lf 13745439023113) (lf 1116992771199991862) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107381) (lf 137999715598372) (lf 12685107381) (lf 12685107381)) (node (lf 1630363545429098570) (lf 792726998811541546) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3449251)) (node (node (lf 8117414157133615939732) (lf 8486529206778466173004) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736550504451858438) (lf 16442392646) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16577781975) (lf 8412535036313332006936))) (node (node (node (lf 4630618117) (lf 1026906485403975708) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 1053967664647323748) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16510541974) (lf 675616913677795340) (lf 16510541974) (lf 16510541974)) (lf 3522845)) (node (node (lf 10403111059) (lf 8265105214304626065460) (lf 10403111059) (lf 10403111059)) (node (lf 1387139475112869924) (lf 1130507970007253012) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 15369789635) (lf 855766396733685782) (lf 15369789635) (lf 15369789635)) (lf 3375437)) (node (node (lf 48930482233353) (lf 9150593969139103825978) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819341473) (lf 134701315325990) (lf 12819341473) (lf 12819341473)) (node (lf 69826572574827) (lf 107756837699640) (lf 69826572574827) (lf 69826572574827)) (lf 1053944574500093959)) (node (node (lf 87046200935750735069642768) (lf 8634085149367948017748) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13490487432) (lf 16845226088) (lf 13490487432) (lf 13490487432)) (lf 2056379) (lf 7896161310237346398232))) (node (node (node (lf 319495) (lf 8633895976193365557292) (lf 319495) (lf 319495)) (node (lf 1351104630041640972) (lf 1130480481410842632) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48933972287513) (lf 765688909446594572) (lf 48933972287513) (lf 48933972287513)) (lf 3375405)) (node (node (lf 117108525670547) (lf 9150639001836842729524) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104703966975552176150) (lf 137998776188950) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1099008066820260004) (lf 84669375119386) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3440987)) (node (node (lf 50031738724379) (lf 9150539933640156676168) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530236715075) (lf 1130507971886301232) (lf 55530236715075) (lf 55530236715075)) (node (lf 2056437) (lf 107759119417412) (lf 2056437) (lf 2056437)) (lf 1117021358502264843)) (node (node (lf 12013887651) (lf 8486484176279750525014) (lf 12013887651) (lf 12013887651)) (node (lf 15906480269) (lf 7231799291609604079624) (lf 15906480269) (lf 15906480269)) (lf 1040505) (lf 8412724187497681911832))) (node (node (node (lf 1155085) (lf 9150593961442522431532) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 137997836812296) (lf 3288719399) (lf 3288719399)) (node (lf 137453719216282) (lf 76972793987084) (lf 137453719216282) (lf 137453719216282)) (lf 3408183)) (node (node (lf 1237015) (lf 9150539923744552026166) (lf 1237015) (lf 1237015)) (node (lf 1405154423445291032) (lf 137999044902938) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 135255434215590) (lf 792723701350400036) (lf 135255434215590) (lf 135255434215590)) (lf 3309929)) (node (node (lf 15944730714125) (lf 9150611991234194735176) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377215173) (lf 16845094968) (lf 125908377215173) (lf 125908377215173)) (lf 2007269) (lf 6641602569237720039448)) (node (node (lf 15369281669) (lf 1035945570495938646) (lf 15369281669) (lf 15369281669)) (node (lf 14295916739) (lf 74771488768008) (lf 14295916739) (lf 14295916739)) (lf 3211529) (lf 7822194192156302082076)))) (node (node (node (node (lf 1597573) (lf 8043735265026314502172) (lf 1597573) (lf 1597573)) (node (lf 11812520100) (lf 9150612004428334268512) (lf 11812520100) (lf 11812520100)) (node (lf 1761367) (lf 6124985642184786214924) (lf 1761367) (lf 1761367)) (lf 3277079)) (node (node (lf 3288473613) (lf 8633913994989921583156) (lf 3288473613) (lf 3288473613)) (node (lf 12282405043) (lf 137998105296908) (lf 12282405043) (lf 12282405043)) (node (lf 53332690018337) (lf 81369766608916) (lf 53332690018337) (lf 53332690018337)) (lf 3211591)) (node (node (lf 31338296188951) (lf 7896161328929044070458) (lf 31338296188951) (lf 31338296188951)) (node (lf 1548461) (lf 137999715860516) (lf 1548461) (lf 1548461)) (node (lf 137454793089250) (lf 93465468141610) (lf 137454793089250) (lf 137454793089250)) (lf 3219847)) (node (node (lf 2214846491) (lf 9150621000632472748108) (lf 2214846491) (lf 2214846491)) (node (lf 57729259987013) (lf 16845176902) (lf 57729259987013) (lf 57729259987013)) (lf 2039929) (lf 7822257240352062128152))) (node (node (node (lf 9463472261) (lf 9150638988642703196188) (lf 9463472261) (lf 9463472261)) (node (lf 128654404575394) (lf 125352782200932) (lf 128654404575394) (lf 128654404575394)) (node (lf 66526426882133) (lf 693631312187310092) (lf 66526426882133) (lf 66526426882133)) (lf 3277089)) (node (node (lf 14161240211) (lf 981883683269722164) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675319574692) (lf 137998642249748) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15504007331) (lf 82470351863830) (lf 15504007331) (lf 15504007331)) (lf 3375445)) (node (node (lf 88520954929301) (lf 1035930176393625658) (lf 88520954929301) (lf 88520954929301)) (node (lf 12752224416) (lf 138000118251562) (lf 12752224416) (lf 12752224416)) (node (lf 7584211049) (lf 6308806712) (lf 7584211049) (lf 7584211049)) (lf 1117004865827602443)) (node (node (lf 123705863938201) (lf 8486529211176512684116) (lf 123705863938201) (lf 123705863938201)) (node (lf 12175256454401242972170) (lf 6124949611188743929864) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 2007277) (lf 954846691403137048))) (node (node (node (lf 79791760533807327459983364) (lf 9150422824656682041388) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95119232770189) (lf 1103472077786349576) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769369) (lf 76970780459020) (lf 66526963769369) (lf 66526963769369)) (lf 3522861)) (node (node (lf 99516071190661) (lf 1116991672091082804) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802505322663) (lf 1130491477735243802) (lf 135802505322663) (lf 135802505322663)) (node (lf 1892455) (lf 84669778165786) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 85232590957989897410068490) (lf 8634040106774604464200) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530236715013) (lf 138000521216048) (lf 55530236715013) (lf 55530236715013)) (node (lf 2056439) (lf 6980091992) (lf 2056439) (lf 2056439)) (lf 8456634379)) (node (node (lf 55528894275589) (lf 981902374967394390) (lf 55528894275589) (lf 55528894275589)) (node (lf 1843405) (lf 675614717875765256) (lf 1843405) (lf 1843405)) (lf 991329) (lf 8486529178191163850776))) (node (node (node (lf 81000834017446539126980612) (lf 1026915281496997932) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 137997836992520) (lf 7449468971) (lf 7449468971)) (node (lf 14832853205) (lf 675621313871790100) (lf 14832853205) (lf 14832853205)) (lf 3277113)) (node (node (lf 84023517546408279848181766) (lf 963870384271835190) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638576050203) (lf 1130496975696117792) (lf 34638576050203) (lf 34638576050203)) (node (lf 66528037642343) (lf 765703199876530214) (lf 66528037642343) (lf 66528037642343)) (lf 3506539)) (node (node (lf 1279039888305586188) (lf 9150620998433449492552) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 117111747289221) (lf 138001460543550) (lf 117111747289221) (lf 117111747289221)) (lf 8121147495) (lf 774702706307989528)) (node (node (lf 1368103) (lf 8412724223781565628506) (lf 1368103) (lf 1368103)) (node (lf 14430134419) (lf 74774173122568) (lf 14430134419) (lf 14430134419)) (lf 3326217) (lf 8043591149838238384156)))) (node (node (node (node (lf 106663500726404) (lf 963856089681149980) (lf 106663500726404) (lf 106663500726404)) (node (lf 11812503688) (lf 1053965465624068192) (lf 11812503688) (lf 11812503688)) (node (lf 52232641372183) (lf 7010429357724455305228) (lf 52232641372183) (lf 52232641372183)) (lf 3162395)) (node (node (lf 1204243) (lf 9150485879449511854132) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 1130488178797658132) (lf 12550856883) (lf 12550856883)) (node (lf 6913040483) (lf 81371243151380) (lf 6913040483) (lf 6913040483)) (lf 3342663)) (node (node (lf 48932092846103) (lf 963872582355566650) (lf 48932092846103) (lf 48932092846103)) (node (lf 12684992669) (lf 1130500274633703462) (lf 12684992669) (lf 12684992669)) (node (lf 15906726117) (lf 96762929283120) (lf 15906726117) (lf 15906726117)) (lf 981879282806915079)) (node (node (lf 4228112411) (lf 8043744303011894837332) (lf 4228112411) (lf 4228112411)) (node (lf 57729259986953) (lf 16845226058) (lf 57729259986953) (lf 57729259986953)) (lf 66527500640313) (lf 837753102030815256))) (node (node (node (lf 10000375941) (lf 1116978477951549468) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 1117019159479058534) (lf 1417261) (lf 1417261)) (node (lf 53332287348761) (lf 720652910891106316) (lf 53332287348761) (lf 53332287348761)) (lf 3211559)) (node (node (lf 46731190542357) (lf 8634103146174271488052) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098981675319459988) (lf 1130491477466808342) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1876069) (lf 82469681037334) (lf 1876069) (lf 1876069)) (lf 3539285)) (node (node (lf 720660063086346376) (lf 1116994970223247418) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1597507) (lf 138000118399018) (lf 1597507) (lf 1597507)) (node (lf 974947) (lf 6979928120) (lf 974947) (lf 974947)) (lf 1117012562409111563)) (node (node (lf 1335331) (lf 1035944470044786772) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 666607515399782408) (lf 42336231399437) (lf 42336231399437)) (lf 1941693) (lf 8265105198911463276568))) (node (node (node (lf 10268778629) (lf 9150539918246993887276) (lf 10268778629) (lf 10268778629)) (node (lf 130303739076749) (lf 1130500272620437512) (lf 130303739076749) (lf 130303739076749)) (node (lf 103972048106303450790821912) (lf 882782497476739084) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3309873)) (node (node (lf 117110136348821) (lf 8633913996089433210934) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107989974220161174) (lf 1130500273828397082) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 56631493189671) (lf 87967910002720) (lf 56631493189671) (lf 56631493189671)) (lf 3424613)) (node (node (lf 102265051635858) (lf 8486484168583169130568) (lf 102265051635858) (lf 102265051635858)) (node (lf 97926681115941660810297348) (lf 134703328297016) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 2056419) (lf 6862891440528599253016)) (node (node (lf 15369281699) (lf 1008923971792142422) (lf 15369281699) (lf 15369281699)) (node (lf 1728595) (lf 720650714149552136) (lf 1728595) (lf 1728595)) (lf 3219847) (lf 1035911484695953432))) (node (node (node (lf 94568470126724) (lf 1035922480751755308) (lf 94568470126724) (lf 94568470126724)) (node (lf 1450033) (lf 1130491476795719692) (lf 1450033) (lf 1450033)) (node (lf 15101305037) (lf 693635713857699860) (lf 15101305037) (lf 15101305037)) (lf 3473723)) (node (node (lf 118209782145171) (lf 1026920778115612726) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414162721943142426) (lf 1130507970812559392) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 62129454227529) (lf 91264431620134) (lf 62129454227529) (lf 62129454227529)) (lf 3359091)) (node (node (lf 86322065875085) (lf 1053952272424058952) (lf 86322065875085) (lf 86322065875085)) (node (lf 7822338331541218279556) (lf 138001460871230) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8523800663) (lf 7379508360984463310872)) (node (node (lf 10847144912192639614982) (lf 9150612001129799385178) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933972369477) (lf 882780300735184904) (lf 48933972369477) (lf 48933972369477)) (lf 3162383) (lf 810733703289798684))))) (node (node (node (node (node (lf 548869) (lf 837755301054070812) (lf 548869) (lf 548869)) (node (lf 15503646887) (lf 1053962167089184858) (lf 15503646887) (lf 15503646887)) (node (lf 1531272257522401300) (lf 74773770731528) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3326223)) (node (node (lf 139271) (lf 94566456623148) (lf 139271) (lf 139271)) (node (lf 1450157) (lf 1130500272888872972) (lf 1450157) (lf 1450157)) (node (lf 53332690034775) (lf 765693306419363860) (lf 53332690034775) (lf 53332690034775)) (lf 3309887)) (node (node (lf 117659959222418) (lf 1053942375879884854) (lf 117659959222418) (lf 117659959222418)) (node (lf 9224227824150619963546) (lf 1130494776941264932) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13282196226605860044872) (lf 882796792335859750) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3252619)) (node (node (lf 121506572181645) (lf 954875278705459276) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687899719) (lf 138001863475268) (lf 56630687899719) (lf 56630687899719)) (lf 16712130791) (lf 9150395792063801491480))) (node (node (node (lf 4630585349) (lf 8486529180390187106332) (lf 4630585349) (lf 4630585349)) (node (lf 58827831861283) (lf 1035953266137808996) (lf 58827831861283) (lf 58827831861283)) (node (lf 14430126230) (lf 666609716973174796) (lf 14430126230) (lf 14430126230)) (lf 3440925)) (node (node (lf 10403094675) (lf 9150539922645040398388) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 1130500273425743892) (lf 1482805) (lf 1482805)) (node (lf 7181459523) (lf 747680005273993238) (lf 7181459523) (lf 7181459523)) (lf 3244363)) (node (node (lf 48929945329673) (lf 9150566947541339553850) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819325111) (lf 137999849963558) (lf 12819325111) (lf 12819325111)) (node (lf 15906480301) (lf 96764003287088) (lf 15906480301) (lf 15906480301)) (lf 1116991671687872523)) (node (node (lf 1318945) (lf 963886876946251860) (lf 1318945) (lf 1318945)) (node (lf 12101532535098123534404) (lf 16845176926) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 2040052) (lf 900803495874592792))) (node (node (node (lf 13221798021) (lf 810742498443296812) (lf 13221798021) (lf 13221798021)) (node (lf 11068262641749675245580) (lf 1117021358905032810) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 66526963769429) (lf 747674507715854348) (lf 66526963769429) (lf 66526963769429)) (lf 3162411)) (node (node (lf 99516071190675) (lf 1035926877858742324) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638307581975) (lf 134700241190934) (lf 34638307581975) (lf 34638307581975)) (node (lf 1603338648727093284) (lf 747682204297248794) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3277145)) (node (node (lf 32437673631771) (lf 8265096218100487585864) (lf 32437673631771) (lf 32437673631771)) (node (lf 15235326147) (lf 138000118693930) (lf 15235326147) (lf 15235326147)) (node (lf 679987) (lf 7382745144) (lf 679987) (lf 679987)) (lf 1117019159478976523)) (node (node (lf 11208532131) (lf 116556689178708) (lf 11208532131) (lf 11208532131)) (node (lf 15906480325) (lf 6493929528659879837704) (lf 15906480325) (lf 15906480325)) (lf 8523735103) (lf 963853891597418520))) (node (node (node (lf 221195) (lf 8634058105779951190060) (lf 221195) (lf 221195)) (node (lf 8707709974640019669132) (lf 134699301781512) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1558297154224275482) (lf 76972793872396) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3506485)) (node (node (lf 7822230218758660702340) (lf 918834387058524214) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 66524279136309) (lf 137999044657178) (lf 66524279136309) (lf 66524279136309)) (node (lf 15503999142) (lf 765702102512386084) (lf 15503999142) (lf 15503999142)) (lf 3408231)) (node (node (lf 1286173) (lf 8486529204579442917448) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 16442392632) (lf 125908377182403) (lf 125908377182403)) (lf 1728691) (lf 702645112269930520)) (node (node (lf 15369347237) (lf 1026938371241181270) (lf 15369347237) (lf 15369347237)) (node (lf 5839151123) (lf 792708307113869320) (lf 5839151123) (lf 5839151123)) (lf 3350935) (lf 83571340345368)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8633977032190565351452) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637129) (lf 1117012562812010586) (lf 11879637129) (lf 11879637129)) (node (lf 1098995421161226388) (lf 5682263784414951669772) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162391)) (node (node (lf 9961448981879765155846) (lf 819754095744565300) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 3557187603) (lf 134699570216972) (lf 3557187603) (lf 3557187603)) (node (lf 12913288357932669026334) (lf 81370169147412) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3195205)) (node (node (lf 31337759301653) (lf 100064014762038) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685107373) (lf 1130507971080994852) (lf 12685107373) (lf 12685107373)) (node (lf 1630363545429098538) (lf 792726999885283370) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3473785)) (node (node (lf 8117414157133615939724) (lf 1026932872743518284) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027736550504384708614) (lf 16845045830) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16577781943) (lf 8633895965198249279512))) (node (node (node (lf 2483200005) (lf 1035913683719208988) (lf 2483200005) (lf 2483200005)) (node (lf 129205167038635) (lf 9150639028225121796196) (lf 129205167038635) (lf 129205167038635)) (node (lf 135254360342678) (lf 675616915825278988) (lf 135254360342678) (lf 135254360342678)) (lf 3178785)) (node (node (lf 12013723795) (lf 9150548929844295155764) (lf 12013723795) (lf 12013723795)) (node (lf 1387139475112869908) (lf 134700107087892) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 15369789603) (lf 82468070162454) (lf 15369789603) (lf 15369789603)) (lf 3391821)) (node (node (lf 48932092911641) (lf 1008908579568877626) (lf 48932092911641) (lf 48932092911641)) (node (lf 12819243169) (lf 137999850209318) (lf 12819243169) (lf 12819243169)) (node (lf 69826572574823) (lf 107758045659192) (lf 69826572574823) (lf 69826572574823)) (lf 1053944574500093963)) (node (node (lf 10625756950164884652056) (lf 1008922872280514644) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 50032947060803) (lf 5460866824533992112136) (lf 50032947060803) (lf 50032947060803)) (lf 2056429) (lf 8043735262827291246616))) (node (node (node (lf 581639) (lf 819749697698054188) (lf 581639) (lf 581639)) (node (lf 1351106279510409228) (lf 1130484879457419272) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 66526426865689) (lf 792710506137124876) (lf 66526426865689) (lf 66526426865689)) (lf 3440941)) (node (node (lf 117110136283283) (lf 1053941277307781172) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407757334) (lf 137998776221718) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1099004218327990436) (lf 84668301492250) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490139)) (node (node (lf 50031738740763) (lf 954873080621727816) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412161093) (lf 138000521019440) (lf 46734412161093) (lf 46734412161093)) (node (lf 2007267) (lf 107759119564868) (lf 2007267) (lf 2007267)) (lf 128651317035015)) (node (node (lf 15235113123) (lf 8634058128869695373398) (lf 15235113123) (lf 15235113123)) (node (lf 121509793800333) (lf 675614715594063880) (lf 121509793800333) (lf 121509793800333)) (lf 1040497) (lf 1008889886931681304))) (node (node (node (lf 42334217805837) (lf 8486529189186280128556) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 137997836861448) (lf 7449485359) (lf 7449485359)) (node (lf 1126020867820241050) (lf 76973196771340) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3178809)) (node (node (lf 47832447000599) (lf 954863185017077814) (lf 47832447000599) (lf 47832447000599)) (node (lf 1405189058262908952) (lf 137999044952090) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 62129454243941) (lf 90165859516452) (lf 62129454243941) (lf 62129454243941)) (lf 3342697)) (node (node (lf 18143888187405) (lf 1026930674659786824) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111478853765) (lf 16442523704) (lf 117111478853765) (lf 117111478853765)) (lf 2007253) (lf 6715389545532692463640)) (node (node (lf 125906229502117) (lf 1117010363386036310) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295916691) (lf 74772696727560) (lf 14295916691) (lf 14295916691)) (lf 3227913) (lf 774704905331245084)))) (node (node (node (node (lf 1335443) (lf 954848890426392604) (lf 1335443) (lf 1335443)) (node (lf 96768164659336) (lf 1026943868799320160) (lf 96768164659336) (lf 96768164659336)) (node (lf 52232775721031) (lf 6272559594774731063308) (lf 52232775721031) (lf 52232775721031)) (lf 3293463)) (node (node (lf 2214731785) (lf 837768495193604148) (lf 2214731785) (lf 2214731785)) (node (lf 12550840499) (lf 134699570495500) (lf 12550840499) (lf 12550840499)) (node (lf 15101304993) (lf 81369766641684) (lf 15101304993) (lf 15101304993)) (lf 3227975)) (node (node (lf 48930482233367) (lf 8634031091878768312378) (lf 48930482233367) (lf 48930482233367)) (node (lf 1548445) (lf 134701181108260) (lf 1548445) (lf 1548445)) (node (lf 137454793089194) (lf 93465870794794) (lf 137454793089194) (lf 137454793089194)) (lf 3416479)) (node (node (lf 2214846487) (lf 1117004865827897420) (lf 2214846487) (lf 2214846487)) (node (lf 40136939708425) (lf 16845226054) (lf 40136939708425) (lf 40136939708425)) (lf 8121032793) (lf 7896044216647034552344))) (node (node (node (lf 10000343173) (lf 1053928083168247836) (lf 10000343173) (lf 10000343173)) (node (lf 128655344107691) (lf 1117018060370149476) (lf 128655344107691) (lf 128655344107691)) (node (lf 48934106603545) (lf 693631313126834188) (lf 48934106603545) (lf 48934106603545)) (lf 3293473)) (node (node (lf 7748434236364146507923) (lf 9150593965840568942644) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098981675319574676) (lf 134700107415572) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15772442819) (lf 82470754517014) (lf 15772442819) (lf 15772442819)) (lf 3391829)) (node (node (lf 84122774184073) (lf 1035930177333149754) (lf 84122774184073) (lf 84122774184073)) (node (lf 104466222547104) (lf 1130507971483648042) (lf 104466222547104) (lf 104466222547104)) (node (lf 62129856913457) (lf 6979895352) (lf 62129856913457) (lf 62129856913457)) (lf 112158642372619)) (node (node (lf 15100813469) (lf 1026937270790029396) (lf 15100813469) (lf 15100813469)) (node (lf 12175328511995280900106) (lf 630578718380752904) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 2007261) (lf 9150539907251877609496))) (node (node (node (lf 9740205138888510980100) (lf 8486403088396713525292) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 1130493675550572552) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426767385) (lf 76971719983116) (lf 66526426767385) (lf 66526426767385)) (lf 3178801)) (node (node (lf 117108257235077) (lf 7527109351664846848054) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505322647) (lf 1130493676758532122) (lf 135802505322647) (lf 135802505322647)) (node (lf 61029942616135) (lf 747685502832132128) (lf 61029942616135) (lf 61029942616135)) (lf 3514795)) (node (node (lf 102814874558611) (lf 963880278936961096) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042086981) (lf 138000521297968) (lf 55531042086981) (lf 55531042086981)) (node (lf 2023651) (lf 7382827096) (lf 2023651) (lf 2023651)) (lf 136347898544139)) (node (node (lf 10773132750418740527108) (lf 8412724221582542372950) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1843401) (lf 720650710928326664) (lf 1843401) (lf 1843401)) (lf 925793) (lf 1026904285441196056))) (node (node (node (lf 81000834017453136196747268) (lf 8634112148975479734316) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4228243495) (lf 1130484879725854732) (lf 4228243495) (lf 4228243495)) (node (lf 14832853197) (lf 693635710233821204) (lf 14832853197) (lf 14832853197)) (lf 3309881)) (node (node (lf 84023517546408279781031942) (lf 8486484158687564480566) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814629418) (lf 1130500274231050272) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 62129454243913) (lf 792724797640802342) (lf 62129454243913) (lf 62129454243913)) (lf 3539307)) (node (node (lf 88521223397525) (lf 1035937873914544200) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907840311429) (lf 138001460576318) (lf 125907840311429) (lf 125907840311429)) (lf 8121147479) (lf 9150359763266782461976)) (node (node (lf 56628540203047) (lf 8486511200076538052698) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698569923) (lf 855758701897170952) (lf 14698569923) (lf 14698569923)) (lf 3178765) (lf 8633886960198017777692)))) (node (node (node (node (lf 1089541) (lf 9150548916650155622428) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 1117015860944175200) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215151174) (lf 7231790286609372577804) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195163)) (node (node (lf 1543675923) (lf 9150503893848021368884) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 1130491477332590612) (lf 12282388643) (lf 12282388643)) (node (lf 7181475939) (lf 720658407509721110) (lf 7181475939) (lf 7181475939)) (lf 3408201)) (node (node (lf 18143619751945) (lf 9150548933142830039098) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 134701314932774) (lf 1564735) (lf 1564735)) (node (lf 15906726093) (lf 96764003024944) (lf 15906726093) (lf 15906726093)) (lf 94565516541963)) (node (node (lf 6375596059) (lf 8265105231896812109908) (lf 6375596059) (lf 6375596059)) (node (lf 57730333745221) (lf 16845095000) (lf 57730333745221) (lf 57730333745221)) (lf 13872496543862660726840) (lf 7822320290746845429784))) (node (node (node (lf 11074117765) (lf 6715425585324827770924) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 126452293828710) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526426882121) (lf 738667308461096972) (lf 66526426882121) (lf 66526426882121)) (lf 3227943)) (node (node (lf 46732801155093) (lf 1026919678603984948) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 1130493676490096662) (lf 1499191) (lf 1499191)) (node (lf 57731139018789) (lf 82470352125974) (lf 57731139018789) (lf 57731139018789)) (lf 3359063)) (node (node (lf 87971199107220) (lf 102263038017594) (lf 87971199107220) (lf 87971199107220)) (node (lf 4765294659) (lf 138000118513706) (lf 4765294659) (lf 4765294659)) (node (lf 974931) (lf 7382581304) (lf 974931) (lf 974931)) (lf 1117015860944044043)) (node (node (lf 2617548835) (lf 9150621005030519259220) (lf 2617548835) (lf 2617548835)) (node (lf 182524098199564) (lf 666607517547266056) (lf 182524098199564) (lf 182524098199564)) (lf 1810621) (lf 8412679151501408124952))) (node (node (node (lf 13490004101) (lf 8486466138791496826924) (lf 13490004101) (lf 13490004101)) (node (lf 6936768500368374268044) (lf 134699301666824) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1794139) (lf 882782498684698636) (lf 1794139) (lf 1794139)) (lf 3375413)) (node (node (lf 117110136283269) (lf 837769593765707830) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107986125593821334) (lf 134700509626394) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 61029808136231) (lf 87968312655904) (lf 61029808136231) (lf 61029808136231)) (lf 3457381)) (node (node (lf 119857237680274) (lf 8634085142770878251080) (lf 119857237680274) (lf 119857237680274)) (node (lf 117111478853827) (lf 16442245176) (lf 117111478853827) (lf 117111478853827)) (lf 2056403) (lf 7379400274593406222360)) (node (node (lf 125905692565667) (lf 9150593984532266614870) (lf 125905692565667) (lf 125905692565667)) (node (lf 5839167571) (lf 747672308692598792) (lf 5839167571) (lf 5839167571)) (lf 3252619) (lf 1053925883205468184))) (node (node (node (lf 112160656171140) (lf 1053936878321745964) (lf 112160656171140) (lf 112160656171140)) (node (lf 62125695672337) (lf 1130493675819008012) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101304989) (lf 720657307998093332) (lf 15101304989) (lf 15101304989)) (lf 3506491)) (node (node (lf 100065759912082) (lf 9150611981338590085174) (lf 100065759912082) (lf 100065759912082)) (node (lf 105015911276699) (lf 137999447277600) (lf 105015911276699) (lf 105015911276699)) (node (lf 66527500738633) (lf 91265371144230) (lf 66527500738633) (lf 66527500738633)) (lf 3391859)) (node (node (lf 88521223348365) (lf 1117002666804641864) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412634141899923931268) (lf 134703328313412) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8523800631) (lf 8043591147639215128600)) (node (node (lf 10847144912193109417990) (lf 1026940570264436826) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933972254741) (lf 74772696842248) (lf 48933972254741) (lf 48933972254741)) (lf 3211535) (lf 819740901605031964))))) (node (node (node (node (node (lf 286739) (lf 7822320292945868685340) (lf 286739) (lf 286739)) (node (lf 126456052375714) (lf 1053962168028708954) (lf 126456052375714) (lf 126456052375714)) (node (lf 121510330671253) (lf 74774173384712) (lf 121510330671253) (lf 121510330671253)) (lf 3178773)) (node (node (lf 253969) (lf 1116987274044571692) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 134699570102284) (lf 1466419) (lf 1466419)) (node (lf 69825498701915) (lf 792714904183635988) (lf 69825498701915) (lf 69825498701915)) (lf 3350935)) (node (node (lf 1253401) (lf 9150639002936354357302) (lf 1253401) (lf 1253401)) (node (lf 9224218816401005428890) (lf 1130496975964553252) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1925227) (lf 91265371258918) (lf 1925227) (lf 1925227)) (lf 3375481)) (node (node (lf 6936696433977169445004) (lf 9150539935839179931724) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027664485213765386246) (lf 138001863524420) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16712130775) (lf 810731504266543128))) (node (node (node (lf 1409392645) (lf 1026906484464451612) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 9150621013826612281444) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 135254360342678) (lf 666609717644263436) (lf 135254360342678) (lf 135254360342678)) (lf 3473693)) (node (node (lf 12013707411) (lf 954862085505450036) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 134700106973204) (lf 29140480991253) (lf 29140480991253)) (node (lf 15504023779) (lf 747680007421476886) (lf 15504023779) (lf 15504023779)) (lf 3260747)) (node (node (lf 48932092846101) (lf 981886981804605498) (lf 48932092846101) (lf 48932092846101)) (node (lf 12819316918) (lf 137999850078246) (lf 12819316918) (lf 12819316918)) (node (lf 1067481769849749676) (lf 104459510726712) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 98964502642699)) (node (node (lf 53328528777241) (lf 8265123246295321624660) (lf 53328528777241) (lf 53328528777241)) (node (lf 12101532535098123517960) (lf 16845226078) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 2056427) (lf 9150485864056349065240))) (node (node (node (lf 73735) (lf 9150395803058917769260) (lf 73735) (lf 73735)) (node (lf 1351106279510458404) (lf 136347898544240) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 53332287332377) (lf 7231871351402665394188) (lf 53332287332377) (lf 53332287332377)) (lf 3195179)) (node (node (lf 117108257235091) (lf 9150620987438333214772) (lf 117108257235091) (lf 117108257235091)) (node (lf 93694038668630720082395158) (lf 137998776074262) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 130307497435301) (lf 765696606430642202) (lf 130307497435301) (lf 130307497435301)) (lf 3359067)) (node (node (lf 32437539397651) (lf 8634031099575349706824) (lf 32437539397651) (lf 32437539397651)) (node (lf 124258908405955) (lf 134701986021424) (lf 124258908405955) (lf 124258908405955)) (node (lf 1666396739890462770) (lf 7382827064) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 126452293746699)) (node (node (lf 11476967587) (lf 1117009264277127252) (lf 11476967587) (lf 11476967587)) (node (lf 13758931085) (lf 675614714654539784) (lf 13758931085) (lf 13758931085)) (lf 8523604031) (lf 8265123213309972791320))) (node (node (node (lf 352267) (lf 981879284283686956) (lf 352267) (lf 352267)) (node (lf 8707709976289488437388) (lf 137997836664840) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1558295504352788506) (lf 76973196525580) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3522869)) (node (node (lf 7822230220957683957892) (lf 9150503894947532996662) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524279136281) (lf 137999044771866) (lf 66524279136281) (lf 66524279136281)) (node (lf 135255434215590) (lf 765702103586127908) (lf 135255434215590) (lf 135255434215590)) (lf 3457383)) (node (node (lf 18143888236565) (lf 8634103157169387765832) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747322053) (lf 16845045816) (lf 117111747322053) (lf 117111747322053)) (lf 9224480056518695862450) (lf 9150287705672744402968)) (node (node (lf 12148056197) (lf 1035945569556414550) (lf 12148056197) (lf 12148056197)) (node (lf 14430150867) (lf 855758700152291336) (lf 14430150867) (lf 14430150867)) (lf 3514795) (lf 1116976278928293912)))) (node (node (node (node (lf 1204357) (lf 900805694897848348) (lf 1204357) (lf 1204357)) (node (lf 11879620745) (lf 8634103170363527299168) (lf 11879620745) (lf 11879620745)) (node (lf 9003002017000365523092) (lf 5903624713299868942348) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211543)) (node (node (lf 1140957193) (lf 819754096684089396) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 137998105100300) (lf 3959873587) (lf 3959873587)) (node (lf 12913288357382577635358) (lf 81370840236052) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3342661)) (node (node (lf 48929945346069) (lf 1116992771602710582) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685107357) (lf 134701180829732) (lf 12685107357) (lf 12685107357)) (node (lf 1630363545428901930) (lf 93464394399786) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3539321)) (node (node (lf 8117414155484147122316) (lf 9150611993433217990732) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1646665) (lf 16845094982) (lf 1646665) (lf 1646665)) (lf 16577650871) (lf 819738702581776408))) (node (node (node (lf 4630683653) (lf 9150620974244193681436) (lf 4630683653) (lf 4630683653)) (node (lf 129205167022243) (lf 1053967665586847844) (lf 129205167022243) (lf 129205167022243)) (node (lf 53332287348821) (lf 675616916899020812) (lf 53332287348821) (lf 53332287348821)) (lf 3211553)) (node (node (lf 14161207443) (lf 963869284760207412) (lf 14161207443) (lf 14161207443)) (node (lf 1387137825643986964) (lf 137998642003988) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15772475619) (lf 82469278122006) (lf 15772475619) (lf 15772475619)) (lf 3457357)) (node (node (lf 48932092846089) (lf 8634103149472806371386) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685025441) (lf 137999850258470) (lf 12685025441) (lf 12685025441)) (node (lf 69826438324327) (lf 107759119401016) (lf 69826438324327) (lf 69826438324327)) (lf 1116994970222805003)) (node (node (lf 10625756950164884619280) (lf 9150593983432754987092) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 58829040083011) (lf 5534653800828964536328) (lf 58829040083011) (lf 58829040083011)) (lf 2056413) (lf 8265096191712208519192))) (node (node (node (lf 1122313) (lf 8043618180232095678508) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 1130488177992351752) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526963769417) (lf 792710507210866700) (lf 66526963769417) (lf 66526963769417)) (lf 3457325)) (node (node (lf 99516339658901) (lf 1116991671688364084) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015642841239) (lf 137998776385558) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003074083391570215076) (lf 84668704292890) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539291)) (node (node (lf 85231410240267290920763402) (lf 8265105225299742343240) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530505183301) (lf 138000521052208) (lf 55530505183301) (lf 55530505183301)) (node (lf 2007251) (lf 6308954182) (lf 2007251) (lf 2007251)) (lf 136347495825419)) (node (node (lf 1351717) (lf 981902374027870294) (lf 1351717) (lf 1351717)) (node (lf 1062970472097415308) (lf 675614716802023432) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1040481) (lf 9150593950447406153752))) (node (node (node (lf 80999653353768227677749252) (lf 8634103141776224976940) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 134699302060040) (lf 3154468903) (lf 3154468903)) (node (lf 137453652033690) (lf 5903633724897170210836) (lf 137453652033690) (lf 137453652033690)) (lf 3211577)) (node (node (lf 84022336846697872777953286) (lf 8412679167994082541622) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1405189058262892568) (lf 1130493677161185312) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 66527500755045) (lf 90166933258276) (lf 66527500755045) (lf 66527500755045)) (lf 3359083)) (node (node (lf 1279039888305635348) (lf 8634112164368642523208) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907571875973) (lf 16442572856) (lf 125907571875973) (lf 125907571875973)) (lf 2007221) (lf 7822194189957278826520)) (node (node (lf 125905692565637) (lf 117656200806486) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698602707) (lf 74773099380744) (lf 14698602707) (lf 14698602707)) (lf 3260681) (lf 9150359765465805717532)))) (node (node (node (node (lf 1597587) (lf 9150539909450900865052) (lf 1597587) (lf 1597587)) (node (lf 11141415048) (lf 8634112177562782056544) (lf 11141415048) (lf 11141415048)) (node (lf 52232775720983) (lf 6493920523659648335884) (lf 52232775720983) (lf 52232775720983)) (lf 3326231)) (node (node (lf 3288473609) (lf 7822320306140008218676) (lf 3288473609) (lf 3288473609)) (node (lf 12148170915) (lf 137998105427980) (lf 12148170915) (lf 12148170915)) (node (lf 15101296800) (lf 81370169409556) (lf 15101296800) (lf 15101296800)) (lf 3260743)) (node (node (lf 31337759301641) (lf 9150539925943575281722) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058221) (lf 137999716040740) (lf 12685058221) (lf 12685058221)) (node (lf 1126029664987136170) (lf 93465870909482) (lf 1126029664987136170) (lf 1126029664987136170)) (lf 3383707)) (node (node (lf 6375612447) (lf 112158642667596) (lf 6375612447) (lf 6375612447)) (node (lf 57730333745223) (lf 16845094986) (lf 57730333745223) (lf 57730333745223)) (lf 8121032761) (lf 8633913979596758794264))) (node (node (node (lf 11074084997) (lf 1116978477548830748) (lf 11074084997) (lf 11074084997)) (node (lf 1053944578930204834) (lf 1053968764158951526) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 53332287348809) (lf 693631313395269644) (lf 53332287348809) (lf 53332287348809)) (lf 3178789)) (node (node (lf 1220629) (lf 1008905281033994292) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 137998642298900) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15772442787) (lf 855766398478565398) (lf 15772442787) (lf 15772442787)) (lf 3473749)) (node (node (lf 88520954929289) (lf 1053944574903140410) (lf 88520954929289) (lf 88520954929289)) (node (lf 12752126112) (lf 134701583482922) (lf 12752126112) (lf 12752126112)) (node (lf 7584210993) (lf 7382548536) (lf 7584210993) (lf 7584210993)) (lf 1117009263874179083)) (node (node (lf 15100813465) (lf 9150611997831264501844) (lf 15100813465) (lf 15100813465)) (node (lf 12175328519691862294538) (lf 5534689829625983565832) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 2007229) (lf 954846692342661144))) (node (node (node (lf 9740205143286557491204) (lf 9150485875051465343020) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304007577741) (lf 1103475376321282056) (lf 130304007577741) (lf 130304007577741)) (node (lf 103972048137830297584173128) (lf 76972793724940) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3211569)) (node (node (lf 117110136316053) (lf 8043618185729653817398) (lf 117110136316053) (lf 117110136316053)) (node (lf 855784546461073558) (lf 1130494776270176282) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 61029942616103) (lf 87966836260896) (lf 61029942616103) (lf 61029942616103)) (lf 3375461)) (node (node (lf 120409073885339) (lf 9150548940839411433544) (lf 120409073885339) (lf 120409073885339)) (node (lf 97926090784102505085681668) (lf 138000521347120) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2023635) (lf 6346382606463792283672)) (node (node (lf 11611185315) (lf 8486511197877514797142) (lf 11611185315) (lf 11611185315)) (node (lf 15101173961) (lf 720650713075810312) (lf 15101173961) (lf 15101173961)) (lf 3187075) (lf 9150611964845915668504))) (node (node (node (lf 112711552835717) (lf 1035922479812231212) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468967) (lf 1130485979237498892) (lf 7449468967) (lf 7449468967)) (node (lf 14832853149) (lf 693635711173345300) (lf 14832853149) (lf 14832853149)) (lf 3359035)) (node (node (lf 100615582834835) (lf 1008906380545622070) (lf 100615582834835) (lf 100615582834835)) (node (lf 1414164371814629402) (lf 134700912279584) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66527500755017) (lf 882796790993584166) (lf 66527500755017) (lf 66527500755017)) (lf 3285391)) (node (node (lf 88521223397517) (lf 1053952271484534856) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182341) (lf 138001460740158) (lf 125908377182341) (lf 125908377182341)) (lf 8121147447) (lf 774702707247513624)) (node (node (lf 10846928735012479320070) (lf 1008926170815397978) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698569875) (lf 882780298453483528) (lf 14698569875) (lf 14698569875)) (lf 3195149) (lf 810733702350274588)))) (node (node (node (node (lf 872488965) (lf 963856090620674076) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 123153758945376) (lf 32438747504683) (lf 32438747504683)) (node (lf 103367511432038939215151126) (lf 666609715362562060) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3277083)) (node (node (lf 1812111379) (lf 8043735278220454035508) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 1130493676355878932) (lf 12282388627) (lf 12282388627)) (node (lf 6778806339) (lf 720658409657204758) (lf 6778806339) (lf 6778806339)) (lf 3457353)) (node (node (lf 31338296188949) (lf 8412697184591615311930) (lf 31338296188949) (lf 31338296188949)) (node (lf 69823216705591) (lf 137999849816102) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906726061) (lf 96764405678128) (lf 15906726061) (lf 15906726061)) (lf 1116987273641295883)) (node (node (lf 4228112407) (lf 8634040113371674230868) (lf 4228112407) (lf 4228112407)) (node (lf 48933166948361) (lf 16442523736) (lf 48933166948361) (lf 48933166948361)) (lf 16712122612) (lf 7896107267041817853976))) (node (node (node (lf 13221601413) (lf 7822230229749414133804) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 1117019159881777254) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106505241) (lf 7231862344203410636812) (lf 48934106505241) (lf 48934106505241)) (lf 3260711)) (node (node (lf 46732801187861) (lf 9150611980239078457396) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638441930791) (lf 1130494776001740822) (lf 34638441930791) (lf 34638441930791)) (node (lf 1603338648727339076) (lf 82470754779158) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3424599)) (node (node (lf 87971199107208) (lf 1116994970625966138) (lf 87971199107208) (lf 87971199107208)) (node (lf 5033730115) (lf 138000118562858) (lf 5033730115) (lf 5033730115)) (node (lf 974899) (lf 6308954168) (lf 974899) (lf 974899)) (lf 125351842578443)) (node (node (lf 2885984291) (lf 9150639019429028773972) (lf 2885984291) (lf 2885984291)) (node (lf 1495237412451287052) (lf 5682272789415183171592) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1126034063100707004) (lf 8634040080386325397528))) (node (node (node (lf 13490135177) (lf 8634040091381441675308) (lf 13490135177) (lf 13490135177)) (node (lf 8707709976289488486564) (lf 137997836550152) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232909840411) (lf 882782499087351820) (lf 52232909840411) (lf 52232909840411)) (lf 3391797)) (node (node (lf 6641530511650192507012) (lf 9150422830154240180278) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1107989974220062870) (lf 137999044509722) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 108203214782563847118798918) (lf 87967910264864) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506533)) (node (node (lf 119859250954395) (lf 1008916275210747976) (lf 119859250954395) (lf 119859250954395)) (node (lf 125907571876035) (lf 16844898360) (lf 125907571876035) (lf 125907571876035)) (lf 2056371) (lf 7822122132363240767512)) (node (node (lf 125906229436579) (lf 8486529212276024311894) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107603027) (lf 7231871349203642138632) (lf 6107603027) (lf 6107603027)) (lf 3285391) (lf 9150638986443679940632))) (node (node (node (lf 112161729912964) (lf 9150638997438796218412) (lf 112161729912964) (lf 112161729912964)) (node (lf 1369121227842879504) (lf 1130494775330652172) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14832804045) (lf 720657308937617428) (lf 14832804045) (lf 14832804045)) (lf 3522875)) (node (node (lf 117657945956498) (lf 8634112154473037873206) (lf 117657945956498) (lf 117657945956498)) (node (lf 105015911211163) (lf 137999447310368) (lf 105015911211163) (lf 105015911211163)) (node (lf 66528037642313) (lf 91265773797414) (lf 66528037642313) (lf 66528037642313)) (lf 3473779)) (node (node (lf 121506840682645) (lf 109959619412040) (lf 121506840682645) (lf 121506840682645)) (node (lf 8412670170696942895236) (lf 134703328460868) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7986798679) (lf 8412526029114077249560)) (node (node (lf 88859811120685952352403462) (lf 8634112174264247173210) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1531272257522516036) (lf 74773770584072) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3244303) (lf 9150404801462079504412))))))
set_option maxRecDepth 524288 in
private def p24289 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x297a526c55d0ab6293454fc03300fe006c1e3834686772b5454f833a803b007454f8b0b047a2b6c0cc8ac296172b640cc8ac0953f2af40cc8ad4803b16c42d6825f0672213c2af854b05662a7c00e8ad50677019419d4a9f95b62c245618b49154a0284307484f82fa36ca307c0490552043417580ef1bb219b200ec23d15b22b0459980490142183c03d801d007600cc551884f14b1183e2d3817d03622a8c154810d0f021e0c2958786867716c42d6825f0abe15745848abd15aa2c1c58580490142376c03f807b077205f405a8a9f0036043419d80ef1622183c28485db0d460ed26edc049003a00ec0198a9f14aa213e086884e9bb31c443064dd78092008c04a81111b7301440468db90bd1375629a8b428c3f1bdc30f4daf8b56080419343af8b56169c6e041d58b6216b42d585a703aa0ebc0458daf1ba3097c6e0c1c9047136be14281d48c6f2e8c316408b875e2c5c59781bd0096075411d85ab0c6e021c0458dc116060cb45ab8dd1064d18de0ea8637050a2d5a31bc3af162e2cbc0de81d5047616c42d685ab0b4e157c2ae855304f609ac12f8239002a369c576806510b2026404b8b0314e60c9c5b882dd0c6e369621180fe90b309ac0258dbc8c6f012c083813715a218dc161819910b121c60cc80ee875f21c46d78b031ba62bb46db82bd03aa09545ab83af14e6025c0238253168a09a4033823b1b4a175c31c8dbd1b8a066459782d115a1374e0bb88669b4b025c6e9498b8042048c02843af8b560c9c43881d504aa2d5c01e8daf1606082c5978253168a0704025826900ce08ec2af85530a960af416e813703ee018431d864103ca176c2f08bab0b423694323869904520e3c02583d117362e544c583af09b20e226e9c65504fd374615e827f1b0207da6e1c7110c7136be0d2887103aa09546b6c5b106711876389861c90e3075414286a78b6216b42d585a704c6099c0e3823883ab371c5a28871065a2d5c0ea823f152e08f458b803d00f605dc576816503aa371c5a28871065a2d5c11f8a97047a2c5c01e807b00fe37443534ba38e221a42353c6a717352e1e38985fc8d4f2d5c11f8a9702fa2adc04f806707720f1c5d38b87033a0cfc0a883b30c3e1bdc353487196062e8c4388d6c97472c0c5b8812d174535b66e38b451b6e35b41688b2f04de070415e8b031b8236bc02581f7035218e4388862c9b6b06a40468db90c5936be6b68b030b6216bc0488095152e29cc0198dc900f601fc0c583d1026a01826b6cdb7057a2c0c6e08b710b62157c2a98ad10092044c16e83390c6e03bc30685d70c5a21c40d48095041a29ca438c16510ce36d457648678b5616a40af4865814603f242cc0ef03ee184c37b863e909f025c38dc0ef00a2089630687110bd1088e389860883ab16a40ea88591b922bb46e38b450b56213c2d388650446089438d8dc300ce0c9c15e82d1165e07dc31d863d0bb6177430e86a30bfe02346d7832d1606024404a8db5152e29cc0a88033001201fc5cd83b9076521660ea885910e216ac2d4855f0aa60c9c16e820510c6219c2768baa83ab16ac0ea885910e2157c2a983271ada0b746e48aed1ba337445d34d6d8a96081443d8bab09de35b20eacba703aa37245768dd188be2e6a6d7c5b116ae0ce40498097152e29cc019813700c20f4403f4637813602846d741d5974e2b440248dc310b216c42d585a90abe152c2458b9b08be2bb40b18dc7001e005404d80a5168a2adc19382bd01ea2dc415a860d03e2175c58b8637037e0aa401681d49b9f18540e081f71b9b17843204dcb8c8202342f086029b9316ac2d48dbe9b8f16ac2d382349b8316ac2d48193032a37026e1cdc3174d37160e081f69b8716ac2d481a1033a37065688aed1b7f02ac0b14dbd84fe02346ddc6551b731c442fd4db78b560c9a6dac16502ce05a455b8a971b6700ec03d4da58ab6154c6d848598aa6152c5d18da510b2167c5d58857072e2e526d8c20509c536be6d38aec90d336b444348598b5a16a42d3855b0aa6152c264859f06d221fc434885907622e6a6d6c5cd110536ae2d7855d0a960dac20447778eee17343b94da983d226426d3c5ab0b52058a6d2cba316e2166c5d54da38ada0d9c23f84089b37366c33b4da181f20b726cfc14b02dd197e38a865e9b3b15bc14982b48b1316246cb46698e2e19a26cdc7170cb921ce1ef84008d8f03b416446198d8e1c5c31145e78bce1862438c8730b9616944384d998e2e1b1a6cbc5690b3d107620e86b30d7b1c5c35e4d95855a189631286618e1619826c9c3e108c9107e2c1843b01da107a6b2c55b0a9a35926c8c56b099216e42044d8f886236361ee83fe9b17003c00b837a9b130c1c6c3c1c70465361623c81b8932315bc18882b2931f04cc4c6c0a301bd262e4c5898d09da13e44c9498d932a13bc4c8498b931e2634279898a9b070a046c0c6390e221952183c5ab060d35fe18985be9afb04e40304d7b8d2e35e637b86129aef0c2c14a82b29aeb15542b084269ae704dc0dc4d71814603826b7c5ab127d16962b485a49adb154c2d088869ad7169c2d58938885710ac2ab84249ad312542df4a6d94d2117c5364d67875201826b2c3151ac7120c2df4d61839208c26afc3b10a1d1b6638a86d89abb11ec2df40b3816605726adc3eb07da006a6acc1c9040d355e24283e108c5) (q (ReplayFast.packedGroup 6 0x2d322f0c5ab0b4e2c2451b408584a6019c00e8b551b920754420826d010a2b5c0e08b8d0c76176c32382290baf1424572408584a6021400e8b550aa6156c2758dc903aa210413686a710aa1a442f085d690ab14d45cc46a78b4e142429b8a368baf2c945348b8d012e360a2d1c253003a2d542a9855b09d637240ea884104da1a9c2d185d700ce29fc53c8a7b171a02640c98dca8baf08fc2eb45a3810a21042d1855d0aa6025c0498a4b026e01840078da48b471a9c1298085003a154c2ad84eb1082168c0ea45d78b4e21d443d852b14ed168e5aa8dc904da16a42ae85530a96175c11f886310f621542d1842310f22174245843d1739175e0338a7f14f22a4c5c08b8c84a700745aa81d5108209b4547825316322ce452c8097170a2a0c59685d6970b2a3c5c24b51878e2cf601f807e965b0e6459e42538b56169c11a82530d4d2a3e04285b10b56169c54782390022018409b8338951f021400e85530ab613ac6e481d510822b642f08dd50d2129b6019807a90ef16ac2d389350a5624c2348c5ab0b522804499814b105917862d885af0bc2018409b8135031517862d885af006600d40c74085803a2d542a9855b09d60754420826d071e02143538dc70bc22a0c58c8b390126175c52c805f0b5e15742a9854b07522d0c2cf8b3d081214d44dd87db089a28ea2ebc01f109201540fc85e90016175c34883888bc30214353838f003a154c2ad84eb03aa210413685a70bc229b4547823f10ea21ec2958876951f2d5453f8a8f149621245c64a6d80be2cb22f0c0970126377c5254085871e00742a9855b09d6372442081d5010a094c3078b8504da16a42d385e1012e293c5348a6d0a1227fa2f0cb550b5616a42d385e116462b8c5c48b8d0a1218f449889ff0bba053458945e197422e3432088490bc229a434c8b50974316ac2d485a715ae2c942848341126227fc1c4814d0bcb1a6c04685e50c09212631c86410bae17842f4869910912e1600e825316aa0754420826d1632296404b8dc915b2183c2d58327057a07f459f8b818c7a06742ee8b138bfe0232129c5ab0b4e08d4129821095eb02342fd85ff0bae17742f486951093212402a4085803a154c2ad84eb03aa210402f8085165a017c420801d03aa16ac2d383a9162614d457a8b429627154c2a5859f0b5e157420485ad0ab613242d585a70fb628944dd8a3b089a2cf45d08b81046a12f41298b12965b0e3c5aa85530ab613ac13685af0aba152c1d484090b3e2cb429a87db1bc226ec51d8655089a175c593863917192cb65aa8b93170a2cb419e8b8d0712378e32086d30d3137862d585a7146e24cc110828096ab012c0268b22810b00742a9855b09d60754420808504da377c6f08b551bc537960dd82389bc7017c01985b10b5a157c2ae855b0aa6152c1d484c90846040c07f82bd002a028c0fe8213056a2c6412981f09bc316ac2d38af5167d377e042838f04da377c5948b8d0c722dac5ce8ba50bae166c29a86e90a09377e042826d0aba154c2a58b55171a2c8c59685a1164e108c58f859b082a27a25c6c1c103f12d56042838f0c7219042eb85e10dd21a645aa8b5f171a2e4c2cd85350a092d561c7838907160cf420a83a917012d461a08388969b0ee403f4b09844224ca583c34108360e3257ac23504a6084a544c015047129f66e98af490bf135c5aa4841803a2c6c0ea85a70aa6152c5a486570b422d5426b8b510b3628fc51c852b1475195e2ad855309c519160878b50803b07542d5801d160e210419382d10c8a2b0c0d08b528c8b16c419c808704e6019c42f823f04fe195432b85d70bb619142fb884310ce05d40b2806f0006009c1148509155d29de2d38877169a21f242fca7703422a4a420c1d5160e09cc033801d0d4e16ac19382bd05a208145848841151229dc42f823d14fa082c6ef8a4a90bf29dc2d3855d0aa62a4c5488a8f085a142420d885e96132c245424b4d8a5e2212584cac3169209cc0338b4d1612296a5a6c049003e023c08b8db896132d4c561855d0aa6082c5848b5504822d34216841b09aa2172420c067047e024c4204b07803a1a9c6e381d516622a0c6f0809300c609b42d5832716660af41688ac11082377c1218a5904162c1a6f0c01d0d4e371c2d5832705a22b040d08b3e8677028419d4ddf8092025c08b808d0bf617fc2eb85dd0bd218446eec051000203ba6edc06f04fe36be2fb8b0b8e26195a54fc5ab0b4e2374426822112090cee19d808c94cf1c143084a4d8c22177e38285fe867718046bc80ee803b00741d781d50b6216ac193833905a2374c19d823b0bbd196e2f0865a8bbf177c421c84315d2068455c48438332067456745df857a210c56d8ac3014201245a48b4d0416296c5aa811709aa0e6c077860d0c26175c2ef85e90d2e015c424c0050711210e3078841012e16a41058205149e299c5388a6d0a6a1354500484184da36f4024804d1595183e032806715b10cee0e2803d0b6216b42af855d0ab6152c03f884f056a02d40f8801b06c6132200ec3af03aa16c42d685ab0abe15742a5825f1b5e0c9c15e82d105660ce46e9884f016a007419d884110860aa45998ac716922b7c139860e9087157c2ae80b5154a2a6454d826d0c1f066430748418b4e212442182050a5e2102307c0650aba156c02480a11b7a025c526860f153e) (ReplayFast.packedGroup 6 0x157c2a98dc905b6236c2d489231ad616c42a5833302c6057c05281b503620ad449487971126121c1718b6a835b00b40d68a74843f074449741ad8476371c0d68ad915b608f411f8ad514f200f42d385ab00f62b7c2d88339036218243cb41ad8b4e16ac2d885a91b922a3c54e815f15862a945a48339021a06c43cb402d8b62152c2af8553005a19dc38b864b0cba0a440d68dc91b6e2a3c16e82b5010a16a42d5815f02ca36dc1028a9d151e37242d885af0a96156c2d685a7065a08241068191099601ac0ea860d1192087c0e88a230a5a28aa10fc28b157a091415582af15de2954024819500ce087c08680951b6918362d388cd145e074412641ad85222b7c0d6860d065a230c569460d95be08ec6e38ad90b622b6c11f8a79067218264278a9b024e2b9a0d6c5a7035a08ec1488dc715b21f84304832d15b608f411f81b115aa168c53c46098b4e06b4304874d0476371c56c821f15be183456b8dc50c721c4433682ed0c1f1744521460d8b62152c2af855b0b5a169c6b682090c1a2b520d6c23b0522371c56c821f15be183c304878d047a090456d8a79065a2b4c4458ab9108201240d686d30c82371456b820d1bae293a0d6cadf065a2b4c55c81130092210430a863514ee00ec03d81650b9e06b2445cdc715b216ac19382d115ae012c6e286390e2219b444588c3825a2b9a445c5cb05d91e3611d82911b8e2b6410f8adf0c1200b433b87170cba16ac56a878d064e0b4456b804b1b8a190436985f1010a0cb41078ad3149e04a404a8b0900a20a2c01082ae8f1b157c2a985ab064e0b7410480848c0f0a2c15542918c12181c570823b0f020a4459a46098c0e0af43048dc91b6e1e3456447818b4e16ac3c0478d857a36dc11d85b10b4e16ac5ac82c306660cc459082091ba608d45868a8b04822cd2304c2bd0c0e16ac1938ae08c0f18243034781846e00546d346078c0e0c7411d85b10b52157c2a985a70b561e046e482db0666058c0af8235014a06c45608b330f1a2a8a016c02d063a181c17d828f05161e046e485b10a9616a42af85530b4e16ac16d888b056a02940b147818476169c2d5823515b1181e18e86070f0222ec2a5855f0aa6169c56f8a7504120b642d08aeb1186241a53ac5b10661230e2cd8ae6917708ec2d8854b0abe156c2a985ad0b4e2b541208a79056629d416c82050b422bac2658a6d1176230c27788ca94db2b7c11d85b114d929d656f85b10b4e222c536c3330552213c54d460d85661832484c2d904120cc23c0c607063e1e043fac31d0b620cc456f8209057e2b5a3c0c54b0abe156c2d685a715aa2644306c8cd03a2132c51746078c0e182618f85a70a96154c52185a10ba22912303c31d05233724148823b0abe154c16d85cd153d0a462af85530b4e0b6c484402d8b62152c2af85a705ee0be4148828f0516087c01688cd056a0acc5478ae10c0e2c245274607847616c41078adb047e29e44278338805b08ec304802d1192293c306860714f2090411f8ad5041e2b6a306c23b0f020cb456d823f14f2183453647818b6216bc2a5855f0b4e1e040c582b514da29d43fa47818b62152c2af85530b4e16ac1938339041a083c16e82b3026a1e02306c5b10a96157c2d3884f056a06c43c04607806601fc08383d100c100b611d8ae114c237245648b2d151629b45a6817715562bec0848dc9159229b40bb8afb032a2d34555804901de183430987110dee181c31f8b811b8a00b4590820b16192cb6120823f161a083c5a546098b5216ac5968ae11b922b245aa8afb02c6374c0528a8b1556023c085860896ab37245648095022218265aa804700a217a42f587110e2618e43048dc516422e045458241047e2c341048b4a970316a42d58b4d155603040b2815e969b16a42d58b4c96ab16a42d5801f00422a2c5558b4d814a05ec0b04b2d91922c260238adf16120cb4569809502520bac33a86730da61bdc2f8863f00a237140118ad704122b52584c23b15b608fc11e8a7915aa00f42d8854b0abe169c56f8339109e01ec54d82b50362048c3c048c99b922a3c2d8854b0abe154c2d385ab064e0ad416e82051192230c582c52d03a9175e2eb8ad8953b09ec0424a8f814a369a53aca8f153a29d40b38a78953b05b40b48a9a951f2a74569816b14f521064208ab903262aea53bc0ef0142027454d48598b56169c11a823b10b1292e04682531b8928de382863c920b2b045518a5910f7042c07748638c6217b638285ec8bef012c2fb485d8092023452680f490ab1c5c33b4841832a0664569478d821a1e32353c0351af91a462d38909120a14b447f4085810a007413e45f7804201422f0c535050509f62d5855f0aa60b741934085803a16ac2d3827d0109177e59284dd1711021600e80850bc22c922edc7130bed02166e48085003a07542ed8ad709ae2baa2edc1d50bb600742f085090b52169c2ef8b288bc3075404284d709ba2e4a2efc45f0bbb170c50345db810a075400e8b1909ba2ce22d1c03d00f509f611a823903ae084a114c067009607045c682290c761c4c32342538bbe18f20a6c1b5067102166e481d5108200742ad855309d6094c2d180850bc208f411d806716aa09b42d485a70a6a21dc13e822113fe176c046814d15d5176e0338b550bfa17fc2ed85dd0d4618f45c68b23164a2c141a083b5007a))) (q (ReplayFast.packedGroup 6 0x94c0ea4a7f8252014400181f68feb16ac19382bd065a011c0fb8dc5037a1fd2525c695065a2bc458f812903aa01cc0328047011a36d42fe81690e2629fc351862111862c62129c6950b560c9c15e8065008e09dc26e8252940f0a1411a425384a6023249bc19d03262c02425c26f1b891a564258b77033a212c5908065008e2dd45b9887514ce0d0426e808d0bfe1c1434a838907362de2425c875125e066c0328047011a180437b86d100e6156c2a984eb126e2ca4597884b091d24de0cd8065008e02342ff87050c7a01cc2d485a70b5624dc26e892114060bcc18f85c9167e37940ff493783360194023808d00e616a42d58ba70c0624d617985c7124d24ce34989318e261a8a247c5c9091d24be03985a90ab6154c2d38b8f172a13ac2e48a07140614a4505487d9632188453f48779516188459a484b882a2c9a420c08d149a03c2396c1430b56064c4208afb0d370b4419346418b5621dc4994639968a188454b4005808e001402a4279808e09e2301c5ff0e0a18f42fd87110bd22d141d78b2f063a21d402385a70b561a6c0de884b047207dc0838015057a0b1407e8ad0875b2e9c1398065008e16ac04685ff0e0a18441d68b29003a0c9c1968b6b057a0b445808acf02521cb21d6c27300ca011c0e0827989ba2142115c52f126d01ce49a8ba70ab6154c2d385ab172e01cc04a8097011e2c045a98a93065a2ddc3108b3f0a120bcc5c784e1174a1354498414996522e9c2ad85530b4e16ac5c784eb09ba24c2039c935174e2e5c0328143008e16ac0398b7702922cfc139822b16520074193832d16d60af41688b010252210c19d892e845724d45d38149167e09cc0428065008e16ac196832716020af40c98a4a8293019402385a70b560ebc6e38b2904720c9c11d827703760af40fb86410c721b4c38886030caa023413f819316a60cb45804073926a2e9c03983af11762cfa039c935174e01940cd804704f202342fe87130c8e2ca40398b3f0a120bcc0e0822a80e724d45d380650336011c13c808d00e62d4c29b827910f901ce2fe87130bb217ec38885f5126a019402385a70b56188411a8239152608ec0dd801f00e601bc1d68149001929b626c8baa94cf07545bd4073803e01ca517c095012e28bc57f493588be2e6c5338b3b04e60674032804714da023404a809715fe2d3c1968b7505e6172449a4a6d88be2e6c5338b3b04e6067402385ab0bfe1c14308863d15322dd419382bd14da2c94542801c95332e6c17985c9173624d62d385ab1272156c2a9893d0a52138449a45df9736156c2a985ab0bbd299e22f8a67012e023c5a786211521177e27585df12692a16168832d125e222c57f4a778142045c0774a6d808e3712533c45f1736067403280470b4e16ac1d78239164a00540dd81c704ee2c4404680230bf617fc38887050bd218f402881f7020e0af407e8327125e0b145ba4a55812e023c5424a2f865a2d3a4b1cba708362b422eec5dd16e91816302808c91770bcc2d385ab117524be567845f159924a630a8b3504e62dea466c10b01e1232601685d715d9230e28483b68c2b09c430a48bb8a12171449c48938736011c57a464982221922445c1110e5922062fd808c90fb02346dd828290eb21d413b8279164121d6597827516f521be2d48b351676172422f8a0290a3372c0fc45dd8a12177237ec7150dfa151a425c0471095016602380589097008c028469b968a1a6c58b471b8a122e5a30ac2791689001e02386150da619040fb800700061c6a30ac0470be218546ee425384a607f23facaf30d362bba3f0c00d011a2e1c2ec469b838e1f82190c19b00ca0c82342c6870d3518862d385ab04a208d2190c321029e1a1436986208fc3169c2d5824f046d06a643181a88f2f172c5194771808e023c3b8478d82162aa23b8c06f00a61d362f685f88e5b0284077472b8ba6258a364c3e1090a1192113c067044d1ad62d885ad0b4e16ac33cc23904c919de38a86788c93011c04a8195035203bc53386308b4709542d14645865a2b6a31ac5cb1199183638a86c88c13180c04645af95c23724564429195722a3c54c4245958e372456f42298e2a1ad210fc28b055906b614582f6805b022c53a808b005a06b454e8ada835b16c42d485ad0b4e16ac6e48a8f1b4e057c00a83390472374c0d88a9d04c61dc456186451549022e016855f0aa6169c0d6821f011637246db82dd050a081443e8b0510e9022e01681ad0b560c9c016821f035a152c2a985a7050a371c43e8ad9011608142d08aeb10ea13cc43f408b95ae09bc114852d0115087e2d38285110106b6142821f15c206b42a5855f0ab6154c2d685a711020c7c425887d05b208241028aeb099621d4276886e843f37240d685b10b52157c2a985a70b560b6c14283331102212c18f816302be2b245ac80a503622aac0868770835b169c2d5828510a100b62af85530b4e16ac0168d6b048a06b46e48db705ba081449b8b05126106b6122823b1b8e06b42d585a7005a1cb43958ad9043e2b5c13781c104560c9c32482bd0e0a18f46e2421f8b62152c2af855b0b5a169c2d5820915aa0acc265821f112509160d6802d048a2b842d385ab047616c42a5855f046a2b6414887f515aa0acc120889314da29e2148c5a7047616ac11a8ad90abe154c46d88bb04120b62122c5a70b56) (q (ReplayFast.packedGroup 6 0x91400e85a90b56175c0b1809b10ce05940038327057a0cb4310827303a9091604385ab008e16a42d08163151e026c122808d00ce01a41294245800e16ac19382bd008e17ec2ff87110e0a17a4308824501de045c3c64245800e16ac19382d100e6011c148898b0489168604383af0bad021e003855f0aa6021c13e8dc905ba36da13ec097012a001c039864515a5021e003855f0aa616ac043832704fa372416e427d80e62b5c13b8aec810f021c6e4827d000d021e043807315b62b5c0398ae500d221642eb4087800e01cc023855f0aa616ac1968327057a0b740758dc9048a2b9456b8ad300d202342fd85ff0e221c142f4863d1495001e0038b7500e6001c016808716420ebc59a819b8a12299a043c073000e16bc04381a116ed021e0cd8007169601cc2d78ae10b5216ac0b180a51556042c13c85f70bd21c442fd826b00d2011c046400780e600b400383af0bae372442f8007075e175c2d485ab02c602940cd82791b9218540238087159a2abc59d80210216019c6dc4087800e0ebc2eb85a90b56058c052819b04f2372430a804700d20234039802d075e217402385fb0e2217a404385090b422a8a043c5fb0e2217a402385a1156d001e039808703361a9443a872d0b5216ac0b180a504f23724003887503361a9439686950f0201a42d485ab02c6029404d82791b92011c04685ff0e0a184437280690c051b960238ac3154a1fd458d46958b5216ac0b180a50136372434a86e48e5b01cc57146a5833601cc016872d075e175c6e4827910be18542eb85a90b56058c052809b1b9201cc0168047108201a404685ff0e0a184442e86a50a12258c4668ab68d4b011c55186a5167d217642e8ad09083011c59d8acd155e2e5c033810b08362102396c073010e066c43a872d0b5216ac0b180a5013600546e4827910ed180e11d860290ef169c2d5823910ed1cb60398aed15ca2b5c04384dd00d201cc56d809711262baa003cb25159a2abc162810b000d09e604a809714fa29520cdc073005a09e4533819b0a122dd20cdc27903351b960238ad1168a2cbc0cf82c51b9e21ea34ac5a90b56058c052809b1b9201cc016804700d2142458c8aa31582042c16280ef0c261bdc300808d012a023c5798dd3150509e613c83af0bae37242d485ab02c6005434a855b0aa61382310cac10c922bca2ebc073119109e6039802d0b52169c2d58279172a2b8c0b1801504722ce42848b8884f301cc0438875005a16a42af85530b4e16ac13c8dc902c60b8400a809b014a08e443b8095011e175c396850915fe374c54845d78aa6156c2758b3f0e361b9213cc073005a169c2d58aed15ae2b942eb80690c4208e453c81bb011e09e243bc073005a011c43b8067011a17fc382861110f614245928acd0fea2aba43dc04715a22adc3fa8b2e90ef011c027825316322b0403482c5011a2934482485f833e2b44566885d8a122b023fac2c510f51cb65818dd3152d1c6e5a284dd16311b965a28b191582172416289028d4b106c46646958abe154c16d82068bbb09d458c45a18042042c02843ad974617a20cdc0730b52169c2d58ae103362cd2129c0730b52169c2d58ae51676066e5448162810f067c0d18acf1b922ba2039c253010a094c0cd808f012a021c044807300ca011c2d5832d064e2bfc53d82bd0c422be45798afd03aa230c35287050c2218f43fa8af105a229dc55d42538336025c03983ad0b42094c5a945a1875a01cc2d4855b0aa6169c2d08a6716ea2dcc2848b7909c213544ff45a180e60eb42d485a70b560bcc49185a1091a1c6a2d0c0730bba16ac2d4854b0ab6154c2d6820909962eac27085a1123e248427789248bbb0eb403985a90b4e1a5453385dd16ed1a8e5908a670b52156c2a985a709d62dcc26e89fe8d2b16ac2d48073075a0bcc49385a71246156c2a984eb124214bc5978a6d172918e65368b2e875b01cc0cd80970b520eb45a58b5716622d4c1d785c9163618e442f8a028c73066c04b83ad16620ebc32b43ad80e6066c047855b0aa618e443b83ad075e2cfc2988b4309c2135443743ad8336023c43e863900e6156c2a984eb125e13742d485a713fe280c29583ac8337066c042819b14e9180e0238dbc8bfb137c37e86e4875b16a42d38a0b140a14bc5004253969612345ab419b84a60eb40cd872d065a1a521d6c253075e16ac1d685fd065a0c9c15e82d100ca011c59c8b9504e602342ff87050c22222a2fec3ad04a60ebc039853196722e545b98b8f091b16a42d582f30b92249a1d6c48d04a616ac19382d1057a0ebc03981d50bfa0eb42a9855d085a14c22fec48d04a616ac19382d1075e01cc0328047158209cc566808d118624c42fe453180ca16a42d380a1083627344e9853110b9123612983af00ca011c2468929011a17f438986a304a60ebc49b448d84a60ebc0398065008e24a404685fd0e261a8c2468b3514ce230c5ba448d80ca011c04680730b5216ac49a86010dee1b44039854b0b52154c30185c9091a174c2d08a0c926f01cc0328ba7167e230c5cb488b9596222c57e48c38682230a1d6c3ad167d1a560cd819d16ed094e34a832d126e1a540ea806504a62d7c59185ab064e0af40238277011a17ec2ff87110e0a17a431e87f51497011c53f42538d2a07542d585a704a62c941a08a4b04e6281c58c42538d2a) (ReplayFast.packedGroup 6 0x344205483d848a19ea3fac0bf02e11e36329824a8f032154311477185160bea3a6c06900ce1cb23a3c5cb0e8d1cb624e85108e37036c205471787be119a38ac2ff064d1c4e23a846c8e2300fc03e470b8bb61a4a382c34107361c0e1c483ad00a903d6024841b160e35ec07a402d804e01240488701005a37642fa470182da01ba37fc025012e0e8402a46fb895e144a37cc47d03211bde012839507120eb402946f1806601f2377c3ef08d11bb6055815a8dd70fbc373c47108d11b96052817502b512de28d85f8858b12dc16246e3865e213c0be803b04ae095403e86bf08fe15b436a46dd81c21b6e18c82b28dab0cbc2df46d387ce102231fc2570c7d1b4614982b28d9b014c3a680708d8b12a426446c1811e007c02846bf81c203a405382b28d730cf41c346b581460412358c25b06fd16c616185b08c170af40fe45f98952145a060c06f0182182c2fc426184c2175a0d4c01f02d2064c0d443c985160bd20c2c185079201f2357c5690b7d030e1fe80c28d5b11fc2df463f879601fa130c63f0bfe0baa12ec2610b76097232bc015015a0ad40f845ed8cae178a1a2c5ed00a1098e28f826284b70d141a1856684b3096c12c422580a208942d846a984d209fa352c6690cb91a8e13586a1812600a412186a085bf03fc2c782d885af0b5c2ac82de8643027c19046a180c6376a139c06304e51a7e02588508d2b0134424469180c61dc2347c4811b0900b60ca802c80ab011c02a4051808e014202bc04700ad014e0238052829f01940a741f7809607da03ac06300e90546032815082a701940a94389809a0e22037c06300dd0ed603483b4870f01341c3438d809a0e321c5c04d071507ee02581fa83ff012c0ff41fd809607f207ac04901e903c602480f081e7012407943b380d20eca038c06300e10ede03483b6833715a40cd468d8e161afa344c70b0db51a1e38a86ac8ce31c14338460b8e0a182a341c711110119fe38886a08ceb1a2433f46678d12199a329c6890ca518ae344862a8ce71b5436646578daa1b02327c6d50d71192636a86b08c531b5431446478df21bc2322c6f90dcd190637c86ae8c7b1be434f46398df21b722eec7170bb918ce38b86ee8c431c5c371461b8d0e1bb230ac6870d1d184e36986ea8c231b4c33a46038dee1b42300c6f70d8917fe37b86728bf71bdc31945d98e2617622fbc7130d19151e38185468bc71c042a345df8dfe151a2eec6fb0a8d00362f1800c8bb3176400641a9812a011c0d445d78096212a2d8c0a1009221c2265c56b09950ade2b782b6857315bc15c43038b560c0a205c56d0815145e2d3851688d716a4235446d8b5211b2234c5a908d113262b584c889a315ac26844cd8ad61332267c56b099d10462b68410881b15b420644098ada1022207c56d081d14562d385148a33169c28c45138b4e144a15ac56f05690aee2b782ba856715bc15943058b560c12180c5ab060111be2d4846e8b0b16146cb45af8ade35da003c00714d516860038a5e8b3f001c52d4587800e2942298c00714e1096612c85be891b04ac0d541a983520142170c13310c90b1625a801a852314742df427d8cc6091637c864e84570f2c6b440ef8a4a03ba0cfc5210b7d062609b80fc830f06242de81868337161c2cf41499616191a077c31304bd022e2de8330810f1a1c35440738e22186a00ec5b1003a0cc2016c09d021203ba00ec07302860074045820d003a0ebc115401d80e637240a180070b62152c2d4855f0aa616ac17082c51ba6219c0b18175002a0a4400e802d0b5e29845908a8b15562cd41078b2d16b20ad458686b5058609f2016c54b1b92050c0168dd30b5216ac0b180150522219c0ba822b041e1ad4043855f0b620ad404d800f0362195c030819f07a20524122819b04422c5c55b8b7104fb0aa441e419f810e09f45b18acd155e04340cf42918b4e16ac11c40878522021a115c00714d229642848a72833f067c2ad855309c603bc30986110dee1c1431f8683064608ac5978dc5168908ae295822a858b16c4199429185820b1458f427d8092012c55f40738b620cc413e8073000e0834527427d80e616c413e8331000e0a4213eca7500e6001c13e8073041a0ebc0038a7311762962148c20d14c109f61068a6884f300e46b3422b8b4e16ac13c831f0456190213cc9010a5e1a42139c24304a7024c6de41f9809607e2039c07314e90236300808c848b16a42d385ab11b6235c1d888d48337066c348852f0a5224320cdc5a90b4e23d447f83b111c501ce03985ab0b4e281a0a4cb1915820b145a2855b0aa62ce4275871b0b8a240a043cabf057e2b1a039c8c900e6021c5ba8b9717360bcc2e485de810f021c5bb8ba705e614240a440878aa6156c275845f0a62021c0cd86a2810f16a42d582f3091a18e4490407395b22d142ad855316721c6c59f84eb10dd007600e827104de2c8200ec5dd1669001e0398007003a021c00385ab064e0af41968244810f001c03985ab064e0b44421808680e701cc0428006848b16a42d581630136219c0b28dc9010e091432481a11601091655d8197159d01ce043800700e6157c2a985ab065a0c9c16e8dc915a6065c5744087800e01cc01685a90b56021c1d78327057a0b441228a2f04fa219c0b1827902ca026c19686210a120752122c007010e16ac19382d1075e)))) (q (q (ReplayFast.packedGroup 6 0x23425bbc8d30b9a233a5bacb6316e717342e888d296532ca42024b5f850a2d7a5b5c5cb10712d8e46885cb119d2d7e189833096b3003c0ad4b238886111421789569643110c217879e960f10e43d54ad1935e172c4d848238b96208a53fc5cb116d29de0d28a7e9497172c3c349218886111444d46578146195a246c095091903d60d080f490df2c845914153833a054a39fc56d15a11c862778a4a8e03009c380448f8346123a38ec04d160d1a4600f86908d570c44490464b89da248a324c51b10dd033e067892e830b00ec0c245378d561c8428d873f0a6e192c031806900ce147c324871c8e9300f40f8474589ba07fa324c1d10496194432483bc8e87019403387708d571c843a485370e42192c03480670e861d3c53b86ab0c66144425085850e8929de034806307791d0e2e587528e63074412547218ba217342d287548c97192c2908a770e61192e325873f0b9a1d0a325c06300ce192c39087310a3a1d2438e878d8e9a07443c686f48e431494398464b8c961c8253bc5a50ba21cca325c06300ce0744125864b0c661d345ac849b0e8a174453b4b5980ce018c0e8824b0c9618cc3a6864d0d12130427684f90e8a29de2c2874b0a3a1cca39ac29b05b11c9e05e8a768e43173439085250e691c8e1a4891e8a6f1c9c391450f80d2019c29b850e96af2afc17047278b9a1c9a381c56309cd1ad6254851b09951a5608186b5028107fe3818694838307040ff4b558082039a5a9c47908152d3e2bf85750af628fa093c127176d289e27d84f509fe289a5a6c97312ea14a44bd49738a5a14ac4b7496b894e13824b4c4ed09f613e44b9496592d625a44b241fb872e13640fd86430d0a0e2a5a5c035014604d40704b4987d211b25a2c4b300351e463c8878705ca1f9a0e4c1c90465236e18b88da9687147425a8512838b07141034b3f977a045c6394b3b886a10ec22089ae8bcb01940268415033a17945724ae189ba2b8259cc47f081d0ffe1ef83fe83ef18ec0fb4b359a8a34e42848d109667068420d80f087430e845be4b31877601c2597c4c9165b15842074b298d76199c1584b27964e2fac1cf8d2a964f0e641c88be8964b0e5c1ce8bf696472c8c6a483a31a952c8e1cf83a11aa12c861ca839b0732353234fc1c10d3d2c6e0e882b116332a3c2624225803e089258bcbff07222fea588cbfd17f20e4c6024b0d894e132a274c65f05611396274855509c92c2e1cc8d3496132c24661816b18752c260b6816718690ece1a083b2960b074426247038016000c381435986b217dc2f54b038a4616fa37bc33d0ded2c061f3842895ff2f0408d8bd495fb044c5db4afb82122f1a57ccaf90252044408e8c7095f32be463e811718dd2be6085812319392bd60888cd895e70c540dc4af186120cd2577c0bd043e19943278a7695db29b410f48db8a4607b446d82b295d3129c27346958d2a07e2573c47703212b9619e8391070d2b8e0de8ae184ee07e256fc03300c12b6e25784e095b30c3c6b1415388be054a56bc13301fd07fe13781fe8ddf11d43774ad586ee010426749298c6619723b6c30912511d663b6806d0eb12b4e2d583090b7d2b461f38acf8b1e159a566c3511597127425f4ac98a7a14fc5394ac786a22332561c18d031600ec03f4ac18c921b7a55fc58f08452af614c80cd05712aee1af836f003500fe01f8082957333cc67d85091a052ade24e84c111c7238c3704aaf83c20972555cd1318ae08fc68e4aa58aae365a551c1b70671178e2f18a9f8c9e0ffa54dc2211a1d2a6632785e2952f017c1d54a9398fa31d40b48c1895231304547c6390cc52a2e14480b905592a2614482ac950b162c2144a8388f2222a53fc31d066929f624e84c094f70ec42854a79893a088428644638762118a363c5830d8d29de1ee8435080129d61d8851094e71004538c2ad14db199c35d4a6b8c8e19ea534c639097d299e323850c9103007c382461185d618442f84631841e0ce21a2c56f110106be0d783450c6129862bb828f05ca297e15686a58d4a0b220e5c1cb039a159a52dc341071a24cc1db4a59868213741c64a5584a201fa528c24f149f071c1184a4d806e0182525c4fd09f225c24b4c4f309ee13bc4b44a2f8ba2172c4bf4a07929a172c4a5471b87ce1c6a502c49d098528066ac8214859b308c08c8c0a858f0b1c29f82cc93ff117c1d949cd80820392061c02f0185262e1fe845892c7011400d4227896216342b3414984d209fc0a48226926f13541c442819b5e0a0249ac0ab020924be149831905690bfe17f823084af095c03f4929864a0a6c1804927836e249623c84969247126c26046218c421b5a490c0d70569247e23c8408920b0fbc23640e9814a056a071c0e9001e038a47fc56109911d1e1f484088e8b1d1c2d287448707150c26141dd895a0774265437986f2004c1c148f58aaa132a471c6670555236e2b184ce91af069424b48d588e60fa420548cd84521b6425f854107fd23261f4840e885b163c21648c38b1e0b6a206c36b07ce103245dc36b0821224e18881e90575222e1f3840a91030c442df42b785260ada43ec311056921ee1b884ce90ef366c10f48758b1e03e416d48718a56143a437c4a90a25217e0da833290bb11d423448598b1e03e4213485186d63642425c4ad0035212625684ab0035210e18685be9083) (q (ReplayFast.packedGroup 6 0x159e05785669c97346c676823d1a1d39265228221127d2e4e2c78b929c8f132c2b182b28193032400d4e43852e0a6400d4b97853a2e5a704c3ef1c852e5e14f801a8f431e843ce845312891e8622684450f41274624489d08f8f2e5c3e34b23890a269244dc89b164638244d74b218b1e0fcc14f8566956f12046ad801b0196102a4d3c56505b11f1e4ce848b134d1eee55b87c709161eea4a1cb2112851f263e484850f89029e05380a90acd22262b888889c8b0a7c16c4e4388ee11a246cc28b05122362720c57313d538f623e85be8f7308b4254851f0a2d10d63dc8435089610c43e247b9934a1edc21f894c8f631ec4219844d0f7110d64ac84350f5138ee639899f88fa06d424b499b93de10f44bf495388821eca3d8c7ad0882266a3d1c7a30f61251e71e8e3b089610d44ab47bf93861f8c21a89ec8f47251c3df84310f45251e225843512a51ec64cf87b1087e251a71fc7a50b9a1ea271ec9a30f6a10fc4a54e3b8f4e10c43e14b1996320aaa71cc5cb0f0d223e2e8890c8f0f223c17387869c6f03f42144e358ae215d44f74e338ae215dc4864e31926a062a462c4ef09f223124f4c57913d138be24e850a9c5b086452682129c5713c451d4e298b26183a70dc7090b390c3e0da830f1c35389e0768cae9c4b0a243644e2380be0502710ce150565387e44181d1119d38764c085cd12f927564ea8a0c9c370c941994e198b9a27b24eac5cd141122262bd857d11e11b7e1a884fb0dbd1f2e240840a8f171f2c22089d48eff1e2c44482e70efd1ef621c84530f7931be2d28c6e8a7f14fc2604b458ac2139a258c4b1168912ce259820309cd385e0e7899094eb087453a4e1583b2079c00d4da18962139a1f8c58f1b41089e1f882268beb19fc2fa4e13889a10cc3dd4e1194da100a701ce030cb9375e1ed8dd692830d541a8894095330a241718ac08e6b2a64201430185360c0439a45e386a2178a707c1430315383624086d2939f121c24489ce956f121c24487b8953f127428646c983a22ada221c443153d1a361f084850d1a1b225f4cbe90989382e14a8da894e70a241ef8a729c0315fc6ffc3dd0bc5250e6ff894308761e724a7ce01129e10d43d04e0988a2252a6abc0af0201259e4b38d569c0f07a42664e0587e2159a701cd9908c93806218844b0f7537fe21b84510f55107e1f08485083d2b0605e8ac09bfb0d346c74dfb894e34e26fcc58b09cd37de25384cc9beb16342734c6f8b9631ba6f9c6410d6d37c603f818e9bdf004400c837a9bdb07ac2684b9586c6133a44dc89b164524862228449089a1e82450c4ad03b6133a44dc44708962582212c2e10849226644c889b116a110c45248999132248422788969133226422488a096471f3c3d384430f69240e6f68b23172a240a6f6cdf11bde37b26f8c99d135e10f44a24def886611244a74ded92c210c44ee4903934610dc4a548af8ae215dc2b98902915322a44598485115d22a6244848711510a8615083029bd7114c21c844f0f3d0a8e151844108aa253a151c7a1087a1eea150c2a10546006a3c8c2e90f210cee024833a9ba703446e94da58b1a08145744ad9864a1cd2515c56b0a422b624bbc76d064a3692346c6cb0d1a107a4b3c68d0d95238e47184f909fe259a471ca2b09fa25da29fc53f11c537a60ba815c9bcf02e45c049c9890e27223a3c4730e8d37961b884089bc3122c24389dc86030724180478b85ca0ba43c54ddf891627526cac28901720b8c6ca81709bbb172c3fd4ddb895a076c2654dd7869210226eac58b0acd1b7e36f8aca953f0d4456686df953e1b7a6e9c1b10321373e2e98a1495b316ac56c4dcb9302173c4b04dc9808a0dfa466c3551199358e1028d629b8f02ec3c34dc58a9215342704a7194e21012309c6130d3136f605f85451409352e6a586de9b770a242c085dc971312842978b88909713442658375109536de14482aa9b6b2a3c1584db18b1a0b726d7c58d1b611d7605e875c9b4b072439a4ac194e21c9a1dfc3bf1582130a6cdc5591b2d364601e80829b0b06dc24b4d8385120b941554d7d80da0efa53fc5d314fd27062e589c09047174c4114d778cce0aba6b6c289055d35ae51a85cf1425359e184829b064a0c0a6b1c58d0e69356601e807c8a8b1b7c37086670c9e15141574d4d83ca097a2a2c5450805352e327840495a32b442e785d3138d352632f8b809a73162c27046198c321c5a421c5ab10852d5e5ab842a97ff0c4c5ff49c989122722695c4f909f625e2688c2e511f5336605280de99871b9424b4c7d98ea17342e589c298eb27142e889c698e7169461dcc3b18de17342e58a1c98df30ec50f85d1144130ee2e785d50ba6291a61ac017002603925ffc28504cd2fee1f8801a97ef366c1e44be98c9e1b7a5dec4450892257a5dbc5610aaa108a5d5c2db174f02ac0ae4ba5839e133a5d0c7090cbe08a4156854508012e762e688d297370a140f2826697330864127821692e314ac2978970972f121c244899a8ed302fc05e87689643111c5904b958872113c4a14b9387e6159a4ebc48b13ad2e3e1f9842d81f610b230cc6190fe92e362a485be8d2b1a5409f4b89870a137a5c3c28b15312e161a88d8e92e725cc4bb4b8185ca2a220f7c37503de133a5bdc837017e270a307c60f0b9a172c520460f8c1e29125bcc5cb0ba2) (ReplayFast.packedGroup 6 0x248620a8c228d3f019c34f46e980d23082005cc271242309c29a84dd184630642cd85050dd22e8c6e1838900162b82549cd8103f924861cb8c22800b1a642f88005126d226e6118397184d21de1cc8c22907f21dc0d647eb8816210407447a191361e844908455089e1eba3f4c2b31b3a0104070416782ce2a4a3b7c76f17ae335c08b8c9e8edf2bfc08c812f19391dae3b487b68eaf1d5c3b587eb017a1fa23b5c0b9017620fa3abc76f0eae02fc3b54bb9808a0e0257ec03b01cd2bee02180e695f300241c347698ed2371c3fd40b18162056a086caf915f62bf45dc810d178129ee2508a7a98670dac36948bb88f222ea3f0c5590ac613821e0c06d07811a962c180ed0d4909f61f08dba82170494085414784fa2f520a2c145028e1f825cdc52317352c265848c328e0715643814eff982212f460e4efd88e211b277dc1690355212e290884a9d2b15542ac8e94899314842644abd86222af2596c47f06e22cb443d4713802e0fd40ad87128543006c0ac82a09df308b4186807d04c939d62b58e749def0b447164ef58b962342462c5cb0fc922e646288b909e622f20e1c1bd03860aaa778c54305553bbe5d186c282af055c6b34b778b962062154cef105522ddc05e8eef0b963bc41548b77017a3b347774ef380ae0eb61d68e869ddf15a475c4b778ad215bc5bb844d1ddd3bc62b4856d18f93bbe2b7856914961e12776c5cd138d0aa615480b700be05040db87d18ad230ea154c7d116da1f442da85b70ad215b42b78eef1dda0ce4107849705522c52777c0b70a9215a42b6854f028206dc21189029ddb15242b4856d0a9e06dc44cc1370852240a154c2a911313bae1d68056935f0f1c3884821904202fc4d74ee994623b9e2e68a349dcb15ac2b4856d136d3b7e2b589bb089a3b7c3e98ee389e61f5240bc817017a1fe276fc9bb09f213bc76f4ee1888a11343e649b7936e270c27689bc9dbf11343ed4e8181fa005410347d1915a1f424ddc56b0ada26ec27984f9136526ee2b5856d136b26d427789ba915b15242a78422905f20bc27688368fa302dc2b4856d0ade165445689a3017a02fc3e1881d0fa2017c0d881408fa315a42b589e312ae13ec4f647c9805e3a023ddc7bb0f921f4276ec28b04420bea76dc1e50a46132a6f2c47f1bc92e4e5c9801a904b13e44124ed988e211f40ae4e9189023a4276bc03300fd21661f388589dab2a0c23c8d8d8086102220ecd8d07ba1072660c31f051e0bd20b3ced502ce05ac6604da18a42134215fc2bf1b413b560b681669da717343f34da184ea07f24d3c557134d31fe6d0801a86b3009419f83bb06b20156047805498ef08141094c3988fe1042619cc1f18fe05a463b41679872059c6194a078722281a096ced3025a04540898bec825b3b4c5e3812d179d3b4e0958129022232ba768c01501bd3b3e2e58ecd8ba21f92765c5cb1d93174441c4ec7814203c2762c0a102a13b0e18a818c8d5308fc3544ec18832116275fc34107113af600f80529d7717443d2479f88361e7a75cc7e70b9a1f8a757c00f1d5d3ade172878295fb047c0d28af915fa2bea75ac04500360d9474c4eb385a20cda758c06700ca30c20a4c1bf047a0522757c01706f93ab63b385d10ec93aae1e386f09d5311e446b4ea78a461322752c0ab01fd263601a898c9d4700d4072450189ae2b8c321861b0a013a8656f82109d3f028c0804e9d817e2a2274dc0f9027d14fe29d853e9d3301140f848f583d2366c15985bb11e93a5e721801b018a0ad2185c30b05713a5615985bb099524be06d892e9d2715942ac84269d23356c2044e8f8a82108247ac8f51b2d3a3618886d09d170c440f486d09d131a140064e8786820e1a366c39f07761b320e6c235046207342894e858926065c2464e83865616fa740c33d07220ff41ab4e7f8a3e12a40f284ca969311cc5a4469d84521a72658c1430359089604782248c4b18940b74af599622bd45f74e7d8ac6155416e4e7b8516177273cc07d04cd39de2918b2d099d2e6e1898b9a9083120442041ef8a4a07ba43dc52110f51c060488700920b11c448241dd8a46077259fc30b167d2b5e0518ad683f710640fd4de389ba29646f181fc9ceb148c4214e73806a0182738c31703c20aca737c4c91bb62aea736c0bf043d39ae18b85be9cd30a6415a4e679b3e189410f46a39a3633b462a86a319f92c464378b109ccb03ec16e4e639aa6353c1cd8c0297272e5c5c94e618aae156405a4e5f93e2260421889c686f7134426584ab06f5397604788809cb7061c49a813a9c7b0c5471e4947928e172c21a49e98ae227a237cc315036a1be272cc3df080537861f483ed02c527e602180e493a337844e889f89c0b163c7024e41969e39026ffc1b3092d2f561108246977733bc62b82411a252bee57c8bd515f62eea494c9290a192a76250828b1bfd167e54e859e9a170e144f84ce98cce3396387859c9893343c68d823f18a931066208d0b189a09046744c41988208f41218c489883310411f8ce49caf167c54e801c959f0fbc5674e5584420bd2729c1c7046d2cfe14a82b482472cfc091810d179d394605580fc813b0274078410b82162f3c08e8c9e821704240858bd69c9f03fc16e49e9969e27a2190c27105e60c82724ce49110d0b7e16f82d69bd734fc2e48d42854737ac1514e4d85ba))) (q (q (ReplayFast.packedGroup 6 0x14a62948a3b0a5e2902294c52b0a5a28e21c6ca3f148e14a452241f599ba32d40888bf281e7023c00f80510bd237645d18063008e0684599841b1b72002407981f50719250e4d2844d0f891ebe4a1894f128a1ebc21f899c944311fc2044425884a125a4fbc429014638da4fac28b055d192e6da864a93a7366c15949cb864a0a6c43a40898a3602224c2c28f0df925a60e886d90cbe259677884c0928313ec27c8980926f25044a4834f130924860ca81aa92130a2c58c436986d23682451c011002a038244fc015003237bc425837e913702fc5944877826e0b5a42fc493082a0e1c777845890a31a4c1c34813808200f40c747f7808e09ac6dc47f381522fea286c50d14d60bd23b7c03b00f91c764e88a208017002c513871d09fa13dc512471d944e1c7451847218a3a144a38ec4bb144e38aa38ac84909991bfe28f822d061a099216dc3251ace02ac16d46e99cde376c4248abb1bd91a7e18b8e4305711a6626684d10ac616ec15c437386e62ce2341c3110575196e1888e8d0082367232ac31b0315190e10284e485e734a468982f31995187e22a8d408c370c4414989091d19182e30580bb017a1fda305c8150172228a2f8c5f1102602e444f45f1817602f43f9423d967617c422684531339021e0438c4f188608f46254609906e02e446746058b760cc22f8cb3b13ba2cec22389a28bc312144f74489939612244fa415d814a05722e4c9f7139e282a2cdc309066510be2cd87cf0f6a10bc3e1459b8b36384c3d7459b888a2c1a284caf50a12328408b8bd88a1304a40898bd08a0b155c2b282da8a0315ac581448f862a217a237c3150612056a1c5c26f0d3d04b6096876e87130a2c0e88edd04421cc40b582ae861715bc73542cd86ce30e2160c5550aae214215fc22119810a0e0a1877083ff38c409d41fb8a3e08b428b4127814a37a2091c5630aaa0b6207ac52303ca2c32057c123023604bc0934087810e34341208cea810f090c11f8ce680af0c446ce400b92ca1c844b4897c800b147437d4003852a0c2a000cc1f00162eb443b8c27000217840058bad1852166c0024001982e309c00081fb183d000600184e5000630a40058bad010e307c1cd8c210682026434285f3040a0824608802300ae000408380fc800703d460982091822000c0ff8c1e8007002c5d680010006041c60c8e8105a202bc60d41ff80162eb40118705184103d6614827700162eb407a8c1f073607fa07ac00b175a021c00080f500061a640838dcd0c1603f2005c00b182e083c608820d071630a20fdc4d51851002e60f804d0bc2309c0058c0f0dd230a429a826d03f619543418197184907ee2f0828282a7069419b40898952133a001c5e1182e022407a8c29183e309434c84d51b9a24842808003004607e460882091825000661282cd1816307c07a839b0d2e1a146bc85f31666000402b40af975a02bc6098c2909ae0afc321868501eb30a460f809906823082057c5e1182e08241068c11175a30a460f802318420e6c1a080990d0a17cc5eb805681330e6c49b408d8dfe166c2f84087984a307c0438c0b083603d46098c29011a178460b8209041a30646088c27175a008c08b8500811b0264606808d015e0af400a80f51826081c38a8c1500ce134c0438c0b0342307c02481fb0c0a1a1438e8c20815f02bc60f408d983e306c04680af9852182405740f5983e03d461440999852307c04c8c1301eb13740438c0b193a02be60f80871816026c61280f51841026660f80871816026c00a8099040e30a461282bd1842309c26a80f48133050c0438e610fc213842b080b4811b021c1608c0a810f02340438c15015e304c0558c0d03f6307c6148c2509ba067434f408d8712306c057808d175a025c04a8c17065a303a046cc290016303c04c8c17041e0e2c60840878156303428480ab181a01940fd80af1826012c046861f01360054610808704720bc40a98c24810f308403281fb00961814043850708de117c612446f876e0d0460f4389815630340578c131852307c6128c2108be248452c8505091d02be60f838905a2306c07d80ab181a02bc610846f1852309422f85c91242274a304c4d5184d0e2660f8015040e30a426980ab181a07ec3048389175914260ce8c248713026c00a8c21184a309c1a0845f07360e242848693182a18744988153076e0bc464f460998520134032800b0c06303c60b8c2703260264304859b8cb6166a0fdcc2904da305c30d81fb184d186e609827718510e2e60981bd183e2b84321868514b6137444d838a8c27025409580528c07083427241c7838e093c11941cb839608e22f0c099012e303c0058bac8b3709b42f045058c061a5a281c479081d0b061608c188a0313541cd8eeb071507ee0448c1f1852308426a820d175a082457f8c10801714146138501184609e460c8c13026e302c161800b182206f40fd8c1e8017002c6094501984e304c6148c1d0a06308c1ce85010017083c0058c168a0730746138c1309ae14d460b820f1832304477f8ae30c86186c611839d0b36140a280cc111dfe1402282cc19041a305c6138c1f1852135429a8c25184630842cd8397082a3a1c3098504801730a40058c1e8acf02b42b34c9f8a0e08e264ec2c31831258e12d896297af04bc6114aff80461c1252dc9211849142626a850914b6) (ReplayFast.packedGroup 6 0x7a47204e619bee0c442d782bb00860384726c32718853906586852107b138c60a1806b1d8538ae0718000913716545178e2b039e3874253859309fe2dd42e58c3b0b2e38c444d899f107138c61a4834d0992265a715ca2f1c3a37dc586852109fe38ac58685211bee0d244a0859316ea172c61d8597121a0a2453880b7167a1be2715c4ff0ef200fc2c98b750b9622144cb883900da02fc0004e27851629b270eca2f1c3713f427f87969c2706c419c4d9d8ade16ac14a85af167e07640f380c509623672688cd111179383e1b184c8814f029c0704e0386e213226cdc36b1b3512b60f484ac9bcb267c61d4d9b923e1a641f583ed17b125062e88940999f293c25b4cc78b2631f24a0c94118de172c51e84f707aa25fa4a0cda5128132ee110814b198d31a67458b74984b0a140a649ad8a4635fa229cee1135a114c3d94bd983d6076c00d4b219ab62c8234cc4cd09a215846cd44ad899a1a6425584ad1b712e4e1b18b92889f113c6124b2197b22d4a112c56b0b4e12a4590412d825a1eec6348c031976089466748ff86e223fc6f24ab786ba2ada6ffc4710b7d374e007807e982f0c546e949f3982e27ca6f6cad705ad37a61f38b57111514560e6851488e70fa423988f391e6378e052846c9bbf0b746eac29301fe028c15a4db981ba36e26c6cd8d0815250e4a1843308821eda6e7c5cb147937360528160928331bc6da84fd0b260f544a04bab85360c945d58d668f9b37344ed84410f99373622984390f81371e02f81b71d3534ae695821e9b73033400d459b864a166a6dac5d10f2d358e1928d6295eb2bd47274a6d87ba02fc53684009b3b1fcc6ea4d9b8b7210226c7c295061226440f38d89167e02940704d81950602dc6c0442587ce11e42128a829b033aa40b74c9d836e0cda530c327091d1cae2e5872a8cd70a3c07686c714c219ac05b8c9c9af70a147508bfe9283172c4a0430b88f60c2a6a6ca2f1c3925064b6894112fd1dae05c876a9a57052c7014d1f8aca247a686cd5b081533ae162851899d3058c0c74ce7980a045c65e4cdd80fe330e0b18ec284cb0c6c1324cc180163502658c061042d328e10b803900c11d763bd875c9943228c15c477b817e02ec3bd4c9f852a39c2185c525061523364668e1a993b19dc658818a989f0b9c70d42658a4a01e41324ad5829601b40b8440f86ee2b542074bdb810600fc01e8088914f0fd423448098fe20744404443b8876229a064c0d901911d1605180fe8acf159c07f412997a604a46514113822e044c5ed427784ee1d12625c33d06ad310e1888c39836e0cca614c521185130de28e8c2988f60d120a6c3150299289e1a8849b144d2cbe036824c919311cc46446d7863601e429282668ca702dc20843898dae1b8442a86530cce0e22059c3e901651aae06b86ab0aca2d4c2ac8d97187524b62e5892c945b14841b8847f165d238e24084109163172c6e748ab91c628b46958a40915322a445588b08cf3144c33c4c278b6e0ce2612ca1d177a26b2611c06d000130862e5897c983f018c0348c368677019419d4a118ba628422b8c5750ae130766ad840e983738145c9442f847a10ba017c3fd005e0d6a1fbc5cb0ba2265a1fac3f707e906ce0d9847d0ca90fd61fa801a98330f343884b0989523a9a4a9c455087a1f0245bc38516110c36186822d04c50bf6219895281630bf40584745811e1d12455c8b7091622aa60bcddf14291ab62b686ac85a30b441034c1587de109a3c1c981086227c23b2c60b0eca02fc3c14c139076173441b4c1193da2bee2e689f0847f28fc52384ed146905ae2b085188183009c049823f013e05ac0604aed88323a1a294c529030d2b9e0c3819108ee058a4b0cd7b108101460108095023a0142499c31703c20aea294cae71b7d10ee20982a312c210ec3d3438d8a520e32482c3b312663a1a453c2a30f86255c22889dc8d3b01e429283ce874b10c46c7869d074922461f680de903337942b0887a8ed733a410f47698ed21dac40c80b9114d20160718b0301bd1eb600b801301cd02d607d80b48efb225440280bf12311de66c58afa8be317c43d680bf0ef91d6e448875b0ef1224605c80bb112121ce1f3891e902f2bb443947678ece205c05d80b911491d9e3da8767017e1e12401c9051505182630487e2888f287422389c28eb7304440180bd0eb5304605f80b90f2529b653682ae920b330c4824c0f8ba617444ed4c0d815a0412271c5630ab2370427148f382b611b22b8c5770ae223ca605c8890b06243a5fdc9d114192f6606380d500352a3e0c98a8e85b70a7c16d46a981261aa202cc09700b12f5e0db8140931b04d44c649bb93763b925d6c08f1d79015600f8054965310545724abb8b262aea58cc17d0edd1b1628d86c4960f018c7584b0387ce3b5257fc47908212bd614f8e4c8cf30c4c33c4ae384ee378a570c47d1bfd195e0078656959f16a45674abb8ae23902547c0911df529ae06f80e300861d1a420c1991d8d0df601c83a904f23aac1e38b5103ca0df41bc834310810a0619485be80df024c140806e944f289c5c24a69816e383a52dc20505ad29661f384229087149442148cb8882389a31ac6350b4a232a513ca690d6d28962918313050a3532202c0bf0809267605f816e929f130454789f4928b282c0a588388a5f345462c823f1a3d)) (q (ReplayFast.packedGroup 6 0xa1c15c8a308cf30f7420086b7048a19e42d781cf0b9a266459788868cf3100435b82450b9a26644438e4900da09222f1cc7d0bc61b7c77345e387ba2bea15cc4b106222a8c523827b036e07b444182b91d1a166c0e78bd512750ae6441890b057e382c49d41ed8622236c29181ed0572140460c8def0b5e19e2143c3510bc628141438e1692d70c44551858913a6083c4124443938e27c451a83dd09f6110a2f1c49d0bc517264ed8a1f091617222f0c9cf0bc21722159c2b3056a01046b8495d871a350a058cb3f057602c42d18166929325ec2e7895c926724cc27d84f51445250e5f683951a6124ce2ea89d91356285c5138a0e91570d445f48b84895b25e45208311115613d425683eb1471244e68f89908f67286c2e78a4285330a6415d476192e625ea1d2c4f5069a0e92101cbbd04051a7e2c780f91829080e101894886c721245cb873e862f12645d240d5839e092a063cb2d10f6031c06a884885730c5c15c81ed11b60acc06983628993129c26442b983da149415c869f0ac62e5234fc1ed05721a7c2b181ee886726e421989e4897f127425f8dd70bb90d8e1b18e428ebf1d7c219876087f70fec56547658eca182c3d9489f810a0072449c58b07ce39023f8ce730ef70e545f8475d8ef61d743f8484b890239d2366c08f0d990dce2b283728fef15d460547eb8956212a3f4c8b11ad51f362d38c368f7b0b8c54544ab8956383a3cac065183d1e4e1678c0c828b01940a2478b812e1fda3c4c2930fd11b3601586cc8ea3004444f46fd9bc21faa271c51f1df10fae25381e91c0e224c14cc0430d7d040674f8101053221f21f1cc9f050a39c40f083e307d5113e49980dd193e0a142718dc1089d12ce2598433089a1e52259c7930882244a06dc0db193e12ca271c1e100c20842259c0db03c20c5c4998991050a0f8c2718aaf16320ce212dc25b00860e02227c1e11cc22aba1f5c21b09c61bc455740db81b607a474a896a87cb112422a87b6837b172c4a140db854a13dc2e880db020e06f415e8293040a0fc47468d630d56394c13082278b26172c63e843313dd080e2c9844e837b036c18886830632005c63784b3154606dc6218105027e083c0c6c5af064d036e06d82930b1a081416e8311044e375206dc5d101b60fac17e8e3309ee164c63785cb18fa183c0de87e513de2434519849d145e0f74173859d031a1c246ca86fc837b1e2471985930b9631f43f2890d0f1628ca06dc35d0622164c0de8295167e16bc06d8d8902ba1b9c61d41bd8f7a0d742e88e3309a613dc2c982030b96183c3f289ef127a1d444868a330ea6127414782e70b3a1c2438386d9130a29f456583e5006206f2101c5930f9a254c48f82031a991ef62c9842518751e2e5638c4e8f13112422a87b28e37172c36dc6db12b210cc4a642279d1a076432d80570fe62afa07dc2930b1a081416e856f01f6089c70a46db887a11244d244b39b3a39321b9c2971b720dcc72142619a3235041308d088183030469243eb8b1612cc36d43199c860c621aec3110aca0fb41f58e2084070d7410184e486bb0db41ae8db91ab62d4a31dc1e5094b0a1410d41f9836a11f437c80a51d8501fe0fc848300fd0f8e2928da884eb1ef43c541ff89021c6a0fcc315036207fa0dec66901da1b1c16581bd04ea07e431d85d9094a0f8c2ee46db8db6264443e81e70f1106361eb818c80ff06c403f8e5a86333a5c00a8e20831b0c6423e81b5029a032414280170026149c03f83451b4e063212ac25500fd232e17388ca9b9f040474f83ed16a5279e4f084ef13cd36a618881e1050a327c73884e304bd3656143828f1ce2363c49e4825836e1a52341c1e701a61a0a1adc35b09e620923e0c06d18a90bf617e89a1089a1f02500c6f114010d6e41684ef104d0036006861506b524064a088fb09de240266ec3d7187532ae1eb8c6e89ef13dc1ea8c6e9943373c2778a32987b0c4c1428aa291df15d42bb88ee97cf0504051813e91bb0a2446e49f7995604645f349d78082104210acdd10429122600881d71cf1121e244848713ad118e1ef846291ef26e422687d8816302c407482b481b32cf40c840c981b2079c0ec80c88f131fcc4fb46db8aca0a6471b444591ee111447640d986321b6c15d80d91c85032618c80c91c860ad23acc7590f112ba614b8ca095c315042614a718b162ba247fc1d100da30f2202c3550809226e29088fe8cd702fc53844ff8102308a27bca2f09ee13fc6e7866b145d200e0a181708cd719ac07a8e1a8f2f1494356466b913631bc33581b5124919ae6d4889b0ada31bc23c866b15a6149c49384ad09fe25042c98e810b96165c5ba860f10721f944cb8885151601b43318d950c82050c5a48e1d141519ae27f889b09fa1e5c25684ff0b96234444d84ff18de36a47378ea10b2e200c2e58ae1036a0c5423c893d0fca27bc335831d0665200e0da847915062c0c40180cb19b93a8627f89411d03172c4864e6f9136386c256889b09fe31bc6d489271282164c2e58b75121a20e4442899700da1f946ca8143169225164a2893c9b53226c70d888d894e380a3c7c88d05d21e3a256c4ad112636a4735c365052e36e2730cadf043527f64fe848513c939064fb8a829c3b0ec41de489b9c3a03d46638e3b113638740f48e1d113639044a08df7161a14846c58e609c83) (ReplayFast.packedGroup 6 0x7a4057828703ce076406080b106860b542c48d97040e0c9c2ab8b3f0dce057471f827705de0b0c5f58bf317de137416842c38586046c5e28bcd177e2f2c5e88baf04d6024c2f242c397fa2f3c6038c031802106c1618ae285df2f8c5ee811b178509de15c82ef073e04646568c2b04ee32d21cfcc551a6209dc6a142ef825e045c65c8cbf04ee30b215cc2b919fa046465242b9825e045c65341c586221f3422140c186f22d0c1bf40b1850e02c44a38b10816312b4057831105321f3419881e703c2020c1a1828705aa0a942c985891b2e07141938557167e1b9c070815d01361e540588b11086a10fc22585cd134102c60588b2705de19b42ff8dd90bde030415c85b10eb20b0c5e6839117950ae61cf83990d82316a060c0c117c20e445ef40c1873e1b0462340b18572030405882ef0cda17fc6ec85ef09ae2fe44518bfc89af135c3608c5c895b0a1c3d78b1087d7147c5ff4343850e02bc18883eb0b0a251c25687cd06f20d0a26bc395004a33346a7819d0f1512b614383110532110e0dc833885330a1c18884431d1a2ba414c84ad0963081c10b44ad8b0a251c1a14443850e0b5415281e90b4608242d289470c62002c66081cb197a34244b982c30c21001600283d885d70bac26b84d91a6d0bae67c84d51a050b464ba89510916256a143c68305a23a344c88e43015e209414342d18d0602bc18882d1036e0a1c18c42d197ce07840ec8683015e1a542cd82c5846233aa143cb4307b109861628516825335a40dc40f38e56372a06dcce3188a090467940c181b62f8a058cbe51952348469180f3189902be18880af0162293446d40af815e02c43d185a504c20302089c113025102c60578287015e183c057858511ea02c2143c96b0c1d03060e580c084c313dc25641cb85aa339c6a040c18fbe17443ee40b1929224cc3d940af862215bc05880af149a264415d855f0ab2158c01a80a6815f02bc2c980b1128e13dc18882a505aa350467381cb0f9e0a640f481d903c20de41bf8d8f0e26005c11b80e102c2346409c83c71932334410480c118d5072e2c9894716223aea0d4c5d10b9624344f788cb0fc904fe62081058ba2172c44240db9a0a0e5468340b1815e0c44058810513221b4414b80db027e081c109413f8622041415d86d10b5e04d408384f70b260a941068285046a04e4726890282730a1c6a04105820e13dc2c98311054a00dc107820b1546240c0f081390632005c6848d411b0e041413082c3197904e61058107054a0af46c38260816302bc2c989710162250a062c1b718dd02c608380af09ee164c18882a5016206dc4818d4101b6079c0ec81e100f625cc2f785ff05d60af418c8017020a32f416182071a1102c6057810709ee0a9406d81d9027e031438d8c050162337a062c21905a20cda058c5a3041231ac0e381a904c2334415e8934815f0c442d280af057602c435f8947008600d41a140b1862202bc15d85a50162391c2dc8521018a04e424b8c3a818b250c0db83d881630c4405785af0da2393405880af13220c4415d80c50b5e04e409a85a5020e240c19c85590abe15942b782a5041a072c381800b050f32f468482c304c1031618880af0da2264414b82170fc2081a057c1e9018a29342d280c5050e02c416a8947015e0104070801706fe0d0e5888d4c85ab0c44080829305650a1e4a382870f4d03160f481070b4a0c440f381d903c20d0c5518c43036e01ec10782090f260314412813f0b360b543768c7f00160e346708c6d181206a46694343820e0a9405882ef0ce219642d281e103ce0c4448184b11b9601ec1a186a7041e082c59f82b51ca625e4381800a8687240c0f3831106322c441bc8343078611a473189d10e3a110c2f1463184121392258c3110c6212c24bccc6b1a321aa469244b1827e12c410c8eb30d2912c62d28903020e0a9405882ef0bfe17bc2d1820912e6002c0f38be7096237d434a4973980a1b046354971836e30ea4a1c3110da21a52143c2870fc51e4e15a87930275034e5a680d291fb081c10c48db857600d435f48a3979e0e445998c028fff167c19847cf8086011415d45b1975e2ecc2d88bb08f8b21bc58b47c396162fc236fc5cd133119e62f184fb13c627ec2458a348bc727b4504848b148d1146526806101ba0aea21bc5e308a210dc3e145e38f9e10fc4ee45e187b20dce23f831106ba28842058361019a0dcc71045c98a421ab21f1c5e10b9102ee6dc82b4816302c405d85a5128d02ee2d280bb1a9907b62e6890e817702ec2d2895d06220fac0f682930b1a08146ef41ed820232bc0f684fb13c61f5c07688fc83db0a1c0f689a301da23aa143c2870f6907b60f680ed07c507b63ff81ed11f90f8e40e81ed13c50ae64a18d2c817716944ae89c30fc620dc05d8c8b11460f8c6c78883127608dc54d4287850e0f7436f85cd0fb10a1e2e687c483db02ec1a88d4b1599034e4b8897e816331cc4b58d4d036e310c1888aa312d60a1c15c85e31dda10c44f8881d0a5602c45b880c501a630a403e8849131231640f6806d10c1178e0db83111546310c4b58287057209ec5b3895d1a8630a4253852b1dda20ec4f880b1016e07b433c42b998fa178c2188afa850f06dc6218311154625ac41b89ed1386291c05883dd086215ec05b80c501a62d9c4ae84010d6e1acc31c824510aa))))) (q (q (q (ReplayFast.packedGroup 6 0xa8643b8336845f0c24192876d045e0a8221ac3130e22099a203cad31db2359a14acc6f133e0a52042c28501090ffe50583ff13890f9605f83e395922e842ce4373817e384474e435d8ba2164c63e8d4d16ea11241b94295852a148c5ff8a2501ea0a145004319850a148c2b5889f014d0a566378319052a040417e85d11c660e7c6638373089a0d7446243738b960dcc41c890d0e1202fc6a4439f82022de21bac0e30eca00021aec1b700be0d7434a4361817e20021aec1b700be388c5f38dfb09620044073431986320a542c98cc70892353218cc295020217442e589c5132e20e448688d112fe0d3414482e50cd50a562c98c3b0ba20a5435a831907ee02042c985cb020a183c2cc8839141601b41d88c5286330fa437342958b2630ec1fb82fd0202174471983730e12197c35a836107d2109414a847906ba37dc236803f126a249c18c8b6b00da172c617890d13de03b43f243738b96167448682e511a10d762128e330e121c34322835d103620e4407882d171220c21aec4250b26172c6a6810516ea24344f78a3d00da0d741728385007e31421b0ce330b26172c082860f07ee2dd45058839121a01b417283b10b3a1c2434383bc86bb197c23c865317010d1e2c987910f0d0d0e2e985d1181e10f44af43278ba2254c4aa84410f49080e2e88202863321143f6884d1bce1dca181c5cb1d9a113418143118b960f944a6844d0f510c0e2e889c485ff11241ff42ef8ba2172c63e82ef089a1f9217ec6b509ed0bbe2e889c5119a0fda143c44113dd020e5ac808280070a1c00142dd80da2652168c8131be109562c182d0807b00f412a42d58baa284a169c5d514610b462f6841e858b2184036898885871b1427b42bb89061a7215ac53517a9079e2bf81e68567342c4c042999a6a1fc4697429786ea133a0f3c38503cd0a561b586988523080408940c981922652143c4e300761bfa0e5c1cb060509de47d84f311f1063628e818c847f0bf43df420793e21f9c076890e83ff102c2ab8b4483d31b4c05741e78936137c31084c083bf270c29589c6827326d44e1411b827208fa08bc117023627da0ecc4ed0fc506a62d38290825f16a46ff4117996e2fd408b8d268237046c0978bc8831b169c3564139994213cc27c8a28816302c41f141138462145a080c00507aa31ca07dcded066d0376042820f0a61033e2c48c3a819b111c3f140c986aa270a060c11317e2336c0888cb2816302c406084ed139227f2060c487140612144f540b1816213b44f940b1890e2862003c9d10e3a2fec24289f0800b04e40038005062202c43558aa3041e267c15d8b4b085502c65268061006a0aea003c0dd133e001405880dd019e03042c48006818302c474580b10cb60a4c002858f01ba24bc2b786b11d1a033c06480fb1c0a12d40cd87a10016033406040dd816200142c7813901ba04041888aa316022e3c3c4410186220cc45518ef681bb0014058858f01ba0cb430d40dd816204e400289251d36163c1498e8d06220acc10482dc816304e4002831102022a8c19c80dd01623a4c15a40b182720404058804106222a8c19c80dd000a07643f98a8511f90406080800502720c4415a818d167e0c9a0c6c5590aca0c44621833301ba10a2080c0b1027207a4080832d124a06341e98378831b00140cd80cd1a990406188800502020cca058c0b106220aec4c885590aca001419982e1085104e661d819b00090406170842a81bb0b8473480fc800f07fc3d0800681a7041443440cd962221bc59287c481633a340c640058b4a379400286ab062211440698005062204e406e87cf01622af44c885af052e0b12058c311000a03740ec80cd043207a43e781390b4a034c355835d016212d40f3810111fa081c59f84070df6146430282ff08da353413b81a903be19e473183971a6604bc08d8bcc84ef0a1c13b81a91d710a1e3e18d4084ef339c097811b17a5081e5278517064e18120f3c0170b4e0c442b78293050e258a066c20903b20c4406e87cf0b4a034c2d380050ade0334058801709ca079c14a859112c5079e00280d301ba0c440ec87cf0162005c0f340cd84120c4406e87cf01a60014355805703c203340f3ca5119d5037606980050622079c74689910576085c2b2829701ba02c413b8206850f0b4c1984277895e0d1a0f3c1d903ce034c002831106ba02c425a834683c3359c19281cb9d4a0b5a09cc1e10949034e002831101a6072c23c813913220aec2af829701ba0d14058827706c239ac2934277800a072c09c891283db07b44854139800a0c4413b80450272034c00281cb08f20dcc2938345003a3aa42cf832d0b0d09de00281cb06ba247a0efc7e309f61f5a0e5c5e1000902be057843a8273077c1b280b081a70014355844e8183355405dc0d30ec102c672180ba815f0a8c21b40a788f235fa002c3110ade0a9405785a7016203044c885af057615642b18297006a2d2c35380a7020e16940e580050a2616e428d8339092e002c1068231120604e2002c0b10622030415d89910ac602bc35385130b72125c00241cb8622030415d80b10d4e07161428338818302c452680b1041e02bc1888aa307b20c4401b8b43063102c614c821b050e0a6405781e903ce078406080b106860b540e2808307b209dc4a3800b1aa6072c65e879f1aa109de18882990662) (q (ReplayFast.packedGroup 6 0x13dc14a81cf0b26172c4868db70cca193c2ca840518fa0c9c6c887c102090c0e17384f906050b9e2e582e705cb2de4172888e85cf172c5bc82e718dd0c4614588dc85cf0c442e8892705cd0c4614a81cf0b260c421a7c5cb069e13e441c434f9bba172c2208ddd0b9610dc4118295039e200414482ab052a11e40e786630c7213141a4834f10e6247c20883ed0082037c1a38810886f10dc220c2e5100110de14a81cf100236dc2e886630c7213141aa881487e32f9c5aa437984020fc2180c35508050a8e2578dae84ef250413b429598de00a41ea8db50546249c14a8379187a0c021bccc3d01010c0601483790b9617441fb8105107224dc0e8806d187d0a5614a8e8d16f10a8e14a8e8d05460bbe5bc82e91d9d0a8e14a82ef1d1a00a4151892706010a8e14a82ef187a3a3449389410b260a8c5ba42ef886e0bba21eca5b1c8a03fa21bc295086e0fae1ea83ea886f0a54746808116f2172c2e883f7020a23fc41c43eb850a2d7c192821b050a1bc403083eb04ba004411c43018b960c02073c1b7086e3a6c5c7805b01cd0d1e0db805f0d290c661ea800a852b0a54177c0291b690a5614a84fd07aa28ba14ac295124e00a417782951126040418c85d10efe23bc3ea843d13c2199c2208ce486330a542e882e782020b9c19383030b9610ea181c1011de90b9e77a82e70b960c0c44286630cce074431c870f06310a5608083470052110c1a3839f05ca0a5461e85d111d223943fe884d06aa02fc0e885451609110e2e88d10868f00a46da8295073e30f4151c5d10b9627144cb8839110a0d54151429582020d1c14a443b88f238cc1818a43121a198c32e82890c7212fa173c78f05ce10ea21ec7d5104e22f43de88fa86071f9446888391bce2432177c30305de0404493834688773adc3c742ef8606249c6a082ef060704041ea88af06b90bbe21282878b961744143429580520c0c08082ef05290d1e2e583468817102c6c684091d5e037a21ac4130fed0cee0cc833a886705943ad42958b960a544dc442d87ce2d5a1f1c5cb0ed10dde2178d4086c311241f2431198fa0a941aa84c50dc2199c6db831106c20ac21b1c47d08d10bbe2c985d11c660bba193c56d0b4e147c0534319898a13041a4853b10e61674143c2870fc90c4630382b10ed21df40db859a860320ac46089411372174c1f28a1511ee10cc2248dc712d90a8e05f8b1a85430d54262429590560f944604227889231f2101c85903f107a61f08e7a839717c43b14149862a384a0a0c99f18dd04fe2c781ca805300a463740cb81ce050201fc5d1044d00a61ea82a1050a00a401f8593133e0a541018481027e0a8c0f4888b06ee032c0a488490b5a132a0a4c37706ca0d8a01fcc6f007e00a414a810108f2249c0a48326807f00a41888029040600a408082950e3600fc21b877909990a8601482a106020c5424083e30a46099c425842d06320a8c445817d067110b624080d103621bf432a43e3890200a414a8593027e053415181e911160ddc1b280cb06c6018472b413f81a206c409f8ed702810c061508029052a040418083e305460524203c5bd0d1e0ce21f1c10100520c04150829503f20c9a1a1c4791ace02cc5a98d8d19b10c061508029052a249c42c834281270c4c04942a18b2630ec0148311154606dc0b1c5bd092d00a62c98029187504fe2408c16805304fc01484810d6a0a54493831905420dec6f08469010f058c6e98086805300a414282951b4a164c09f86b5052a30ec0da859b06f60c047048b8f02c50c060da859b06010dee0da847d062a2b0a180cabb0b26172c2e88c690c1e31f46a683f7147a27bc49e834d153904fe180813e85bf172c2c982de8603369414a413f80520a1409f42a18b560a6c184832506020dd42aa873e827f164c61d86b5052a0a84080813f03f20dd417e8abb0b26172c76485d118d2101c766437585360c24192876d0392072a150c2a1027f00a41428295027e040417e8ecf0b2617446348c7d0eca0ba41f1413f98de04fc0db84d1066f16e424b413f98de04fc0db8336827f04fc19bc1010102172c08285d107ee0dd40368838827f0a540808779086e362c09f808102b61de42e585d1147a27bc76488b712fd0b7e2e88b7518fa0f9441c413f8d6a0a5414d83250eda08cc0e480150b36031416f4029852a31dc0148593029a30ea014c0290d6a0a5409f85230626099c378825f066e370410843378a460c4c133832501160cdc3888b191ced04fe2c98c3b06f600a435a829502020bf40fc8abb027e17442e587e510722344203c93d05d21daa1bdc0290543164c11ac927187505261f3888b1b1a05220fcca8316060f9c0a4c42d01bd05161928238805300a4637413f85360c24192876d0392072c150821081270c941984029829a00a2043c1b508fa07e466140298d6a0a540148523012608d4040813e805300a4268403f81f235d2014c14d0052148c21a402982021de46f786b5052a0bf401f80290b76024c11b80871546110a049c3250c0900a601f81010ef2362c6f786b5052a15ac21e8407046e05841bd8c410eae32040008c851926321c64a8c790052024c0df8269009a05241a081450d410dee08082950ef210ec01c837a88871d5c64c443d8d6a00fc6f7856b025e0c2411b813e887706dc1088eb3027510de0db80f90279) (ReplayFast.packedGroup 6 0x41c2c481b705da166c337893104c615ac6d2892705660adc1c2c5a70a3638f2159c589124e36940db859b07a60acc4be888313da233c41b8a47147626544e1893b0af60e141a684311bfa0a2c20e8e010d6e122c25084a30c820edc6be42b38b9a26044f88a3f138e266415983a4856f0e3415b838d148e260446989f1147e271c49f8a4505662d3c27a83dd051612842fe42b793d2173444189ed119e28ec52089c31276128411083dd0516299c2ef42638b12093608d8ee8846f033c13185891b4a08dc4cf80e3128e1d9c1268c9307a62f6c00088691a9a304c03682b6849b0e3464d423784c63694067858908f20dd411b818d091e0c540eac34f071a07542e44237819e098c11b80811b4a162425a8981110e27c43f38a3f107609344cc43758ad62b4c28d8374896b08dc04085891b4a17344be888313da1f8c41b8a3b132a09361c2843f00da318a11bc5891b4a14841b8822f114212d41c68237049a17344c089f1147e39241c28d16849b25f444189ed147624ec5208385049912d62908371114208bc254811286df1c9c1ee84a1170d098e08d8589117e28c42e68262845f11e42b68ad30a3a0dd20aac6c506d60552112c6c50d6a08941af8bd882ab1b1435a84a90a360dbc1af81db0dd2044c2178d67045e055425f43eb8956006a1e4c2631181031e063802885ef12a456742638fb20ba451a424d8442345a0cfc483033d091e6f7811283cf1d14294411b819e04040a08589023606d40a6848f0b36071413d831d062a11f40da8b7510d20d0c0e8828b03ce27d405b86f9031601ac0a1824d107a0bda0f3c6630cba091442a824d1c6206b208dc589019e079c0a08247023509760a581ac848f04045ba8c13048e182405c8ed2848f304c5af8325068604045ba81c5034a0c741428313048e183c12e8c7d04c60c0e6de835506a235341eb86df0191098e189828516be0c740e281a502022dd419283431826091c0e783eb0a4a097c6e083d71af50976307849d16be0c941a1810116ea09740e781d703c627d46ad86630c721c8c502425d96be0a1463b84790c1e04045ba832506860a2c18e828506260e340ea850d0f2e087412e876f0e221042123c51f048e27d40e7826704be01ac10e81730f020f22123c65d0cca215431483c902e608740358262823716240f381010282046c2288b75048e0c0a228c9770b1e0dd2181cb7510d207443078303068627d411086630cba0914323885517aa2a7c1e485390b8a291a1a1c343127d0c0e5ba886903a2183c24e8303129e0d0e2e6893a8547163c3758baa823716240f3810102822dd408d82478c1217343f380b91075046e0f380cf0b1205041a182a318fa04045ba814110d2074408d83250eda359c184859b043a050c19881a504f6091c32686510cc21a2431482af133a150c41784c0823731f45ba886903a212ec228811b0b9a24ec51d89f50516126c2bc86670a8e0f741ef89ed0dd628221a1c2a30685129610284a4868712b4080834316ea21a40e884bb08a2046c4f485cd127628ec4fa828b0936198c32e85dd0c720f6c39184c288a32dd443481d108a2173449d8a3b093612d2228c93f08a228fa266c205020211144e68ea3042d131614f8e64838b0c4c0e244bf81c61d9c0038c96834f21ac3ba81a70fdd12d64678e1f129d12b608081f88607221c522883b11a60c0c49f418d864e06d418a859b031a0d3e1a7808683f3267c0fc44878ac2159457a41ff8b1a08140ff84450e06393a222c29f01460fc20f3c0cf088a079c227c101133e039a0f3c445019e190c61e858907aa050408081e70976002c5ba8d4d090e074422788ab1c31079e25d800b138e26f44e1894b0a5a079a252c4af09d50c0e0e8830283cf26f4452885b03ce268a243c85710c2289c43c4485919e13b446344518936253a227c98113e228fc27888aa83cf07440f3444793320d544e34445924e033a159c2b3147d0ade4c4838513250a4e14986dd056d0506080814105dd0fc61028db0828304040a08c6f124e06dc6c285bd08f60ce414a820f07e1110e14a83f187e22f5a220cc7d107227bc713893c86f30a741bc43f38ed217343b240b587e602d221ecca3042e32c401a8502887708142c6843c886f356c2054405952609fa1fdc015053a080472743e5956e3a421c4cda311220b321bdc477114d0b9e637899f05cd0526142814886c3154c5c6435d843e29a40d6434f87d20d8a043c08706f50b9e08085cb05ca0b9c1a784f90b96174c50f42e785ce0d3c27e83d7145d0d3e080859318760b9c1a7847f0ada0d7428385cb06c2149418980a7108604bc1c485d1187a10ea1c4c8670ff62254459814b15d50d865bc835d0b9617444868e2511090d3e1a7835d0b260f9456885cb07120d8441143e594fe0d3e6638b7906ba172c76485cb05ce0d3c1b0c2890aee127474e83e50cc6197431c83fb0bb90d762c9860f06ba0d84173831303190fb62d3852508f635fc2a681fa8713200422283e511d90d86637835d16f238a4173847f0ada172c28e8ad305ce04144b481d106c21744384893d0b3a24241a4887307ae266a1b0c1d10a7d0d7663785d11c660b9c1eb835c869f23b41b083d711c105c6314817085cf040417342ff86a20bfa173c2e707ed0c0e1c48a7c85cf0b9c2cb859318760d3c18182e709f2))) (q (ReplayFast.packedGroup 6 0x4b4023863b02c6038c05a8941133e0dda05ac58903aa02d2023c12d002216240438047128e038c4cf81a7016a25041bb40b5933e08142c48087000e25740ab84a90a360a42023c0110b1215ac04380b5128205ac23c811b06ea011c18a819f069d011e04380110b1202d44a0816b08f2046c1ba8d61025a02cc1048046816720640144047810e2fc40238d13057a34743a280e9012e09a46598ccb03320cec059884f018105ae0578d40816b0814008815508f2046c0c6801102aa11e408d83751ac21624096820502d6082435a84731b9a02d20b5c011025a080410d81eb1ab6055423c811b06ea03a46b08589040a12dc47980b482ab226c1ec412d840a00442c48087025a18ec0b5815512820f541bb415587aa1624043842f02aa25720b5c011025a058e2c48d9b187504b60088589010e05ac4a38c8b02c616244a382050402021c3b3899f025a25740ab84a90a36044c0d3c3d9050a079436b416b840200440b58479035e069c0decb2d005106be008816b08f2046c102818d002205ac23c811b06ea35841028589010e06bc1048a2d0d6a02041c68bf31a8e33c469b8c591a2a0e6c1208856835f00440b584790402086c0d3c1eb1a1905ae2c48087015e23540b5419387c606f46454011819e0f54008416b800e058e4a08d40825b34fc3dd88a9017a1f1c4d48b231361001e0038d3e816734745838aab04a6315a028c557090d00b6003838d1a89008e04382bd1a52344c64783211995004600882050046018400780ff1cfa36ba011c0110b1a08140118e7d09d5008e00880510046071410280b30b1200b419480ff001e195c65840499d96304a016c1c50b1a0fec10280870672053410881f10e92003c02080ff08de04340b38eac8047004410280b3065a38b2008c0b3064a01442c48087057a04b40e2804915be008c107800b00c2336c62b8011001e00d411880ff191e2eec0168cb28047008c716404980460c9404382bd0432002c680821717e2336c0258a51012a344c03385d704de28dc5898195032632cc7528cca8047071419280870d3635840118adf041a082c0058c5719b6344c68e8cb319de09a4024819504e5008e19281c51ac21a6c1008491010e058c104800b19b62fc465980c119de02540118195035d058e005821b01821d245558776825b02cc1968e2d00a2162404381630d4e018401c8aff0259058e02880b3010e16240da832d065608046608947043611e40d381e30f2e10da059c0510166058c19940b3887601442c4808701661a9c030800f01fe14145a9812d928e3302059c05116be123c2c4808703820cbc660800b128e2db409684790daa05ac6b3822f0166102a0b5c4791ac20f4c205816b0a4d07065af808b03820b5c10880ff002a003c0f841c1810e08040d3ccc1128e086c0f88e9913ad04b616b82170cae03fa028c589010e02bc0288165062a04b41928cc109a6163410283fb034e070456f81e71b620a7c5738ea3090207fa0e0c08719ae077467e8bed0382025414282310716343a0eec195032632bc7528cc883830c5419c41a7810e33f419282bd065a346c13581fd146e19640d38adf149a1a8a0d3ccfd1a3609ac5f68211012e09fc11d8a4f0e923122028c589015e021c15e805115be31540ee83250372335c04881ef09a6163410283fb19fa069c11d82851a3609ac20241a7810e0af41188d0f038228dc32c86a91a36083c6768d41048225040d341ef815e33020eec0af025b021c21d8cc080a3162405780871982021c2c682051ac60fec0288d0f173208c2028c087040a33f46b18bed057a175c6e185e90372335c0288c8b088a1d1407480df14d600ec09640878202021a0eac99f085d02d61c6886918260d0c3078cbb13a9007618e801c80372e5c00d8c1b10ce02d2073c3e30ecd016e0a281e506d2148c14281d51af6039c108837900b507565cd8077144a15ac2c7820103ba075411c884905362b3c5d541dd8ad6169c2548b0903de2e4a073c58f0989021e0738087187a033a073c087048e039c2918e7f0dd2077476d855503a9091e067808701ce091c23e811a848f021c0738247028b148c1898285144a2e6c5af84890e222c240a24247819e039c043847b0237148c0f2856b144a35ec1d78d7e81cf046c2c4826301cd075651282db0471039e1238a3081bb11e45908d5b06ca1022043c24d019e021c4cf885901cd021e067824d03aa0bb40438d9b05ed021e17680cf049a06dc2cd81d512820dbc24780dd0052021c0f581db07ea0d8a06ec3150ad614840cf8d6501ba132a1b7c0cf049a0754176892706de1c6c01481cf036e166c493859318d2172c2e8844086df0f4c06742f7836e267c1eb805f08850bb608d8db503a9093617781d4848f22f417487d4816b0a7c05a42378952091c044405b80b60faa0eac0cf046e0754101c56b133e066c2c78da50406113c3b380e307a6093414d845105ee2eaa126cc130dd60bb40008bdb01060e344ea824d18f50bb6434806d05bb1b7c4ca424d82960d0a0eac237033609320c6c1b50b360c542478589031a075215bc5890ece038c1eb82b7110e20ec27f8998856f0f5c2c489e9056e11442e689ed0fc6233c51d89c312760dbc52042b78b121d9c0718bdb000221a42e682dd182508de11b82b387aa033a131c5cd079108de06782bd046e) (q (ReplayFast.packedGroup 6 0xbe67e800d19ee28843a383e7024e2b5c67f8cc5194a105c4b08b28803f105467f400d820e00c466a802f17ba33f415c812519062b5c170858f006600342c48a590f410036080803119aa00bc5ee82b919fa04946418ad705c2163c01981070146013452c8165007633fc662800d188a007c04789f919ee01c467d404d800a201201dc175027e056a019c3d5006233540178bdd057233f40928c8315ae0b842c78033006233540178bdd19fa04946418107057206e40ba8cc502fe059456b82e10b1e028c0068c45003e023c58e8b1f059e3a0c67d8cff1bd201c467b83c5008627e412d84c7052500ce4d38422805f041c13c803119aa00cc24a803b005e104401a8101015d00be01d8cff19fa041c13c8cf7009a0e3c2d28d0119f20cf459486930bee040408380e31906182c01784f90ecd013601d8cfd020e39cc0308c83001e040408781dd194a115407f819b0ecd00ee0198cfd020e09e467b803b19062bfc0878ca5009a018400780ff033633f41fe8a0719f1013667e810704f233dc01d8c8307fa00cc67f8491071e340467c841516521a5c300859508ad00ee0b2803119aa33fc67e810704f233dc739803502ea04046628cf9033a2ca402686931d46187404d81bf02a100ce08382790062335458e8b1f0066320c7398035020233e401d80af009a3a8c0518cfd0856169411e404d806233540ba8cc519ee0cf40268cfd001a3114015806307ca38340dd8ad719fe329459480a11d1102be07180df0152102201dc5b90b7a05fc094403399fa041c13c8cf70062335405b810f07fa32946b988e30066120c23b8179198a33ec0068c450776260c22f8cfe8067041c05b803119aa33f40878ca51ae62bcc006818f01563944752813f19d20fbc55f400d806233540838b1f007605f40c18181190602bc00683b907960f1c67d8cf7067e00cc5ee8adf071e33f41668cf90f921a2c5d186af16760e1a019c03119aa00ec0be812a801b00c466a803b02fa320c08a80af0062335401d8177198a01940be8c83013e041c56f803304f20e3c67b88e319fa340467c83fd009a0cf40068cf5019a14d468140af8062335401d817d190606040c18177163a2c7c1158d6919fa02bc0928bdd0066095c109403b80623354083820317ba06e467e82b9024a320c58c83d70075080e0188cd5020e2b7c01986f102020f5c67e838901c635cc641810f194906fe22f8cfa807700ec0be8005131d001e08080068257080c641411584062f72066c4530b4a0332018c12b022900361078a5519c633cc01884bd037e0032095c12b1906048467e412b820e04ac5ee82790146041c0958bdd006a040406f8ea31c1a1d12072c10101c9080e0928cfc822b33f408a8ca483ff05a422e81fd82ba33120f7c41519f904ae0958cfc83cf2acc55885be828f051c30341e3831e087414141e189562f643f541dd8eba1e7440380b9112d07562b58523038207946d08313050a16fc1e682668383156c76d41bd8762319a0d7c56b0709069e10e84b6833f088417a831d091d064e51d85cd147d06362c08579121d01c619f83bb13fe17d4038414d890a22fa02dc5891876008e08085a7010e064c003819b133e069c25680e3031a008c08085a70326001c02d8285133e0ca40b5851b040601742fc8a510529016e08085a70326001c0b5814d095a067c254851b044a016c28b83d3149e08da0d3c58f0949067e08085a70326001c2c784a5032604042d38007029a12b40cd80e3010e06361f983d50319064e0db8c3d02d60cdc28a402382d62d7c0118193187216ec28a41938202169c003418d8016323a011c02310b2113a011cb5f02d6008c2b1829d04621462011c101091e12b40718b5f0dd6163c0b588c305b236fc6b084b7040a066c080808707aa002c64782f30866008a0b5c5a706120c9408080cf091e30e41518006827f0c94184829b027e2b620b3c5a51a99058e4bf85a51841055e5fb821e82ab0c7c2864145844224a410f412d92b216942e5895682472504173411b8a56243a02ec56b00b9044e36d8e5e8183008438240b59bb22e8c20d8af9166502be12c82d080bb14846ae4047810e3502003c2b3000d00b61b48028800f021c003805d005a267c023402d80ba0044003802d016a2934043802d000e250400881e100ba11e408d80b51a020af410c8bf114a2344c2eb8dc30bd202bc1a7808118ae0154060829915fd030623c856b098e3aa436a8cda815f15ac29080af1c0502d623c81bd1ce615ac10880290a4221ec057c281024501760438589000e25040b5404781c6064a003c0110ad600b40288007010e162402e8047149a10f202ec947133e038c3b38c8a800f16240578589010e0f6442e8006808f00442b5802d00a207842c4808702aa11e408d8219042e07ac6d2818d00f6304c023805d071a2fcc6818d4718b234dc69e84d91cb9011e23c856b00a2021c28184c7008d0176254851b0226103c768404785021b5416b8ea502cd00b60088201040a011c106820b016a01741b48029005a033c0a68145056d00b61b480290d6a16240438d9b06d6356c2038c1d0e2a378c01640b584161ad410682050b12021c56f8b9b08a2072405a89471a82392c4a0884710c2214c3ba8aef10b502d635a8b9b08a2162404380b3071a34542978dad1c91011e0088589010e) (ReplayFast.packedGroup 6 0xcc01785a50fc61694019802f1da500ce08082ee80631d9c715402f820200bc2d2803105c6233c2d2802f00620b8c5ce4031805e169404381ec805f040417480871c7100ae2b589ac804f120c18d807903c60992009c019002607c2012c8b902990086110828f02a900362b9818c8013009c66a80091906003467c802b005e00940b28021026e09e467b8cfd11c60ff457287ab0d2634040cd82230f6a030c4a0809b0311008667c8bdd006200246418021005e33ec67c800d1de50096017802b19f2009c66a8cfb0012320c00680250922125467e8cff0066010c09b8bdd00760e646228e87135e1a5c67b86011315010e67d80091906003408180fd1ca2222c37580ad198a21f422f81ca806700940158b1d163e00cc021802719aa0094019800900ae162424a8c831116039a019c02719aa009467f8cfd005e00ac67c8cfb001a04dc07c8bdd00760e64622812d07ae35640194025805e009c66a802b19f633e41a08009190600346b98bdd19fa00ec1cc8c451d0e21444d786970bee33dc30087c907fa0ee4012845a808701440048b5319fa320c00681031d4a359c2c48057198a3bf43b3875f0f62052c259402b994a33e467f81a119fa10640048c8319f6003404e86170d0a0134743402799fa010c3618009190633fc0138cf707fa124c006802b021e1162021c02719ee33fc5d18b2919f100be67f81ef19f1009e67c8cfd009a009a015c41519f1009e67e804319fe065c0d2800919060034249805317ba00e41d48279027a009c0d58091188a26bc1e3837d16a200bc1ec80ab0365009e0218cff032e33ec0048c830c5e1874015862f0bb6009c1e38009190633fc0cb80430926014c5ee83a900720df40d28279027a02ac017cd01042618fc52a82611572180c175896e804f3114017800919061c04021802680a7008430988630919010e0048c8302ca05b4021402f805e3402019c4150012320c00689af052a33dc1fe80df1651009e01980271a0100ce671806b1a06002403a816302021be44048649101a14ac40840278012320c013802f19c6340c0198cf500d6014c03780758752085a037c0db0476002458e8b1f07b2139417583c3078a073436a83090322202a029c00d0d222f741d480091906009c1ec8cf905d60ee467d8ebf0e1601d2019c24304da14d4037402f805e2f741078cf5075214e40b1402f801a2eb42f48ba31a0633ec67c8341013100ae662809f08be0542012cd59052900260048cf8803f038c07080410b5d00260048cf719fa00ac248800d0722007c1fc8025194a3b0436180b519fd0096015801f08f2002420480a90e8e21cc1fc8cf719fa0e440178491001a2b5c5d38cd5198a03fc09a8bdd004a025402985eb0bde17dc2fd8c4b151e0ee4079401f805e00ac58f801f006631146d9808f194a028c1858afc811f007c0158cfd001233dc1c8841900e20f5c096407181d610aa019c01f19fa002467b839100560f5c0198ca5083210ac0964033803e00ac1eb800900d611ec67e8cf7072200bc0068b4b17ba0f3c047851d0dee134c05d401f99fa002467b8391005e00343b78c4519f60eec00f8ca516962f743668bad007617a4209867f15ae0ecc0ff8cd4803f33ec017876f188a002467b83bb19fa0e4400684190d72241434b845d1af200ca004ccfd005e003467c89af188a33ec0048bdd003e00ea004c0d119f200bc4d78c4519fa00ac248800d075201c43538ca519aa10640488009025a05a437581fc81a333e40268cfc806705740194043935e3112018c39919f900260ca892108320024316402f933e00ae017802b006a010a015ccfd194a00ac20b8cfe8057329467d803119ee035c1c7800d008633e474386930d2e176c6bc8841198a03440b2817502f63354622802b01222cc2068c00d01ae0e3c67c8e870d2e35e44208cc5006233dc06883b907761bc462240d181ae0e3c482845d02b9010e01883ab01ad00c606b838f001a0ea467e8bdd19f2010c652841919f600c47438c450d2e26bc6bc817b0065010e01780d70086335467c83a917ba33f41c78cfb01a200344d78c45003e00c2068c16519fe10540688e848087028c021813301c900265d18dd9070e00240784035814600d409a80e481e71dbc62240d781e6035c67e8cf7021f0e7468040f38b4a03ca06bc02f01ae33f42d2890281af104c67c8cfd01ae2f74087800d078e311401d8cfa821f33e41cc800d19f600ec7438c450d2e2c6438885fb19aa05947428cfe81af010c03081350855034631b8e86817702ec68140cd819a3b8c3eb40cd89de0762017c0cd19ee33ec19f802f19fe33e41fc800d19fa0e4420a885f025a10b466a402f819a33dc67d833f005e0fe4006838f19fa043c06b80d10ede311401583bb06ae1a2c30a8ba30be62eb45ee898d19f22bb4652410f819a33ec08a8747021d04561c78cf7067e0fe420986d3030a311401583bb06ae1a2c5d18e8719f1043e00687bb19fd033606683a917ba0e3c0178cf919fa0fe467d8cff0682003420a885f0076335458c8c4481bf3bbc22d40cd87b200be0178cf880e304d413c403b873200c2017ccfb005e335467e83f9007601361cb8d0080770d04006885f19fd00ce4208cc4805f33f40068b1f005e0f1c1b383c5188a1ab467d8af30d4e04cc5ee8ca507321064018c3ad1759)))) (q (q (ReplayFast.packedGroup 6 0x15342a48569004a00cc1cd8055041a139c005405594ae09045294033962a09045a04025961e090459b401f8ad202c40198b6d003e22b402a8073004a08340048091021e064a048c8ad016200cc5b6805500e615ac4a0810301c22b12039c0b10ad615a40524055803e15a4058803316da22b42a48055004a3ae456d84f680ab15342a4820d09cd009657b85b50b6e16cc52e8109023a1d14054401f9b8a02c42b4803316da043427b8eb9071e064c0878009041a297445685b50ad616dc2a585690ada16cc2b78025012226ec05486e3003e2b5c0718a8715ba2b140b281990142015408c85e900e6053c40b80ba821f13645ae410d8a9a16cc28940b187aa04345b688ad0b6a15ac2a78dc508d202c45b4410d915a021c1a387d0821715bc017856b0ad2010c75c4109958a29740888af681ff15a40198c3b0b6a3612077c1eb01dd03f635e8669051209f407682cb09b61082079ca31106e387c53640cd8ba60332065cbe70195018e2ce87090cbe17442c9806316f103c65ec805f17cd00f601e8b3d09a103be14b8028803b197c2418677062a01740da801d06b900ae23d81c1005503ae2e5891881ab164c61d80d50ba2250404385cb01d603bc34f899f02be251466540ef8ba2250404380ee81d717444a0808701d603be71a803f0b3903ae2e585d10fca03ac22684ad138903ae4a080870b9617443f2859d02022de407581f9138903562e88941010e172c2c980d50b3a38d44e587e501be31f41cf80eb817a2b2206ac03f13961f9422680df1389000e0fb80030bb1019e0338b64819f34bc3bd8d34815b21540a581a70ee101962e98064814f07940164069941616942e88a0c80cf0aa455340118202037c0084065815a236406640638622033a02bc837106614ac41d4051856a0512013c0b7004d001644e87f900da211a001c0030b9617443a940038b4a03f438c80030e961d3c02b871f000a1cdc079806500c6019c3fa8627048a191c2878248800b03f438c80570e3e000c3a580ef00a21d042b580f100ca01a4031806708f2001456987250e5e3b7433d82450c82191c075824b062e144202bc0510e8215ac07880ef00ca01a4189812f0e76015c339810b08ce1cdc1f08479000a1ce41b080ae80af1d3c001874b00d2019c379810880a303c4001874b01de1d3437a86f30cea014438f831300ae042c39787370b56029a028c0ff01e5000e07980fd0e32000c38f806500c6019c152853700a20c2439787430cf619f412286410c521cc43fa87410e6e03ac06a808880a3000c38f80510b4e03f438c80ef00ca01a403185bf025e11e439d86190e6d014603180670ade16cc2b685b70ad61c9439b874102161944398400381fa1c64077806300ce0c4c193851f0e6e042c33e80570e5e0fb41168003025e15bc0288a810e4a056457e80bf1541000e399871900ca01a4031873b0e2e1b3c31587f50e4a07ec00184990952073c3a08355077d015e18980fd01de0194031806705e21d0c17c82fb0e4a0c74147856f0e5204bc36880571b9a0cc42d1824f1861042e07e871901de019403480630c5219cc3fa87170e4a1cec2b7812e821321c43aa40ff80c6019c3c640fd933e03ba079c1010e4903be2d280ee81e3040429b40ef8eaa173c39e40eb869201a403180670e621d046be83710e65025604a80ac81cb39cc2d040df8b1e2962067c2ab16c5033615580ac81532a9c55485be8073104401c8d0c80fb222421a89f080f701ec077807c807f00fc0548927050d02a660784390b96174450f4095843e02a2048c0cd016e02940808025017a02e406f8091012a30ec240888b062a062c7528aff04f20432048c0a5016e040401280b9017a033404a80df014a064c0808025019e0394518849b036a120444589ed0512287404888d514110246346809108c20952072c19309da06d416a40cf81be033c16981b51425033e0c984ed1216037c0da80ce819b02940808025017a025405c80b706b6120444580e1019a174407240e7850a21b2072c123036a2842070c0e509f2038448040e581ca09dc07689de81cb13bc279827701c303b44f340cd816e02940808025017a02544a080b906b6039c24080e113760334027810a819b048c4458bc1019a09d413c8afe819b002c06688b081c302940808025017a025405c80b70242042408f811d01c20d6c4a080e481cf1204445810281c3038406f40e58902222c3e58d57195d0386657800b090206941668bed0f960f9c75281870caa3b5a06fc82f1051033623c888b16a62bfc1b685570aba15846ad80cd128208040c98567194e136465c40cd9b9e09e45e74095812a04e44db82e709e626ca052c0cd0fb61f4c27c8192803f02943728175003d036e047819281af18d427b8a7c81a316943cc85cb0f35030e0b58450814f15b405340bb83323b1205ac1e503aa00a2057c3e715062494581899f131e109a056ca7f0b4a22d2055c28b03a2181c331865d0c8e215453c85c51ca9024e1428092815324b42d2892a813b0a243528a8881370b1440e409994de2e441ca8b82812b25044db409192ce107a047c08705cd01d61b582c280df292c2d2878480a711ec421404186d611e445d8041015d01462db8551060d01362bd83dd0e69001600284791b560d12017c107005d010e04382e70efd00ee0178eb88067) (q (ReplayFast.packedGroup 6 0x290c2ce8e55028e113418e827b193a1f9201cc0170052333c00e4029998e005c1cf814101aa1c2432f82290ba224f41458e6d0c0e20e40e7802d02ce112401c8089069200a41ff4039910a19dc0cf8a42803b00b400e403788f60232014c51b095203bc1bd81db0e4200a200dc47b00c5005e0018db4802b0504068860700dd00462c980030fd1003e3778012801706dc06e80ca801306dc0784003811e0404173894101aa1c2436c800300160a540e784c10a86197c00480bb001e0c9c066400f85ce250406a87090db2000c0058295039e003a005c0bb00120b9c25d800a801f197c054400b810a0524008400985ce331c06a87090db2250400180bb0b26002415081cf052a309461d400987ee000e00185ab01b5000e0018475017614942d48066800703841cf82e701aa1c2430686770cbe1c1c15e83b90176004c004801b000602c41f0849d093e172c41a814b1b261dc40d68467034609c419183b512621a02001c39f05ce0354384865f001219dc05d801b0026000c06f800b0b96207a005c2e7073e03543848677029606b418e8b5f0175000e17380d50e12197c1cf8009043e02dc33b80bb0036000c1148cab02ce004c17f8b770172172c3db89a501f2031409d4009873e0b9c06a8709001202dc27481cf01c202ec001852501ad0026173894101aa1c2407086d900120d24565800a8013003c00480e11672002c24e82e701be00542e8891a802b15741ed839f054a0b9c06a87090cbe1c1c05d85750bba0a9c2e980910129003e173894101aa1c2407086d914fa002e2e5893880070b9c06a87090cbe0e7c00180b7043e002406f803f1282011a004c2e701aa1c241148cab02ce004c17f80ea800732ac001800f00c200241738cab073e03840018017017612ec007837f05760a9414f8015128203dc1f884b9001600fc16f40098006005423f80388007013c001834905ce250406a87090db22b2c1148cab02ce004c17f80e113820354386863d1282037c01f83a680070b9c06a8709045232ac0b3801305fe03841cf865f0db2250405d8003039e00dc0eb8a7d0c0e039c48a4003817603fc03c816101760b9c15e894101aa1c2432f839f1956059c0708adf020a01dc6e08009038601ec01f8003055a0a3402540038012059c15e8d2d1992027c001407b86f208e2025cd2d0007012c1a58353000609ac68d4077817601e403b807a820b0944106800919de34bc6478ccb1a26012c0e181d30696027c137800281ff02ec2928bfe81cf11fc60e40e18b4e036e05d809118dd035e14283130126085205dc0bb0209033e234801281830c941848c39018502ee1738941010e03543848969073d02ce5a48012816315d40f440a992ca035a052c34d02cd021604285ad062a0a1412f83af0425021618a80a5041e021419840a5850a0c543ff40a18862059a04cc34906a22a5c0b340258862009204bc0bf107d0246292847b00cd009e0e882b08037181c10f81cf004d002e005801a811b002c0d44073801638f2034c00b1085019e0058d7e80c7002c569404399ba2a946d1403b808600ea028ca47127e234c51a888700a2291202cc1d10c95014624e821f0cc6091414581d100a21b2202acc6f003a01540ed8055003a016401b80dd00b2293400e405980aa19242c98c3b09ee016403180cf02cd018e212800b003a015423c84c715a6040402c84f7039e00fc2b88062803b0154014881900aa019c02c810102ce00a417e85930b9617445ba8c3b18fa28ac7198449127a167400e870880cf0154059805505fa016408081670b26089c16f40598202172c172405585ce36d2009c5a50025014e2958634808b13d40b340138026275201ac35102cd00ce0058052804b0f5c0b3401986aa2b8418040138b9601a2005c54f0b6615b42b485b70a9216d400c800b004a017c6e28033004a0064009805f0216002c2b4856d047e2dbc5a3853516d900ce2098429055200d455a8aad03ce3b7c0194025804a002c00c80130a9216dc2b4856d0a9e309c5518898804b002c00c85690ada042c4a384131ce6019a005c0190016017c012400b8ad615342a48569173e1384005403389aa064a012c10b16c9006600c80130435007e0ef89be8033007c00c8a63004a059c5be839916fd00961d58019804a021c00980330032371447e4033808a15ac2b6837f07a20e02012c01f14ba2db45ae802509aa2dba012cb5b16ba0e6c0098b47012e16d42b585b70ada16cc2b7802517722d840608ebf01521a1461a85f3020e0162012c013168e025c019888116c1007e00980ff168e29745b78b6d012e0232009cdc5004a007c0b3856d002608241068a6f14ba01cc04387510961004e6e2801f0ad615a40058dc5002615ac2b48b9117522cac5b684dd01b6039a019cb5b078e2a1a012c01f02ce00945c88399173d009600f816707460e6c5c54013803e059c2b5856d0ade08ec0128013041e3724048402584760094019801f02ce01545a88091813201ce03983a114c901ce1c9839b14c5015654a8a8d07362922019c20d0a921534273801f0ad615a4005801f02ce2a545c88b5100e5009611d802500aa024400f816700662df41ce8b8a81232e4402ac01f02ce0154019807397060e445cf4055803e059c1cb839316fe00ce00f854d0ada16cc3a885130465009600f81670ad6) (ReplayFast.packedGroup 6 0x10201fc02f016a15f41448a890cba19a4164831d063e0ccc18485cd00a500a601e80050b16040405783d3050a169406a802f016a011c03a806100ce31d4014831d091e0204018806d007d00a654486650c9e1974334828905920b1c29e81f3060229c406c4005850a04042d280d5005e02d40028309018201f40148333063a0164023806101760a2452f40598052001414280c10206169401e80d5005e180c28485c303e900a600282850182040c1e985a501aa00bc05a81b5065a02041ea80590d4e045c01480bb1bd603dc08c809b176900a65e38caf01f632b2002c3d5000a0cb401e843b000a00a408085a501aa00bc19681b5034a02d408180630dca02cc5ba80738092399c064406381aa00bc02ccc8d191231c42e380ba8053169408080b5133e0162002c03d0b4a035401780b5124a00142668aa9000d00161e982850b4a0404530808101aa00c463e80050052026a02cc0d5005e038c4a38c8a80a303640288b750c1e034c05580c8808b01b402b403d850a169406a802f00b2045404a8045021a00f4069404581a211ec03183d7008900f62d280cd050a045404a8059007a169408080d5005e046c08885ab00e600c4036804882230a1404a80590b4a376c06a802f01a202d411884b70c1e02c4250810e812b169408080d5005e01640688285016a146c30780b1094202540698b75021f051406440958b4a035408a8101005e016408d8521021e2dd406882850182003408880d10a36183c25080b10a4216e405a8a890512198c32e85dd0c8e0f6c06783df14f6025208dc0d1050a040405a84791b3601145b1807700de15e4031851b0a42183c05880850942051402980c100822a2414486630cba177432383db14f6033a031c28500ee04045b180d1016a018c6ed8053046212dc30780b10942051208ac0590b4a045432480b0822b169406a802f1a8d044e02081118b9a0182087c2850b4a034c080899f010a0124040806d006104362d280be80b31694068810101b20c645ba82850202169406a802f016a01640868663004e034a086c63912461734063405980ea016403740b58b4a040405a8b74817f04045ba40b59c7602d405f80488217011c05f803e816b02d463e410988c6183a05cc0eb019d02d649385a5133e035408080b50b9a011c05c803e820f0744069410588f2002e00580ce81ff0e540b340fb8732059a07cc44b02cd03de21f816681e713ec0b3401388d6004a078c46d002503be238801281d70fbc00940e78b52004a070c04302ce13ec70180d880f7163c057404b98ea01ec18f804a809f0a2c144804e81bb151472c84c30d76150c6bb40db893a29d2001c003104103660018ee880a3000c02840d7800603ca002c003000903560018eb880fb000c03e409b8006026a018c003006103460018192819b000c16e40cb8006111a064c0030685031e0018e1e818b000c5bd40bd8006032205dc003040d02de0018782816b000c30440b180060e32054c0031add029e00189ec8147000c478409f8006247204ac003130d023e00188e6810b000c4ca407f800620da03dc00311d501e6001885a80ef000c44140758006221a037c003148d019e001899880cb000c4f840618006243a02bc00312210156001885280a7000c49d404f8006237a025c003122d011e00188d28083000c485403f800620ea01cc00310c1007e3128a88802f000c483811b12150046001810100220a1401c80171dd2074461d801f133e015c016c0030606183a00bc003071a30ec016804b036e007c00b8285007204044cf803f00ae291c02085c30102265403680470001012e6d28dfb068d011e0b38779069a317a01fc5cd000630ec01681b7003e005c1c68285007229144cf8057007e14cc0208081133201b463283b100261bac1ea8112808314840f08b0d041e2f9a01fc0030a6632646d98c6b00da0f4c4cc402d800600b475c40398006220c43f852b110d00b6001838d1b4a129c00f8101002200a469c801c8053000c54c81ec803b000c608401780060e346d284a70202004414280b7017e02f402b8eb9062a06c400b81eb041e08246fc807e802f2c346fb85b90a420362008c00311a6014c5b1400b87d2004a001c00b0022005c001801500aa366c6394003802e0044005810100060154049816b064a1db46b3829b018621d40e480c705ae076c0e380f7174e3ad407d88c88007005c005814100060e3c0538043005a0dac03a8d91003a017c6978c5717e20d6469d401d802e002c080802d008231ba00ac30f18e50046637800b0006004444d8db4802300740b38011133e0354384865f128204040a08295039e00a430f80148053249c005401d803a002a008c00b00aa004400ecd9b002d00460058055002200740058c33081a16e416086e901462c0200ec1410ae2002c02a801100ea00fc2ce87090cbe00b40e7810100c9002e00580b5002d002e63785cb007213dc0148cc7002e0e7c08081410ba2030400e890d1c66073c0ed81eb1b6e199c387859d089211340b387e5133e017c00540398052331c00b839f0282146c01c85d1008e018c06080bf08e224345398012808f17440d788388073005c6638449089a059c01686c506be174400487e48053174400b8029003a073c663839f028238cc4868885062224f46c1865d0cce2154387803909ee))) (q (q (ReplayFast.packedGroup 6 0x6dc00a801900a60044043805b1b4a183c05881448023001403b8b6300de021463e8041133e020403f801f00da009c35a805f0c1e086c0088020804f02943bc80891bee02c46304019800a06dc05a80010b36029c1a380a500990056145828900a6166c020400796c630ec05a801905160a240298041002a021c6b3807f0286001a00cc08518fa01dc5b18003187602d403782af0cba19946cc86290032029c000801300a60f7c56a8e7b009217040d7810880330f742bd85dc802703bc6c2899f0102004a001cc3b016a31f404280d9017a00640808b63018e000c2a28382803300f461d4017814a0dca005c001187a005c000ce3b0001000e1aa82af0a8a199432780188003000c3078c3b00860c24000807f006600140db8aa3092e004423d80cd007e02040de40039876002c6c285b9176e144a000c031017e0a940198309000630ec63e80490086009c01780d5036e2a8c24b85b908f60f5404080cd007e2edc00080a50a261de40088c60804f31f41ef85cd00c2012461d8373009600146c28aa308f60204008802680970d2461d85cd006e032c36280d8808f02941e04003817e00cc05a85d5000501160858c74808703bc6c28004807b30f400b4033833600cc215819b046a037c432403981b2031c5b18d6d008100ce5418c3a8063272c06140299dba183a011c9270009007e042807f018a308c03b401d800a30ea009c045006100361a38004800f0ac4332803f02e1001605a85a501aa00bc0028017133e00cc005801d021a001c18e800d004600a457881a50026050c00f81128053169406a8005002e267c019800b003a0434003831d001a008c077860f005e02d402c865d0cca2154327810500961c9c05c8038801b183c017808b010200340588027807e3162011c007063a04342d2801d133e00cc00b800501aa00bc05a802300b2199431481531b3e00f40b94023863a2bc40d28113016a011c5444007821a1694005801d0c1e267c019801701aa001c06080270046169400e899f0066005c05a86650c5200fc4018012804f008c06683b10cc6190401f83bc80471ef408940078046043400e800b133e00cc00b85a5016a03bc003803d0026020c0748000802703bc009400781ce183c06a802f043e0a2c41f81570cba050c1108855016603c403c80eb1582001c01c4023821a16944cf803301aa00bc014865d10aa0974064401d8b4a04045ba801d002e169406a899f0016183c01780b50046044c54486630c8e034c019847b0086013c29080d9093a009c717872d00e2087403785c31669007600b85a501aa267c005860f005e02d401181131512034c019847b00861994314865d0512013c29080d9093a009c038806f0afa17741ed80cf07c20072027c60f020200bc05a81131512034c32e88550512006c02880c907ae22342648e5500960d2407c866a808702d4544865d0c1e03442508dbb07b6199431486630c8e02c428580cf04fa00761ef8461003a360463e402388f61694005860f133e00cc080801701aa00bc05a800d016232445b880e300f6001a006c205018202d4069802901921974110885502ae1dc418e81430296269c078400b820216945ba8055004611ec0468309133e005c2d280d5005e02d402c804f0cc6197433286390cd21af42f38113001a01f400580d1095e007456080ed0d8e012c021888d01ee0364098810701a6032418f806f01c22c1426080ff1d1d002e005801c801b00bc05a847b011a0c2405c88d700e5002e0068669009e2b04363804b008603dc00583e101f9015601185a50226169400b899f0102043401980d5005e02d454486650c5200fc0b981a5020216944cf8925006100ce2d28048802f005c2d28c250091005e2d280d5005e005c02a8b5e802f00cc2d28075064e183c23c810116ea0c4c00280d5005e02d4331865d0cca191c334862900ae03242d5850101b204141d8809b1c5e0c741928017084a0a2403140578cca18a432e8855012a02cc0a1883f14ee05ba019c5a502022dd4002809d00ea04042d28b7501aa00bc05a821f151200cc02b80a30122010c0724075820216945ba8c25000a035401780b501c601d404f821f1512028c019c0330126023a051c0b500ae2aa4048409f82022dd404ec6650c52197442a8313016a0334048803301ce025406440758b4a03540028c250202038c5ba8313005e02d45af81c51552069404f80550cca01d431480ef02de14040a180d901e20f6c04e4055820201545ba409f82022dd432e805480eb18cc42a83130cca18a404a80c9013e036403a809c813f28943dc80f5043a183c0588d5e813b1994327830118f9026e1898335034a05cc0b7806b02862e6c186830501b2036c307409584ba29dc6cf402783a22a440134039814600e403282bf013d018e01780630d8e019203ac3df18f901c61eb80f280c700bc2e68b75013a029a02cc04f0559015605a8a8900520c9408940478cca18a401f8172808b012401fc0d300da033201ec04500a900a605a821f019100162d2828507a600f408080d5005e02d4002858b015e00a40da832d0102038c0188c8d1912034c02485c700da019a014c5a501aa00f4002858b020202bc01f8071005100fe1428101005e02d46b180231b4a034c307801116ea036424e810e805304042d28b750052169406a803f0b9a) (ReplayFast.packedGroup 4 0x403283dd01a6379402480b5000e021c01780d5068e02dc2008df3008d001e0018c7d0b9a00f400280c9000201941ee8de500920304030800d002d001600185cd003a37941528c3b18fa0124022803d01a6001400380d903a2026406e400782960f7c00486230d662b543fa840300ce01ac1a4847b0a420f3a002cc3b003a03bc6c240039876000c002899f02022d8c23d8c7d00fe001c0178d8501a9001e290801b00a600ac03b80b5043e197400380a7001e002642a814b015a00a2003c0b5043e199432783dd004a1002002c00302022d8c23d8c7d01b200144cf807f0012014c00d80690a3a031c30780071b7900264cf80a701b22d8c1458009010e00ec01e83470142035a004c3dd016a087c332864f07ae00d42014005933e0012003c3d70069001623d80b900fe31f423d800b00a604045b183df029600146c2803b00de171c04b400580fe052c5b180b508ca34ac36580870cc200f401c4003820230ec01e8b63187602d463e808500ee00142a1800301aa00bc56082ad014e1994000862900a6004c56a899f0091000e61d81b7000a150c2a08b63000602d463e8085000e073c15786650c9e100c0528e23133e1eb40044007800e034425086b50c1d001e58685b91b09001603b8b63000630ec05a806f010a31f400381cf000a)) (q (ReplayFast.packedGroup 1 0x6080800116e6000a000cc3b007a001400185cd0152379463e80490192034c184800100ce017401b80d903a200b2000c00318fa173401e80050192) (ReplayFast.packedGroup 0 0x169400080231875))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24289 : (runProg 6 (evenMask 217) (s24289,get4 s24289 0) p24289).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h64 h69 h79 h84 h92 h96 h103 h104 h108 h116 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s24289 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4965 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z945 84),(R Z5829 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6870 u101 101) u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3386⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z5309 u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1205 u20 20),Z6054,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u126 Z2393 126),(R Z7091 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3608⟩,⟨⟨(R Z543 u67 67),(R Z5500 u120 120),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1495,(R Z6340 u111 111),Z1495,Z1495⟩,⟨(R Z2689 u20 20),(R (R Z7595 u92 92) u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3840⟩,⟨⟨Z692,(R Z5707 u127 127),Z692,Z692⟩,⟨Z1763,(R Z6616 u108 108),Z1763,Z1763⟩,(R u57 Z3033 57),Z4795⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5040,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,(R Z5852 u127 127),Z1032,Z1032⟩,⟨Z2213,(R Z6895 u101 101),Z2213,Z2213⟩,Z3447⟩,⟨⟨(R u1 Z398 1),Z5375,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z6122,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2518 57),(R Z7199 u111 111),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3661⟩,⟨⟨Z559,Z5561,Z559,Z559⟩,⟨(R Z1574 u32 32),Z6416,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2815 126),(R (R Z7714 u99 99) u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4251 u127 127)⟩,⟨⟨(R u7 Z723 7),(R Z5758 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1834,(R (R Z6696 u108 108) u116 116),Z1834,Z1834⟩,(R (R (R Z3119 u92 92) u116 116) u128 128),Z4842⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5203,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R Z5869 u120 120),Z1082,Z1082⟩,⟨Z2252,(R Z6955 u108 108),Z2252,Z2252⟩,Z3505⟩,⟨⟨Z461,(R Z5407 u127 127),Z461,Z461⟩,⟨Z1347,Z6188,Z1347,Z1347⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7297 u92 92),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3722⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z5660 u120 120),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R u1 Z1672 1),(R Z6486 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2945 57),(R (R (R Z7764 u92 92) u108 108) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4687⟩,⟨⟨(R u1 Z823 1),(R Z5785 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6749,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u64 Z3217 64),(R Z4873 u120 120)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z5283,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1125,Z5996,Z1125,Z1125⟩,⟨Z2313,(R Z7015 u119 119),Z2313,Z2313⟩,Z3566⟩,⟨⟨Z488,(R Z5453 u127 127),Z488,Z488⟩,⟨Z1393,Z6260,Z1393,Z1393⟩,⟨(R (R (R Z2660 u99 99) u116 116) u119 119),(R (R Z7488 u116 116) u119 119),(R (R (R Z2660 u99 99) u116 116) u119 119),(R (R (R Z2660 u99 99) u116 116) u119 119)⟩,Z3783⟩,⟨⟨(R Z650 u69 69),Z5691,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1743,(R (R Z6546 u92 92) u101 101),Z1743,Z1743⟩,(R u121 Z2961 121),Z4742⟩,⟨⟨(R u84 Z901 84),(R Z5804 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u57 Z2095 57),(R Z6811 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3326,(R Z4900 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4996,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z997 84),(R Z5835 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z2183 u108 108),(R (R Z6883 u116 116) u119 119),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3413⟩,⟨⟨(R u7 Z305 7),Z5321,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1239 57),(R Z6064 u92 92),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2407,(R Z7128 u92 92),Z2407,Z2407⟩,Z3620⟩,⟨⟨Z547,(R Z5505 u127 127),Z547,Z547⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6360,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2735,(R (R Z7628 u108 108) u116 116),Z2735,Z2735⟩,Z3859⟩,⟨⟨Z700,Z5723,Z700,Z700⟩,⟨(R Z1788 u39 39),(R (R Z6632 u99 99) u101 101),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u121 Z3048 121),Z4802⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5045,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,(R Z5856 u127 127),Z1046,Z1046⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6900 u119 119),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3456⟩,⟨⟨(R u65 Z422 65),Z5382,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1302,(R Z6132 u92 92),Z1302,Z1302⟩,⟨(R u121 Z2538 121),(R Z7244 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3670⟩,⟨⟨Z563,Z5568,Z563,Z563⟩,⟨(R u96 Z1634 96),(R Z6440 u111 111),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2826,(R (R Z7739 u92 92) u116 116),Z2826,Z2826⟩,Z4363⟩,⟨⟨(R Z779 u32 32),(R Z5767 u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u104 Z1857 104),(R (R Z6710 u116 116) u119 119),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4848 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5207 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5954,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2256,(R Z6978 u108 108),Z2256,Z2256⟩,Z3521⟩,⟨⟨Z472,(R Z5412 u120 120),Z472,Z472⟩,⟨Z1364,Z6200,Z1364,Z1364⟩,⟨(R Z2607 u116 116),(R (R Z7358 u92 92) u108 108),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3735⟩,⟨⟨Z606,(R Z5669 u120 120),Z606,Z606⟩,⟨Z1712,(R Z6496 u92 92),Z1712,Z1712⟩,⟨(R u121 Z2949 121),(R (R Z7799 u99 99) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4711 u120 120)⟩,⟨⟨(R u65 Z849 65),Z5790,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1965 104),Z6755,(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z3231,(R Z4882 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5290,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z6008 u101 101),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2342 u101 101) u111 111),(R (R Z7031 u108 108) u111 111),(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,Z3572⟩,⟨⟨Z492,(R Z5470 u120 120),Z492,Z492⟩,⟨Z1410,(R Z6284 u111 111),Z1410,Z1410⟩,⟨(R (R (R Z2664 u99 99) u116 116) u119 119),(R Z7518 u108 108),(R (R (R Z2664 u99 99) u116 116) u119 119),(R (R (R Z2664 u99 99) u116 116) u119 119)⟩,Z3793⟩,⟨⟨Z654,(R Z5695 u120 120),Z654,Z654⟩,⟨Z1750,(R (R Z6558 u92 92) u111 111),Z1750,Z1750⟩,(R u126 (R u121 Z2992 121) 126),(R Z4750 u127 127)⟩,⟨⟨(R u84 Z905 84),Z5809,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u121 Z2115 121),(R Z6840 u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3351,Z4921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5001 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5840 u120 120),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z2188 u108 108),Z6887,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3425⟩,⟨⟨(R u7 Z336 7),Z5330,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1254 57),(R Z6080 u101 101),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2454,(R (R Z7136 u92 92) u119 119),Z2454,Z2454⟩,Z3642⟩,⟨⟨Z551,Z5540,Z551,Z551⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z6380 u101 101),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7649 u92 92) u111 111),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3866⟩,⟨⟨Z704,(R Z5744 u120 120),Z704,Z704⟩,⟨Z1820,(R (R Z6646 u99 99) u116 116),Z1820,Z1820⟩,(R Z3069 u127 127),(R Z4812 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5051 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5860 u120 120),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2244,Z6920,Z2244,Z2244⟩,Z3471⟩,⟨⟨(R u65 Z430 65),Z5390,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6162 u116 116),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2547 121),(R (R Z7254 u92 92) u111 111),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3677⟩,⟨⟨Z570,Z5577,Z570,Z570⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),Z6452,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,⟨Z2840,(R (R (R Z7750 u92 92) u99 99) u108 108),Z2840,Z2840⟩,(R Z4543 u120 120)⟩,⟨⟨(R u96 Z796 96),(R Z5773 u127 127),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1879,Z6715,Z1879,Z1879⟩,(R u126 Z3199 126),Z4864⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5231,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1105,Z5972,Z1105,Z1105⟩,⟨Z2260,(R (R Z6994 u92 92) u99 99),Z2260,Z2260⟩,Z3533⟩,⟨⟨Z479,(R (R Z5416 u120 120) u127 127),Z479,Z479⟩,⟨Z1384,(R Z6232 u119 119),Z1384,Z1384⟩,⟨(R Z2612 u116 116),(R (R Z7393 u108 108) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3754⟩,⟨⟨Z621,Z5675,Z621,Z621⟩,⟨Z1726,(R Z6520 u108 108),Z1726,Z1726⟩,⟨(R u121 Z2953 121),(R (R (R Z7828 u99 99) u108 108) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4725 u120 120) u127 127)⟩,⟨⟨Z882,Z5794,Z882,Z882⟩,⟨(R u104 (R u103 Z2057 103) 104),(R Z6761 u111 111),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,(R u64 (R u62 Z3275 62) 64),(R Z4888 u127 127)⟩⟩,⟨⟨⟨Z269,Z5301,Z269,Z269⟩,⟨(R u7 Z1143 7),(R Z6024 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2377 126),(R Z7043 u92 92),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3583⟩,⟨⟨Z515,Z5479,Z515,Z515⟩,⟨Z1447,Z6300,Z1447,Z1447⟩,⟨Z2669,(R (R Z7530 u92 92) u119 119),Z2669,Z2669⟩,Z3806⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5699 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1755,(R (R Z6568 u92 92) u119 119),Z1755,Z1755⟩,(R u57 Z3019 57),Z4780⟩,⟨⟨Z915,(R Z5816 u127 127),Z915,Z915⟩,⟨(R u121 Z2123 121),(R (R Z6846 u92 92) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3357,Z4940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5020 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R Z5846 u127 127),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨Z2198,(R Z6891 u92 92),Z2198,Z2198⟩,Z3437⟩,⟨⟨(R u7 Z342 7),Z5356,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1271 121),Z6104,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2507,(R (R Z7168 u108 108) u116 116),Z2507,Z2507⟩,Z3649⟩,⟨⟨Z555,(R Z5550 u127 127),Z555,Z555⟩,⟨(R u126 Z1545 126),Z6404,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2771 u101 101) u119 119),(R (R Z7683 u108 108) u116 116),(R (R Z2771 u101 101) u119 119),(R (R Z2771 u101 101) u119 119)⟩,Z4115⟩,⟨⟨(R u7 Z716 7),(R Z5752 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1827,(R (R Z6668 u101 101) u116 116),Z1827,Z1827⟩,(R u64 Z3090 64),Z4824⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5055 u120 120) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5864,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2248,(R Z6936 u92 92),Z2248,Z2248⟩,Z3498⟩,⟨⟨Z452,Z5403,Z452,Z452⟩,⟨Z1339,Z6172,Z1339,Z1339⟩,⟨Z2556,(R (R Z7274 u99 99) u108 108),Z2556,Z2556⟩,Z3713⟩,⟨⟨Z583,(R Z5583 u127 127),Z583,Z583⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),(R Z6468 u99 99),(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,⟨(R u64 Z2896 64),(R (R (R Z7756 u92 92) u101 101) u111 111),(R u64 Z2896 64),(R u64 Z2896 64)⟩,Z4615⟩,⟨⟨(R (R Z806 u72 72) u79 79),(R Z5778 u127 127),(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨Z1924,Z6733,Z1924,Z1924⟩,(R u126 Z3207 126),Z4868⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5266,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1119,Z5984,Z1119,Z1119⟩,⟨Z2264,(R (R Z7000 u92 92) u119 119),Z2264,Z2264⟩,Z3547⟩,⟨⟨Z483,Z5424,Z483,Z483⟩,⟨(R Z1389 u92 92),Z6248,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2623,(R (R Z7450 u92 92) u111 111),Z2623,Z2623⟩,Z3776⟩,⟨⟨Z644,(R Z5679 u127 127),Z644,Z644⟩,⟨Z1735,(R Z6536 u92 92),Z1735,Z1735⟩,(R u121 Z2957 121),Z4736⟩,⟨⟨(R u84 Z892 84),Z5798,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u120 120),(R Z6790 u111 111),(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120)⟩,Z3319,(R Z4893 u127 127)⟩⟩,⟨⟨⟨Z293,Z5305,Z293,Z293⟩,⟨(R u7 Z1149 7),Z6040,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2386 126),(R Z7064 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3591⟩,⟨⟨Z529,Z5494,Z529,Z529⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6312 u92 92),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2677,(R (R Z7590 u92 92) u99 99),Z2677,Z2677⟩,Z3830⟩,⟨⟨Z682,Z5703,Z682,Z682⟩,⟨Z1759,(R Z6596 u116 116),Z1759,Z1759⟩,(R u57 Z3029 57),Z4785⟩,⟨⟨(R Z940 u20 20),Z5821,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2136,(R Z6859 u108 108),Z2136,Z2136⟩,Z3375,Z4950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4969,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z947 84),(R Z5831 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6878 u108 108) u111 111),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3388⟩,⟨⟨(R Z298 u69 69),(R Z5310 u120 120),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1207 u20 20) u32 32),Z6056,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u126 Z2394 126),(R Z7097 u92 92),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3609⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z5502 u127 127),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1496,(R Z6348 u119 119),Z1496,Z1496⟩,⟨(R Z2690 u20 20),(R (R Z7596 u92 92) u119 119),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3841⟩,⟨⟨Z693,Z5709,Z693,Z693⟩,⟨Z1764,(R Z6622 u116 116),Z1764,Z1764⟩,(R u57 Z3034 57),(R Z4796 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5041 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,Z5853,Z1038,Z1038⟩,⟨(R (R (R Z2236 u99 99) u108 108) u111 111),(R Z6897 u108 108),(R (R (R Z2236 u99 99) u108 108) u111 111),(R (R (R Z2236 u99 99) u108 108) u111 111)⟩,Z3451⟩,⟨⟨(R u65 Z415 65),(R Z5379 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z6124,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2521 57),(R Z7200 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3663⟩,⟨⟨Z560,Z5562,Z560,Z560⟩,⟨(R Z1578 u32 32),(R Z6424 u99 99),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u126 Z2816 126),(R (R Z7727 u108 108) u111 111),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4303 u120 120)⟩,⟨⟨(R u7 Z725 7),Z5759,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1838,(R (R Z6700 u108 108) u119 119),Z1838,Z1838⟩,(R (R (R Z3120 u92 92) u108 108) u128 128),Z4845⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5204,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R (R Z5870 u120 120) u127 127),Z1088,Z1088⟩,⟨Z2253,(R Z6957 u116 116),Z2253,Z2253⟩,Z3506⟩,⟨⟨Z462,Z5408,Z462,Z462⟩,⟨Z1349,Z6192,Z1349,Z1349⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7300 u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3725⟩,⟨⟨Z599,Z5663,Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z6488 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2946 57),(R (R (R Z7765 u92 92) u108 108) u119 119),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4691 u127 127)⟩,⟨⟨(R u1 Z825 1),(R Z5786 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 Z1961 104),Z6751,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u64 Z3219 64),Z4874⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5287,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1126,Z5998,Z1126,Z1126⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7018 u99 99) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3568⟩,⟨⟨Z489,Z5459,Z489,Z489⟩,⟨Z1397,(R Z6268 u99 99),Z1397,Z1397⟩,⟨(R (R Z2661 u116 116) u119 119),(R Z7491 u92 92),(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,Z3784⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5692 u127 127),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1744,(R (R Z6548 u92 92) u101 101),Z1744,Z1744⟩,(R u121 Z2962 121),Z4743⟩,⟨⟨(R u84 Z902 84),Z5805,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u57 Z2097 57),(R Z6814 u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3327,(R Z4901 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4997,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z999 84),(R (R Z5836 u120 120) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2185 u108 108),Z6884,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3415⟩,⟨⟨(R u7 Z314 7),Z5323,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1242 57),Z6068,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2413,(R (R Z7133 u92 92) u108 108),Z2413,Z2413⟩,Z3632⟩,⟨⟨Z548,(R Z5506 u120 120),Z548,Z548⟩,⟨(R u126 Z1533 126),(R Z6364 u92 92),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7639 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3861⟩,⟨⟨Z701,Z5738,Z701,Z701⟩,⟨(R Z1790 u39 39),(R (R Z6638 u99 99) u108 108),(R Z1790 u39 39),(R Z1790 u39 39)⟩,(R u121 Z3058 121),Z4807⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5046 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1049,(R Z5857 u120 120),Z1049,Z1049⟩,⟨(R (R (R Z2240 u99 99) u108 108) u111 111),(R Z6907 u92 92),(R (R (R Z2240 u99 99) u108 108) u111 111),(R (R (R Z2240 u99 99) u108 108) u111 111)⟩,Z3458⟩,⟨⟨(R u65 Z424 65),Z5383,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6136,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2541 121),(R Z7248 u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3671⟩,⟨⟨Z564,Z5570,Z564,Z564⟩,⟨(R u96 Z1635 96),(R Z6442 u116 116),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2827,(R (R Z7741 u92 92) u99 99),Z2827,Z2827⟩,Z4405⟩,⟨⟨Z780,Z5770,Z780,Z780⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R Z6712 u116 116) u119 119),(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,(R u126 (R u121 Z3157 121) 126),Z4859⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5218,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5956,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2257,(R Z6980 u116 116),Z2257,Z2257⟩,Z3527⟩,⟨⟨Z473,Z5413,Z473,Z473⟩,⟨Z1365,(R Z6208 u99 99),Z1365,Z1365⟩,⟨(R Z2608 u116 116),(R (R Z7360 u92 92) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3737⟩,⟨⟨Z609,Z5670,Z609,Z609⟩,⟨Z1715,Z6500,Z1715,Z1715⟩,⟨(R u121 Z2950 121),(R (R Z7801 u99 99) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4715⟩,⟨⟨(R u65 Z854 65),Z5791,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1966 104),Z6756,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u64 (R u62 Z3265 62) 64),Z4883⟩⟩,⟨⟨⟨Z247,Z5296,Z247,Z247⟩,⟨(R u7 Z1135 7),(R Z6016 u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2345 u101 101) u111 111),(R (R Z7032 u108 108) u116 116),(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,Z3574⟩,⟨⟨Z493,Z5471,Z493,Z493⟩,⟨(R (R Z1415 u20 20) u32 32),(R Z6288 u116 116),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R (R Z2665 u99 99) u119 119),(R Z7520 u116 116),(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,Z3799⟩,⟨⟨Z657,Z5696,Z657,Z657⟩,⟨Z1752,(R (R Z6560 u92 92) u111 111),Z1752,Z1752⟩,(R u126 (R u121 Z2996 121) 126),Z4768⟩,⟨⟨(R u84 Z906 84),(R Z5810 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u121 Z2117 121),(R (R Z6841 u92 92) u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3352,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5013,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5841,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z2189,Z6888,Z2189,Z2189⟩,Z3427⟩,⟨⟨(R u7 Z337 7),Z5336,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1265 121),(R Z6092 u111 111),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2461,(R (R Z7154 u99 99) u108 108),Z2461,Z2461⟩,Z3644⟩,⟨⟨Z552,Z5542,Z552,Z552⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z6388 u108 108),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R Z2766 u101 101) u119 119),(R (R Z7650 u92 92) u116 116),(R (R Z2766 u101 101) u119 119),(R (R Z2766 u101 101) u119 119)⟩,Z3868⟩,⟨⟨(R u7 Z707 7),Z5745,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1821,(R (R Z6648 u99 99) u116 116),Z1821,Z1821⟩,Z3071,Z4816⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5052,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R Z5861 u120 120) u127 127),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2245,(R Z6922 u92 92),Z2245,Z2245⟩,Z3472⟩,⟨⟨(R u65 Z431 65),(R Z5396 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1336 u92 92),(R Z6164 u116 116),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u121 Z2548 121),(R (R Z7255 u92 92) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3707⟩,⟨⟨Z573,(R Z5578 u120 120),Z573,Z573⟩,⟨(R (R u96 (R Z1655 u92 92) 96) u128 128),(R Z6456 u92 92),(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R u96 (R Z1655 u92 92) 96) u128 128)⟩,⟨(R u64 Z2883 64),(R (R (R Z7751 u92 92) u99 99) u111 111),(R u64 Z2883 64),(R u64 Z2883 64)⟩,Z4547⟩,⟨⟨Z797,Z5774,Z797,Z797⟩,⟨(R Z1893 u39 39),Z6718,(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u126 Z3204 126),(R Z4865 u120 120)⟩⟩,⟨⟨⟨Z163,Z5233,Z163,Z163⟩,⟨Z1108,Z5974,Z1108,Z1108⟩,⟨Z2261,(R (R Z6995 u92 92) u101 101),Z2261,Z2261⟩,Z3534⟩,⟨⟨Z480,(R Z5417 u127 127),Z480,Z480⟩,⟨Z1385,Z6236,Z1385,Z1385⟩,⟨Z2613,(R (R Z7397 u116 116) u119 119),Z2613,Z2613⟩,Z3756⟩,⟨⟨Z625,Z5676,Z625,Z625⟩,⟨Z1728,(R Z6524 u111 111),Z1728,Z1728⟩,⟨(R u121 Z2954 121),(R (R (R Z7849 u108 108) u111 111) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4727 u120 120) u127 127)⟩,⟨⟨Z884,(R Z5795 u127 127),Z884,Z884⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z6762 u116 116),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,(R u64 (R u62 Z3276 62) 64),Z4889⟩⟩,⟨⟨⟨Z270,(R Z5302 u127 127),Z270,Z270⟩,⟨(R u7 Z1145 7),(R Z6028 u119 119),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2380 126),(R Z7049 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3585⟩,⟨⟨Z518,(R Z5480 u127 127),Z518,Z518⟩,⟨Z1461,Z6304,Z1461,Z1461⟩,⟨Z2671,(R Z7568 u92 92),Z2671,Z2671⟩,Z3808⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5700,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1756,(R Z6576 u99 99),Z1756,Z1756⟩,(R u57 Z3020 57),(R Z4781 u120 120)⟩,⟨⟨Z917,Z5817,Z917,Z917⟩,⟨(R u121 Z2125 121),(R (R Z6847 u92 92) u119 119),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3359,Z4944⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5026 u120 120),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z5847 u120 120),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z2207,Z6892,Z2207,Z2207⟩,Z3441⟩,⟨⟨Z387,Z5361,Z387,Z387⟩,⟨(R u121 Z1274 121),Z6108,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2509 57),(R (R Z7169 u108 108) u119 119),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3651⟩,⟨⟨Z556,(R Z5556 u120 120),Z556,Z556⟩,⟨(R u126 Z1546 126),Z6408,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2803 126),(R (R Z7693 u92 92) u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4221⟩,⟨⟨(R u7 Z719 7),Z5753,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1828,(R (R Z6672 u101 101) u119 119),Z1828,Z1828⟩,Z3091,(R Z4825 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5056 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R Z5866 u120 120),Z1076,Z1076⟩,⟨Z2249,(R Z6939 u99 99),Z2249,Z2249⟩,Z3500⟩,⟨⟨Z453,Z5404,Z453,Z453⟩,⟨(R Z1340 u92 92),Z6176,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2560,(R (R Z7287 u108 108) u111 111),Z2560,Z2560⟩,Z3715⟩,⟨⟨(R Z593 u92 92),(R Z5584 u120 120),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1659,(R Z6472 u101 101),Z1659,Z1659⟩,⟨(R u57 Z2939 57),(R (R (R Z7757 u92 92) u101 101) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4643⟩,⟨⟨Z811,(R Z5780 u120 120),Z811,Z811⟩,⟨Z1931,(R Z6738 u92 92),Z1931,Z1931⟩,(R u126 Z3208 126),Z4869⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5275,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1121,Z5988,Z1121,Z1121⟩,⟨Z2266,(R Z7009 u99 99),Z2266,Z2266⟩,Z3550⟩,⟨⟨Z485,Z5427,Z485,Z485⟩,⟨(R Z1390 u92 92),Z6252,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2629,(R (R Z7451 u92 92) u116 116),Z2629,Z2629⟩,Z3778⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5682,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1736,(R Z6538 u92 92),Z1736,Z1736⟩,(R u121 Z2958 121),Z4737⟩,⟨⟨(R u84 Z894 84),(R Z5799 u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2083,(R Z6791 u116 116),Z2083,Z2083⟩,Z3320,(R Z4895 u120 120)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5306 u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1182,Z6044,Z1182,Z1182⟩,⟨(R u126 Z2388 126),(R Z7067 u119 119),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3594⟩,⟨⟨Z535,(R Z5496 u120 120),Z535,Z535⟩,⟨(R (R Z1472 u30 30) u61 61),Z6316,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2678,(R (R Z7591 u92 92) u101 101),Z2678,Z2678⟩,Z3833⟩,⟨⟨Z683,(R Z5704 u127 127),Z683,Z683⟩,⟨Z1760,(R Z6600 u119 119),Z1760,Z1760⟩,(R u57 Z3030 57),Z4787⟩,⟨⟨(R Z941 u20 20),Z5826,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2138,(R Z6861 u116 116),Z2138,Z2138⟩,Z3382,(R Z4951 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4978 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z952 84),(R Z5832 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6879 u108 108) u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3390⟩,⟨⟨(R u7 Z303 7),(R (R Z5311 u120 120) u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z6060,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2402,(R Z7114 u108 108),Z2402,Z2402⟩,Z3611⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5503 u120 120),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1497,Z6352,Z1497,Z1497⟩,⟨(R Z2691 u20 20),(R Z7608 u108 108),(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3854⟩,⟨⟨Z696,(R Z5714 u120 120),Z696,Z696⟩,⟨Z1773,(R Z6624 u116 116),Z1773,Z1773⟩,(R u121 Z3046 121),Z4797⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5042,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1041,(R Z5854 u120 120),Z1041,Z1041⟩,⟨(R (R (R Z2237 u99 99) u108 108) u111 111),(R Z6898 u111 111),(R (R (R Z2237 u99 99) u108 108) u111 111),(R (R (R Z2237 u99 99) u108 108) u111 111)⟩,Z3454⟩,⟨⟨(R u65 Z418 65),Z5380,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,Z6128,Z1288,Z1288⟩,⟨(R u57 Z2524 57),(R Z7217 u92 92),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3665⟩,⟨⟨Z561,Z5564,Z561,Z561⟩,⟨(R u96 Z1580 96),(R Z6428 u101 101),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u126 Z2818 126),(R (R Z7728 u108 108) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4307⟩,⟨⟨Z758,(R Z5760 u127 127),Z758,Z758⟩,⟨(R Z1839 u40 40),(R (R Z6704 u111 111) u116 116),(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R (R (R (R Z3123 u92 92) u108 108) u116 116) u128 128),(R Z4846 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5205 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1097 u30 30),(R Z5871 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2254,(R Z6961 u92 92),Z2254,Z2254⟩,Z3517⟩,⟨⟨Z469,(R Z5409 u120 120),Z469,Z469⟩,⟨Z1358,(R Z6194 u92 92),Z1358,Z1358⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7322 u92 92),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3729⟩,⟨⟨Z602,Z5665,Z602,Z602⟩,⟨(R u65 Z1695 65),(R Z6492 u119 119),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2947 57),(R (R (R Z7767 u92 92) u111 111) u119 119),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4703⟩,⟨⟨(R u65 Z840 65),(R (R Z5787 u120 120) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1962 104),Z6753,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u64 Z3220 64),(R Z4875 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5288,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1127,(R Z6002 u99 99),Z1127,Z1127⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7025 u101 101) u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3569⟩,⟨⟨Z490,(R Z5461 u120 120),Z490,Z490⟩,⟨Z1398,(R Z6272 u101 101),Z1398,Z1398⟩,⟨(R (R (R Z2662 u99 99) u116 116) u119 119),(R Z7508 u108 108),(R (R (R Z2662 u99 99) u116 116) u119 119),(R (R (R Z2662 u99 99) u116 116) u119 119)⟩,Z3786⟩,⟨⟨Z652,Z5693,Z652,Z652⟩,⟨Z1746,(R (R Z6554 u92 92) u108 108),Z1746,Z1746⟩,(R u121 Z2963 121),(R Z4748 u120 120)⟩,⟨⟨(R u84 Z903 84),(R Z5806 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u57 Z2099 57),(R Z6835 u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3328,(R (R Z4902 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4998,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1002 84),(R Z5837 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z2186 u108 108),Z6885,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3422⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R Z5324 u120 120),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u57 Z1245 57),(R Z6074 u99 99),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2425 u39 39),(R (R Z7134 u92 92) u111 111),(R Z2425 u39 39),(R Z2425 u39 39)⟩,Z3633⟩,⟨⟨Z549,(R (R Z5507 u120 120) u127 127),Z549,Z549⟩,⟨(R u126 Z1535 126),Z6368,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7641 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3862⟩,⟨⟨Z702,(R Z5740 u120 120),Z702,Z702⟩,⟨(R Z1791 u39 39),(R (R Z6640 u99 99) u108 108),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u121 Z3059 121),Z4809⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5048 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1058,Z5858,Z1058,Z1058⟩,⟨(R (R Z2241 u99 99) u111 111),(R Z6913 u108 108),(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,Z3469⟩,⟨⟨(R u65 Z427 65),Z5388,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z6142 u99 99),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2542 121),(R (R Z7250 u92 92) u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3672⟩,⟨⟨Z565,(R Z5571 u127 127),Z565,Z565⟩,⟨(R u96 Z1640 96),(R Z6444 u116 116),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2830,(R (R Z7744 u92 92) u108 108),Z2830,Z2830⟩,Z4407⟩,⟨⟨(R Z781 u32 32),(R Z5771 u120 120),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1876,Z6713,Z1876,Z1876⟩,(R u126 Z3197 126),Z4860⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5219 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5960,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2258,(R Z6988 u108 108),Z2258,Z2258⟩,Z3530⟩,⟨⟨Z476,(R Z5414 u127 127),Z476,Z476⟩,⟨Z1366,(R Z6212 u101 101),Z1366,Z1366⟩,⟨(R Z2610 u116 116),(R (R Z7379 u99 99) u108 108),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3739⟩,⟨⟨Z615,(R Z5671 u127 127),Z615,Z615⟩,⟨Z1723,(R Z6508 u99 99),Z1723,Z1723⟩,⟨(R u121 Z2951 121),(R (R Z7813 u108 108) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4717 u127 127)⟩,⟨⟨(R u65 Z856 65),Z5792,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1968,(R Z6757 u99 99),Z1968,Z1968⟩,(R u64 (R u62 Z3266 62) 64),(R Z4886 u120 120)⟩⟩,⟨⟨⟨Z267,Z5298,Z267,Z267⟩,⟨(R u7 Z1139 7),(R Z6020 u111 111),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2346 u101 101),(R (R Z7036 u116 116) u119 119),(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z3581⟩,⟨⟨Z503,(R Z5472 u127 127),Z503,Z503⟩,⟨(R (R Z1419 u20 20) u32 32),(R Z6292 u119 119),(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨Z2667,(R (R Z7527 u92 92) u108 108),Z2667,Z2667⟩,Z3800⟩,⟨⟨Z663,(R Z5697 u127 127),Z663,Z663⟩,⟨Z1753,(R (R Z6562 u92 92) u116 116),Z1753,Z1753⟩,(R u126 (R u121 Z2997 121) 126),Z4769⟩,⟨⟨Z908,(R Z5814 u120 120),Z908,Z908⟩,⟨(R u121 Z2119 121),(R (R Z6844 u92 92) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3353,(R Z4934 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5018 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5842 u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2194,Z6889,Z2194,Z2194⟩,Z3428⟩,⟨⟨(R u7 Z339 7),(R Z5339 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1268 121),(R Z6094 u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u104 Z2495 104),(R (R Z7159 u101 101) u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3645⟩,⟨⟨Z553,Z5547,Z553,Z553⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z6394 u116 116),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R (R Z2769 u101 101) u119 119),(R (R Z7651 u92 92) u119 119),(R (R Z2769 u101 101) u119 119),(R (R Z2769 u101 101) u119 119)⟩,Z3875⟩,⟨⟨(R u7 Z710 7),(R Z5750 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1822,(R (R Z6652 u99 99) u119 119),Z1822,Z1822⟩,(R u64 Z3088 64),Z4817⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5053 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5862 u127 127),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2246,(R Z6925 u99 99),Z2246,Z2246⟩,Z3473⟩,⟨⟨Z436,Z5401,Z436,Z436⟩,⟨(R Z1337 u92 92),(R Z6166 u119 119),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u121 Z2550 121),(R (R Z7256 u92 92) u119 119),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3708⟩,⟨⟨Z574,(R Z5580 u127 127),Z574,Z574⟩,⟨(R (R u96 Z1656 96) u128 128),Z6460,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2885,(R (R (R Z7752 u92 92) u99 99) u116 116),Z2885,Z2885⟩,(R Z4551 u127 127)⟩,⟨⟨(R u96 Z800 96),(R Z5776 u120 120),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R Z1894 u39 39),(R Z6721 u92 92),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u126 Z3205 126),Z4866⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5253,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1114,Z5976,Z1114,Z1114⟩,⟨Z2262,(R (R Z6997 u92 92) u108 108),Z2262,Z2262⟩,Z3545⟩,⟨⟨Z481,Z5420,Z481,Z481⟩,⟨Z1386,Z6240,Z1386,Z1386⟩,⟨Z2619,(R Z7413 u92 92),Z2619,Z2619⟩,Z3763⟩,⟨⟨Z631,(R Z5677 u120 120),Z631,Z631⟩,⟨Z1729,(R Z6528 u116 116),Z1729,Z1729⟩,⟨(R u121 Z2955 121),(R (R (R Z7851 u108 108) u116 116) u119 119),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4731 u127 127)⟩,⟨⟨(R Z885 u20 20),Z5796,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z6783 u92 92),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,(R u64 (R u62 Z3278 62) 64),(R Z4891 u120 120)⟩⟩,⟨⟨⟨Z272,Z5303,Z272,Z272⟩,⟨(R u7 Z1146 7),Z6032,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2382 126),(R Z7058 u92 92),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3586⟩,⟨⟨Z519,Z5483,Z519,Z519⟩,⟨(R (R Z1469 u30 30) u61 61),Z6308,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2672,(R Z7578 u92 92),Z2672,Z2672⟩,Z3809⟩,⟨⟨Z679,(R Z5701 u127 127),Z679,Z679⟩,⟨Z1757,(R Z6580 u101 101),Z1757,Z1757⟩,(R u57 Z3021 57),Z4782⟩,⟨⟨Z935,Z5818,Z935,Z935⟩,⟨(R u121 Z2126 121),(R Z6852 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3372,Z4948⟩⟩⟩,⟨⟨⟨⟨Z35,Z5027,Z35,Z35⟩,⟨Z1023,(R Z5850 u120 120),Z1023,Z1023⟩,⟨Z2210,Z6893,Z2210,Z2210⟩,Z3443⟩,⟨⟨(R u1 Z389 1),Z5371,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z6112,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2512 57),(R Z7192 u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3653⟩,⟨⟨Z557,Z5557,Z557,Z557⟩,⟨Z1553,(R Z6410 u92 92),Z1553,Z1553⟩,⟨(R u126 Z2806 126),(R (R Z7695 u92 92) u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4243 u120 120)⟩,⟨⟨(R u7 Z720 7),Z5754,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1832,(R (R Z6692 u108 108) u111 111),Z1832,Z1832⟩,(R Z3095 u58 58),Z4839⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5193,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R (R Z5867 u120 120) u127 127),Z1077,Z1077⟩,⟨Z2250,(R Z6949 u92 92),Z2250,Z2250⟩,Z3501⟩,⟨⟨Z456,(R Z5405 u120 120),Z456,Z456⟩,⟨Z1341,Z6180,Z1341,Z1341⟩,⟨Z2576,(R (R Z7288 u108 108) u116 116),Z2576,Z2576⟩,Z3716⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R (R Z5585 u120 120) u127 127),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u1 Z1663 1),(R Z6480 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2940 57),(R (R (R Z7758 u92 92) u101 101) u119 119),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4667⟩,⟨⟨(R u1 Z814 1),Z5781,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z6744 u108 108),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u126 Z3209 126),Z4870⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5280,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1123,(R Z5990 u92 92),Z1123,Z1123⟩,⟨Z2295,(R Z7012 u108 108),Z2295,Z2295⟩,Z3563⟩,⟨⟨Z486,(R Z5428 u120 120),Z486,Z486⟩,⟨(R Z1391 u92 92),(R Z6254 u92 92),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2632,(R (R Z7452 u92 92) u119 119),Z2632,Z2632⟩,Z3780⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5689,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1740,(R (R Z6542 u92 92) u99 99),Z1740,Z1740⟩,(R u121 Z2959 121),Z4739⟩,⟨⟨Z897,Z5800,Z897,Z897⟩,⟨(R u57 Z2086 57),(R Z6808 u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3322,(R Z4898 u120 120)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5307 u120 120),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1198,Z6048,Z1198,Z1198⟩,⟨(R u126 Z2390 126),(R Z7072 u92 92),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3595⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5497,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1485,(R Z6324 u99 99),Z1485,Z1485⟩,⟨Z2680,(R (R Z7593 u92 92) u108 108),Z2680,Z2680⟩,Z3835⟩,⟨⟨Z689,(R Z5705 u120 120),Z689,Z689⟩,⟨Z1761,(R Z6602 u99 99),Z1761,Z1761⟩,(R u57 Z3031 57),Z4791⟩,⟨⟨(R Z942 u20 20),(R Z5827 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2151,(R (R Z6865 u99 99) u108 108),Z2151,Z2151⟩,Z3384,(R Z4963 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4992,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5834 u127 127),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2180,(R (R Z6880 u108 108) u119 119),Z2180,Z2180⟩,Z3412⟩,⟨⟨(R u7 Z304 7),(R Z5312 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,(R Z6062 u92 92),Z1235,Z1235⟩,⟨Z2404,(R Z7124 u108 108),Z2404,Z2404⟩,Z3613⟩,⟨⟨Z546,Z5504,Z546,Z546⟩,⟨Z1498,Z6356,Z1498,Z1498⟩,⟨Z2719,(R (R Z7614 u99 99) u108 108),Z2719,Z2719⟩,Z3858⟩,⟨⟨Z699,Z5715,Z699,Z699⟩,⟨(R Z1787 u39 39),(R Z6628 u119 119),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u121 Z3047 121),(R Z4798 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5044 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,Z5855,Z1044,Z1044⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6899 u116 116),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3455⟩,⟨⟨(R u65 Z421 65),(R Z5381 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1296,(R Z6130 u92 92),Z1296,Z1296⟩,⟨(R u121 Z2535 121),(R Z7223 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3666⟩,⟨⟨Z562,(R Z5565 u127 127),Z562,Z562⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R Z6436 u108 108),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R Z2821 u120 120),(R (R Z7737 u92 92) u108 108),(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R Z4311 u127 127)⟩,⟨⟨Z771,Z5761,Z771,Z771⟩,⟨(R Z1844 u40 40),(R (R Z6708 u111 111) u119 119),(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R u126 (R u121 Z3155 121) 126),Z4847⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5206,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5872 u120 120) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2255,Z6963,Z2255,Z2255⟩,Z3519⟩,⟨⟨Z470,Z5410,Z470,Z470⟩,⟨Z1362,(R Z6196 u92 92),Z1362,Z1362⟩,⟨Z2605,(R Z7342 u119 119),Z2605,Z2605⟩,Z3733⟩,⟨⟨Z605,Z5668,Z605,Z605⟩,⟨(R (R Z1706 u99 99) u101 101),(R Z6494 u92 92),(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7768 u92 92) u116 116) u119 119),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4707 u127 127)⟩,⟨⟨(R u65 Z843 65),(R Z5788 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1963 104),(R Z6754 u92 92),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u64 Z3221 64),Z4876⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5289 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1128,(R Z6004 u99 99),Z1128,Z1128⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7026 u101 101) u119 119),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3570⟩,⟨⟨Z491,Z5462,Z491,Z491⟩,⟨Z1404,(R Z6280 u108 108),Z1404,Z1404⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z7510 u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3789⟩,⟨⟨Z653,Z5694,Z653,Z653⟩,⟨Z1749,(R (R Z6556 u92 92) u108 108),Z1749,Z1749⟩,(R u121 Z2964 121),Z4749⟩,⟨⟨(R u84 Z904 84),(R Z5808 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u121 Z2112 121),(R Z6839 u92 92),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3337,(R Z4903 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4999 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1008 84),Z5839,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2187,Z6886,Z2187,Z2187⟩,Z3424⟩,⟨⟨(R u7 Z335 7),(R Z5326 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R Z6076 u99 99),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2427 u39 39),(R (R Z7135 u92 92) u116 116),(R Z2427 u39 39),(R Z2427 u39 39)⟩,Z3641⟩,⟨⟨Z550,(R Z5508 u127 127),Z550,Z550⟩,⟨(R u126 Z1536 126),(R Z6374 u99 99),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7648 u92 92) u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3864⟩,⟨⟨Z703,Z5741,Z703,Z703⟩,⟨Z1818,(R (R Z6644 u99 99) u111 111),Z1818,Z1818⟩,(R u121 Z3060 121),(R Z4810 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5049,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1067,(R Z5859 u127 127),Z1067,Z1067⟩,⟨Z2243,(R Z6915 u116 116),Z2243,Z2243⟩,Z3470⟩,⟨⟨(R u65 Z428 65),(R Z5389 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6148 u101 101),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2544 121),(R (R Z7253 u92 92) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3675⟩,⟨⟨Z566,Z5573,Z566,Z566⟩,⟨(R u96 Z1646 96),(R Z6448 u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2836,(R (R Z7746 u92 92) u116 116),Z2836,Z2836⟩,Z4415⟩,⟨⟨(R Z783 u32 32),Z5772,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1877,Z6714,Z1877,Z1877⟩,(R u126 Z3198 126),Z4861⟩⟩,⟨⟨⟨Z141,Z5227,Z141,Z141⟩,⟨Z1103,Z5968,Z1103,Z1103⟩,⟨Z2259,(R Z6990 u116 116),Z2259,Z2259⟩,Z3531⟩,⟨⟨Z478,(R Z5415 u120 120),Z478,Z478⟩,⟨Z1379,(R Z6224 u111 111),Z1379,Z1379⟩,⟨Z2611,(R (R Z7392 u108 108) u111 111),Z2611,Z2611⟩,Z3741⟩,⟨⟨Z620,Z5673,Z620,Z620⟩,⟨Z1724,(R Z6512 u101 101),Z1724,Z1724⟩,⟨(R u121 Z2952 121),(R (R (R Z7827 u99 99) u108 108) u111 111),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4723 u120 120)⟩,⟨⟨Z864,(R Z5793 u120 120),Z864,Z864⟩,⟨(R Z1975 u101 101),(R Z6760 u108 108),(R Z1975 u101 101),(R Z1975 u101 101)⟩,(R u64 (R u62 Z3267 62) 64),Z4887⟩⟩,⟨⟨⟨Z268,Z5299,Z268,Z268⟩,⟨(R u7 Z1141 7),(R Z6022 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2347 u101 101) u111 111),Z7038,(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,Z3582⟩,⟨⟨Z514,Z5475,Z514,Z514⟩,⟨(R (R Z1420 u20 20) u32 32),Z6296,(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨Z2668,(R (R Z7529 u92 92) u116 116),Z2668,Z2668⟩,Z3801⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5698,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1754,(R (R Z6566 u92 92) u119 119),Z1754,Z1754⟩,(R u126 (R u121 Z2998 121) 126),Z4774⟩,⟨⟨Z909,(R (R Z5815 u120 120) u127 127),Z909,Z909⟩,⟨(R u121 Z2121 121),(R (R Z6845 u92 92) u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3355,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5019,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5843,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z2196,Z6890,Z2196,Z2196⟩,Z3430⟩,⟨⟨(R u7 Z340 7),Z5353,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1270 121),(R Z6100 u119 119),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2503 u108 108) u111 111) u128 128),(R (R Z7167 u108 108) u111 111),(R (R (R Z2503 u108 108) u111 111) u128 128),(R (R (R Z2503 u108 108) u111 111) u128 128)⟩,Z3647⟩,⟨⟨Z554,Z5549,Z554,Z554⟩,⟨(R u126 Z1544 126),(R Z6400 u119 119),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2770 u101 101),(R (R Z7672 u99 99) u119 119),(R Z2770 u101 101),(R Z2770 u101 101)⟩,Z3881⟩,⟨⟨(R u7 Z714 7),(R (R Z5751 u120 120) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1826,(R (R Z6664 u101 101) u111 111),Z1826,Z1826⟩,(R u64 Z3089 64),Z4822⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5054 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1074 u69 69),(R Z5863 u120 120),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2247,(R Z6926 u101 101),Z2247,Z2247⟩,Z3488⟩,⟨⟨Z440,(R Z5402 u127 127),Z440,Z440⟩,⟨(R Z1338 u92 92),(R Z6168 u119 119),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u121 Z2551 121),(R Z7261 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3712⟩,⟨⟨Z577,(R Z5581 u120 120),Z577,Z577⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z6466 u99 99),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u64 Z2887 64),(R (R (R Z7753 u92 92) u99 99) u119 119),(R u64 Z2887 64),(R u64 Z2887 64)⟩,Z4583⟩,⟨⟨(R u96 Z803 96),Z5777,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1897 u39 39),Z6731,(R Z1897 u39 39),(R Z1897 u39 39)⟩,(R u126 Z3206 126),(R Z4867 u127 127)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5256,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1118,Z5982,Z1118,Z1118⟩,⟨Z2263,(R (R Z6999 u92 92) u116 116),Z2263,Z2263⟩,Z3546⟩,⟨⟨Z482,Z5423,Z482,Z482⟩,⟨(R Z1388 u92 92),Z6244,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2620,(R (R Z7449 u92 92) u108 108),Z2620,Z2620⟩,Z3775⟩,⟨⟨Z635,Z5678,Z635,Z635⟩,⟨Z1734,(R Z6532 u119 119),Z1734,Z1734⟩,(R u121 Z2956 121),Z4734⟩,⟨⟨(R u84 Z891 84),Z5797,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u104 Z2067 104),(R Z6789 u108 108),(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3318,Z4892⟩⟩,⟨⟨⟨Z292,(R Z5304 u120 120),Z292,Z292⟩,⟨(R u7 Z1148 7),Z6036,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2384 126),(R Z7061 u99 99),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3589⟩,⟨⟨Z522,(R Z5493 u127 127),Z522,Z522⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6310 u92 92),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2674,(R Z7589 u92 92),Z2674,Z2674⟩,Z3823⟩,⟨⟨Z680,(R Z5702 u120 120),Z680,Z680⟩,⟨Z1758,(R Z6592 u111 111),Z1758,Z1758⟩,(R u57 Z3022 57),(R Z4783 u127 127)⟩,⟨⟨(R Z938 u20 20),(R Z5820 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u121 Z2128 121),(R Z6856 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3373,(R Z4949 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5028 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R (R Z5851 u120 120) u127 127),Z1025,Z1025⟩,⟨Z2212,(R Z6894 u99 99),Z2212,Z2212⟩,Z3446⟩,⟨⟨(R u1 Z392 1),Z5374,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),Z6116,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2515 57),(R Z7198 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3656⟩,⟨⟨Z558,Z5560,Z558,Z558⟩,⟨Z1566,(R Z6412 u92 92),Z1566,Z1566⟩,⟨(R u126 Z2807 126),(R (R Z7696 u92 92) u119 119),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4247⟩,⟨⟨(R u7 Z722 7),Z5757,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1833,(R (R Z6694 u108 108) u116 116),Z1833,Z1833⟩,(R (R (R Z3118 u108 108) u116 116) u128 128),Z4840⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5198,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R Z5868 u127 127),Z1079,Z1079⟩,⟨Z2251,Z6951,Z2251,Z2251⟩,Z3503⟩,⟨⟨Z459,Z5406,Z459,Z459⟩,⟨Z1346,Z6184,Z1346,Z1346⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7289 u108 108) u119 119),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3719⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z5586 u127 127),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u1 Z1666 1),(R Z6484 u111 111),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2941 57),(R (R (R Z7763 u92 92) u108 108) u111 111),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4683 u120 120)⟩,⟨⟨(R u1 Z817 1),Z5784,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6748,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R u126 Z3210 126) u128 128),Z4872⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5281,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1124,(R Z5992 u92 92),Z1124,Z1124⟩,⟨Z2310,(R Z7013 u111 111),Z2310,Z2310⟩,Z3564⟩,⟨⟨Z487,Z5429,Z487,Z487⟩,⟨(R Z1392 u92 92),(R Z6256 u92 92),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2634,(R (R Z7484 u108 108) u116 116),Z2634,Z2634⟩,Z3782⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5690 u120 120),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1741,(R (R Z6544 u92 92) u99 99),Z1741,Z1741⟩,(R u121 Z2960 121),Z4741⟩,⟨⟨Z899,Z5802,Z899,Z899⟩,⟨(R u57 Z2089 57),Z6810,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3324,Z4899⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5308,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1203 u20 20) u32 32),Z6052,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u126 Z2391 126),(R Z7075 u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3596⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z5499,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1487,(R Z6328 u101 101),Z1487,Z1487⟩,⟨Z2683,(R (R Z7594 u92 92) u111 111),Z2683,Z2683⟩,Z3839⟩,⟨⟨Z691,(R (R Z5706 u120 120) u127 127),Z691,Z691⟩,⟨Z1762,(R Z6614 u108 108),Z1762,Z1762⟩,(R u57 Z3032 57),Z4793⟩,⟨⟨Z943,Z5828,Z943,Z943⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6867 u99 99) u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3385,Z4964⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24289 ok24289)
