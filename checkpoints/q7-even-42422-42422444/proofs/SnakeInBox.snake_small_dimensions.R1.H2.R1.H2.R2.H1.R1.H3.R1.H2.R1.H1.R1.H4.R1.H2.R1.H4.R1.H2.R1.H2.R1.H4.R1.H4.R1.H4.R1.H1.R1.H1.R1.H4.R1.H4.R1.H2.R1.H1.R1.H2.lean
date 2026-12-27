import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s34572 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954846692946640920) (lf 57349) (lf 57349)) (node (lf 10625756950164884652048) (lf 8053899292) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1630345) (lf 1130480481410842632) (lf 1630345) (lf 1630345)) (node (lf 130307833036972) (lf 972854491231944716) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 221195) (lf 1053944576446644282) (lf 221195) (lf 221195)) (node (lf 129205167038635) (lf 963872580610506804) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448519) (lf 1103512760522489876) (lf 14027448519) (lf 14027448519)) (node (lf 206716307161176) (lf 972867685371478052) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161240211) (lf 7896161310237346398232) (lf 14161240211) (lf 14161240211)) (node (lf 29140480991253) (lf 963870382527004726) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 1103486373450989606) (lf 48934106488855) (lf 48934106488855)) (lf 3293463)) (node (node (lf 119307280507017) (lf 918834384642424860) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325151) (lf 1008922872817385556) (lf 17114325151) (lf 17114325151)) (node (lf 17114554583) (lf 1130534361642156102) (lf 17114554583) (lf 17114554583)) (lf 3391829))) (node (node (node (lf 1335429) (lf 117656804573212) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 94564845518892) (lf 12013838499) (lf 12013838499)) (node (lf 58829979639883) (lf 137997836484616) (lf 58829979639883) (lf 58829979639883)) (node (lf 1144045712696787118) (lf 7305649324896429572116) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 139271) (lf 774702701744455704) (lf 139271) (lf 139271)) (node (lf 3288702989) (lf 112158239719476) (lf 3288702989) (lf 3288702989)) (node (lf 12396644407632502292496) (lf 1130491477735243802) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2089087) (lf 118759604551728) (lf 2089087) (lf 2089087))) (node (node (lf 83572884127876) (lf 9371909843336049639448) (lf 83572884127876) (lf 83572884127876)) (node (lf 100617327796375) (lf 100063612108854) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882133) (lf 1103489672254357546) (lf 66526426882133) (lf 66526426882133)) (lf 3227943)) (node (node (lf 32437539397651) (lf 102261426962460) (lf 32437539397651) (lf 32437539397651)) (node (lf 1597507) (lf 1008923971792142422) (lf 1597507) (lf 1597507)) (node (lf 1585320401054597152) (lf 828743704423596040) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3440993))) (node (node (node (lf 4630618117) (lf 94567060668460) (lf 4630618117) (lf 4630618117)) (node (lf 11611185315) (lf 9371864818334892130348) (lf 11611185315) (lf 11611185315)) (node (lf 1053962173398221003) (lf 1130534357481406472) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 2007267) (lf 7674728321559367811092) (lf 2007267) (lf 2007267))) (node (node (lf 1695919) (lf 7895981166252251250712) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 117655261069364) (lf 4228243499) (lf 4228243499)) (node (lf 5839151123) (lf 1130496975696117792) (lf 5839151123) (lf 5839151123)) (lf 3219847)) (node (node (lf 100615582834835) (lf 9371999915328597213208) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959775259) (lf 8634058113476532584506) (lf 3959775259) (lf 3959775259)) (node (lf 14564384921) (lf 134704133701680) (lf 14564384921) (lf 14564384921)) (lf 3391797)) (node (node (lf 18143888236557) (lf 116555078336540) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042021443) (lf 1144034160576069722) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772442819) (lf 765686706665242632) (lf 15772442819) (lf 15772442819)) (lf 3506539))) (node (node (node (lf 581639) (lf 7516618763) (lf 581639) (lf 581639)) (node (lf 12416491657) (lf 1053936878321745964) (lf 12416491657) (lf 12416491657)) (node (lf 121509793800333) (lf 1130517865075179532) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523817079) (lf 891813891356016662) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715081) (lf 83570400329752) (lf 10805715081) (lf 10805715081)) (node (lf 11216124826914795126800) (lf 128649974808628) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48933972254741) (lf 138001058660388) (lf 48933972254741) (lf 48933972254741)) (lf 3195149)) (node (node (lf 48930482233367) (lf 94566053412892) (lf 48930482233367) (lf 48930482233367)) (node (lf 368669) (lf 9371954907919625748556) (lf 368669) (lf 368669)) (node (lf 9224362949183415074970) (lf 134706147819630) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211591)) (node (node (lf 10805829787) (lf 119854284357660) (lf 10805829787) (lf 10805829787)) (node (lf 12027736550504384708614) (lf 128650377511012) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61030076604459) (lf 7453151215494289850380) (lf 61030076604459) (lf 61030076604459)) (lf 3506553)))) (node (node (node (node (lf 548869) (lf 83570400100363) (lf 548869) (lf 548869)) (node (lf 10805780625) (lf 1144042956669141020) (lf 10805780625) (lf 10805780625)) (node (lf 1777861) (lf 1130485978969063432) (lf 1777861) (lf 1777861)) (node (lf 69826572574823) (lf 972878683977744396) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 42334217805837) (lf 1008922873824018516) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053937981860438178) (lf 102261426962484) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1695947) (lf 1130493676490096662) (lf 1695947) (lf 1695947)) (node (lf 2056411) (lf 101166210220070) (lf 2056411) (lf 2056411))) (node (node (lf 46731190509587) (lf 954846690732048408) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638307581975) (lf 9371909859828724056118) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384967) (lf 1130512369261789222) (lf 14564384967) (lf 14564384967)) (lf 3244315)) (node (node (lf 119307817394325) (lf 100062269456412) (lf 119307817394325) (lf 119307817394325)) (node (lf 140200551866543) (lf 1144030862041186388) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114521807) (lf 1130522267685158992) (lf 17114521807) (lf 17114521807)) (lf 3424599))) (node (node (node (lf 1597575) (lf 9060532252) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 1144008871808237612) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385855918090) (lf 1130507969201946632) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 202317723713616) (lf 7969741118750436147220) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 647199) (lf 918817891967795224) (lf 647199) (lf 647199)) (node (lf 130303739076749) (lf 1008922871206674484) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573325) (lf 137999044444186) (lf 123709085573325) (lf 123709085573325)) (node (lf 17249067199) (lf 972881985465417790) (lf 17249067199) (lf 17249067199))) (node (node (lf 116558232961156) (lf 8634085116382599184408) (lf 116558232961156) (lf 116558232961156)) (node (lf 7010591510958326464662) (lf 8633995063081749282874) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882073) (lf 1130517867088445482) (lf 66526426882073) (lf 66526426882073)) (lf 3162411)) (node (node (lf 85232590831888008332066826) (lf 1144016568389681180) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 1144031961552814166) (lf 13356277955) (lf 13356277955)) (node (lf 15101272225) (lf 5903633718300100444168) (lf 15101272225) (lf 15101272225)) (lf 3391845))) (node (node (node (lf 10000343173) (lf 117656804573236) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 954857685848326188) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921925) (lf 1130491476795719692) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 828750302432985110) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 8633850929201975492632) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 119853479051316) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 1130507970812559392) (lf 14295916739) (lf 14295916739)) (lf 3318163)) (node (node (lf 118208171532435) (lf 94561490010140) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015911276699) (lf 1144016568390025274) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272217) (lf 134706147213360) (lf 15101272217) (lf 15101272217)) (lf 3359031)) (node (node (lf 1946378253) (lf 1144030862041055260) (lf 1946378253) (lf 1946378253)) (node (lf 11953940565910645915652) (lf 1053962167089184858) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 195719848542244) (lf 7969849198544423469064) (lf 195719848542244) (lf 195719848542244)) (lf 3457393))) (node (node (node (lf 1630343) (lf 837769595309211702) (lf 1630343) (lf 1630343)) (node (lf 101166211170440) (lf 837769590141796404) (lf 101166211170440) (lf 101166211170440)) (node (lf 8707800064226900869260) (lf 1103472078591655956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523800679) (lf 7969849206241004863510) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 7822257240352062128152) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 128649974825012) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522401300) (lf 1130514568150859812) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3211535)) (node (node (lf 48929945329673) (lf 112155286732828) (lf 48929945329673) (lf 48929945329673)) (node (lf 69823216672799) (lf 1144026463994839116) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305045) (lf 1130514569895690302) (lf 15101305045) (lf 15101305045)) (lf 3342663)) (node (node (lf 10671579287) (lf 123152148201500) (lf 10671579287) (lf 10671579287)) (node (lf 14430036163) (lf 139646433362020) (lf 14430036163) (lf 14430036163)) (node (lf 1630361895557480490) (lf 6051207673089068548108) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3416479)))) (node (node (node (node (lf 286731) (lf 3489890311) (lf 286731) (lf 286731)) (node (lf 1008894837821472912) (lf 819749693805723692) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14564335753) (lf 1130491476527284232) (lf 14564335753) (lf 14564335753)) (node (lf 69826572574767) (lf 828744804740546580) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95117487743109) (lf 117656804687958) (lf 95117487743109) (lf 95117487743109)) (node (lf 1417261) (lf 1144016568389681204) (lf 1417261) (lf 1417261)) (node (lf 1958095) (lf 137998776008726) (lf 1958095) (lf 1958095)) (node (lf 2056413) (lf 909828290939273254) (lf 2056413) (lf 2056413))) (node (node (lf 46732801155093) (lf 9371900836136794882072) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957927) (lf 100062404050998) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134471) (lf 1103500667102363686) (lf 14430134471) (lf 14430134471)) (lf 3244321)) (node (node (lf 119309428072601) (lf 100063611633692) (lf 119309428072601) (lf 119309428072601)) (node (lf 12819308705) (lf 1144030862041202772) (lf 12819308705) (lf 12819308705)) (node (lf 1144037465285902494) (lf 5460866824533992112136) (lf 1144037465285902494) (lf 1144037465285902494)) (lf 3359067))) (node (node (node (lf 873787397950718084) (lf 128649974218763) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351717) (lf 7527109346167288709164) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 1130512367248523272) (lf 120410282221763) (lf 120410282221763)) (node (lf 974931) (lf 882806691967041556) (lf 974931) (lf 974931))) (node (node (lf 1302673) (lf 83569594826776) (lf 1302673) (lf 1302673)) (node (lf 1062944631225090188) (lf 116555749425204) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206673) (lf 1130512368456482842) (lf 15101206673) (lf 15101206673)) (node (lf 17114718399) (lf 972885284000301124) (lf 17114718399) (lf 17114718399))) (node (node (lf 47830836387863) (lf 83569729634328) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 8265096210403906191418) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769369) (lf 16443179056) (lf 66526963769369) (lf 66526963769369)) (lf 3309867)) (node (node (lf 120409073901723) (lf 1053954470104891420) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624729795) (lf 1053959968602800214) (lf 13624729795) (lf 13624729795)) (node (lf 123709622460577) (lf 7969669054559328321544) (lf 123709622460577) (lf 123709622460577)) (lf 3359079))) (node (node (node (lf 11074117765) (lf 6711312395) (lf 11074117765) (lf 11074117765)) (node (lf 12282290339) (lf 9371909854331165917228) (lf 12282290339) (lf 12282290339)) (node (lf 1495239061920104516) (lf 1130496974353940492) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056403) (lf 828752501456273430) (lf 2056403) (lf 2056403))) (node (node (lf 3288473609) (lf 837753097467363352) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 1144034160575987764) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 1130534359092019232) (lf 14430134419) (lf 14430134419)) (lf 3383707)) (node (node (lf 7896026202252887867526) (lf 954857684640038940) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1126004372998078618) (lf 1053944574903140410) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 190221619183690) (lf 134703463465030) (lf 190221619183690) (lf 190221619183690)) (lf 3350935)) (node (node (lf 1946329101) (lf 117654589980700) (lf 1946329101) (lf 1946329101)) (node (lf 14295867589) (lf 123153356193888) (lf 14295867589) (lf 14295867589)) (node (lf 61029808365639) (lf 6051198665889813790732) (lf 61029808365639) (lf 61029808365639)) (lf 3391859))) (node (node (node (lf 1188959098322862084) (lf 100064618659894) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90067113590792198824411146) (lf 1008906378532012084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 138001058529300) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 828753601236353050) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 837753100420202520) (lf 10134659219) (lf 10134659219)) (node (lf 3691405331) (lf 128650377510964) (lf 3691405331) (lf 3691405331)) (node (lf 119311307415701) (lf 1103512761596231716) (lf 119311307415701) (lf 119311307415701)) (lf 3326223)) (node (node (lf 88520954929301) (lf 123151745187868) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819325111) (lf 963886875335639124) (lf 12819325111) (lf 12819325111)) (node (lf 15101288655) (lf 1130512371275055172) (lf 15101288655) (lf 15101288655)) (lf 3342667)) (node (node (lf 1302679) (lf 1144037459110920220) (lf 1302679) (lf 1302679)) (node (lf 14564253893) (lf 1144042956669141094) (lf 14564253893) (lf 14564253893)) (node (lf 131407411765419) (lf 7231799293808627335180) (lf 131407411765419) (lf 131407411765419)) (lf 3441023)))) (node (node (node (node (lf 548899) (lf 102263641554972) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 963864884029063212) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1130494775062216712) (lf 1663051) (lf 1663051)) (node (lf 140203773485231) (lf 7969714097152671875092) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112159850864772) (lf 9060679780) (lf 112159850864772) (lf 112159850864772)) (node (lf 3020251173) (lf 112156897542196) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192781) (lf 1130512368188047382) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007277) (lf 7969885243834116915238) (lf 2007277) (lf 2007277))) (node (node (lf 83418980732527781374738436) (lf 963853889986805784) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 100063612026934) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577650839) (lf 138000118186026) (lf 16577650839) (lf 16577650839)) (lf 3227941)) (node (node (lf 7969822186296669536392) (lf 963872580610506780) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17181425848) (lf 1144030862041284692) (lf 17181425848) (lf 17181425848)) (node (lf 1843297) (lf 5534689829625983565832) (lf 1843297) (lf 1843297)) (lf 3490139))) (node (node (node (lf 2483101701) (lf 8053293067) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275589) (lf 8633913990591875072044) (lf 55528894275589) (lf 55528894275589)) (node (lf 129206509461699) (lf 1130517864806744072) (lf 129206509461699) (lf 129206509461699)) (node (lf 679987) (lf 972878684514615316) (lf 679987) (lf 679987))) (node (node (lf 1433735) (lf 83570937004056) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 1008923970718318644) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 1103472079396962336) (lf 6107603027) (lf 6107603027)) (node (lf 2105569) (lf 972888582535184458) (lf 2105569) (lf 2105569))) (node (node (lf 84023517438318590189256710) (lf 1053925882802782232) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416639129) (lf 9371900854828492554298) (lf 12416639129) (lf 12416639129)) (node (lf 123709622509781) (lf 138001863180336) (lf 123709622509781) (lf 123709622509781)) (lf 3260721)) (node (node (lf 119859250970779) (lf 963886874261880860) (lf 119859250970779) (lf 119859250970779)) (node (lf 15235375299) (lf 1144031961552978006) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 6272631650169745866760) (lf 7181475939) (lf 7181475939)) (lf 3359083))) (node (node (node (lf 13221798021) (lf 128651921014836) (lf 13221798021) (lf 13221798021)) (node (lf 1368229) (lf 9371954890327439704108) (lf 1368229) (lf 1368229)) (node (lf 112713566560397) (lf 138001058463756) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 7969741119849947774998) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 1008889885857579032) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672337) (lf 123152819290164) (lf 62125695672337) (lf 62125695672337)) (node (lf 1744981) (lf 1130496975964553252) (lf 1744981) (lf 1744981)) (lf 3260681)) (node (node (lf 18143619768341) (lf 94564711235612) (lf 18143619768341) (lf 18143619768341)) (node (lf 483373) (lf 963882477154910284) (lf 483373) (lf 483373)) (node (lf 14832853147) (lf 134704134553680) (lf 14832853147) (lf 14832853147)) (lf 3227973)) (node (node (lf 4228128799) (lf 1144031961552699420) (lf 4228128799) (lf 4228128799)) (node (lf 954875284410613892) (lf 1144037459111116896) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13208400242012121219142) (lf 828743704692031500) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408249))) (node (node (node (lf 10268844169) (lf 100064618807350) (lf 10268844169) (lf 10268844169)) (node (lf 102816082665643) (lf 100063611633716) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 1130512368053829652) (lf 5302214727) (lf 5302214727)) (node (lf 16577650871) (lf 7674593220167616217120) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403111059) (lf 918817893578801176) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 139646433361972) (lf 12550824099) (lf 12550824099)) (node (lf 9002984002601856041108) (lf 134701314867238) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3277077)) (node (node (lf 88520954929289) (lf 7516618780) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819292335) (lf 9371909876321398472788) (lf 12819292335) (lf 12819292335)) (node (lf 15101255839) (lf 1130534361507938372) (lf 15101255839) (lf 15101255839)) (lf 3211601)) (node (node (lf 53328528777233) (lf 8053882908) (lf 53328528777233) (lf 53328528777233)) (node (lf 1712327) (lf 128650914431082) (lf 1712327) (lf 1712327)) (node (lf 9224435015574619766954) (lf 7969732107153134878732) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 774702707851493400))))) (node (node (node (node (node (lf 90117) (lf 83571944243224) (lf 90117) (lf 90117)) (node (lf 10625756950164884619280) (lf 139646433280028) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14564335813) (lf 1103463281693196296) (lf 14564335813) (lf 14564335813)) (node (lf 1957999) (lf 882806691430170636) (lf 1957999) (lf 1957999))) (node (node (lf 352267) (lf 102263642062906) (lf 352267) (lf 352267)) (node (lf 102816082649251) (lf 981886979388424244) (lf 102816082649251) (lf 102816082649251)) (node (lf 1712335) (lf 1130534358286712852) (lf 1712335) (lf 1712335)) (node (lf 25233924184) (lf 972878685588357156) (lf 25233924184) (lf 25233924184))) (node (node (lf 7748434236364146507923) (lf 8043735262827291246616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557072917) (lf 963870382661222454) (lf 3557072917) (lf 3557072917)) (node (lf 12618104419557713788998) (lf 1130507971215212582) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3490073)) (node (node (lf 119309428007063) (lf 954863182198259740) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015911309487) (lf 9371954912317672259668) (lf 105015911309487) (lf 105015911309487)) (node (lf 14698602655) (lf 1130517869235929162) (lf 14698602655) (lf 14698602655)) (lf 3424597))) (node (node (node (lf 1597573) (lf 123154362794012) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 1053936877918650412) (lf 15235063971) (lf 15235063971)) (node (lf 58829979607107) (lf 134702523547656) (lf 58829979607107) (lf 58829979607107)) (node (lf 139654017433774) (lf 7969732111551181389844) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 253969) (lf 83566373601304) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 1144026463994478644) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716465226540220432) (lf 1130493676758532122) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 210015244697710) (lf 130854232637488) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 954846693886673028) (lf 9371927857734559154200) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642742935) (lf 1144014369366868022) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603545) (lf 1103490771766001706) (lf 48934106603545) (lf 48934106603545)) (lf 3260711)) (node (node (lf 50031738724379) (lf 1053944574500093980) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 1008923972329013334) (lf 4765294659) (lf 4765294659)) (node (lf 15101304993) (lf 7010429355525432049672) (lf 15101304993) (lf 15101304993)) (lf 3490145))) (node (node (node (lf 4630683653) (lf 100064618266676) (lf 4630683653) (lf 4630683653)) (node (lf 11611185285) (lf 7896161321232462676012) (lf 11611185285) (lf 11611185285)) (node (lf 1053962173263995074) (lf 1103463281961631756) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 2007251) (lf 7969885233938512265236) (lf 2007251) (lf 2007251))) (node (node (lf 927837191354318982) (lf 8043555118842196099096) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468971) (lf 117655797940276) (lf 7449468971) (lf 7449468971)) (node (lf 6107586579) (lf 134700912214048) (lf 6107586579) (lf 6107586579)) (lf 3227907)) (node (node (lf 118207768879251) (lf 83570937692184) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638576050203) (lf 981886980865081402) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272277) (lf 138002668585008) (lf 15101272277) (lf 15101272277)) (lf 3473717)) (node (node (lf 2214830107) (lf 1053958868151468060) (lf 2214830107) (lf 2214830107)) (node (lf 55531042086981) (lf 1053962166686498906) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442787) (lf 828755799051681800) (lf 15772442787) (lf 15772442787)) (lf 3285391))) (node (node (node (lf 1122439) (lf 9060679732) (lf 1122439) (lf 1122439)) (node (lf 1515685) (lf 9371999926323713490988) (lf 1515685) (lf 1515685)) (node (lf 130305886822541) (lf 1130534357749841932) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147495) (lf 936849887629803542) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940553) (lf 83570937200664) (lf 14026940553) (lf 14026940553)) (node (lf 1369155862660497424) (lf 7517012020) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1531272257522516036) (lf 1103489671851704356) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3244301)) (node (node (lf 48929945346057) (lf 1144008871808172060) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564735) (lf 112158239916108) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 138004682702958) (lf 15101305051) (lf 15101305051)) (lf 3227975)) (node (node (lf 10805829783) (lf 119854821228572) (lf 10805829783) (lf 10805829783)) (node (lf 12027736550504854511622) (lf 128650914381924) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 58830516477995) (lf 7674512144379207122956) (lf 58830516477995) (lf 58830516477995)) (lf 3539321)))) (node (node (node (node (lf 155655) (lf 83571944390680) (lf 155655) (lf 155655)) (node (lf 123705863905425) (lf 8053981212) (lf 123705863905425) (lf 123705863905425)) (node (lf 14564237449) (lf 1103466580228128776) (lf 14564237449) (lf 14564237449)) (node (lf 62129856897103) (lf 5903633724897170210836) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 80999653353768227677749252) (lf 116557293076564) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053944579064430763) (lf 1053944574500094004) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16040714443) (lf 1130494776001740822) (lf 16040714443) (lf 16040714443)) (node (lf 2056379) (lf 855785095410728998) (lf 2056379) (lf 2056379))) (node (node (lf 29139004497941) (lf 8634031073187070640152) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633159703) (lf 8634058111277509328950) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577667287) (lf 1130514568285077542) (lf 16577667287) (lf 16577667287)) (lf 3277083)) (node (node (lf 119307280490633) (lf 100062403674140) (lf 119307280490633) (lf 119307280490633)) (node (lf 140200551866527) (lf 1053958868151615572) (lf 140200551866527) (lf 140200551866527)) (node (lf 17114521759) (lf 1130534362313244752) (lf 17114521759) (lf 17114521759)) (lf 3178841))) (node (node (node (lf 1335443) (lf 6845333515) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 7822239236948668891180) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 1103489669972656136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 202317723713584) (lf 8781397857995132813332) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 647215) (lf 954846689523630104) (lf 647215) (lf 647215)) (node (lf 95119165653132) (lf 116554944118836) (lf 95119165653132) (lf 95119165653132)) (node (lf 15101206735) (lf 138001058578458) (lf 15101206735) (lf 15101206735)) (node (lf 17114783983) (lf 1071961177267748926) (lf 17114783983) (lf 17114783983))) (node (node (lf 116558434312324) (lf 1008889886931681304) (lf 116558434312324) (lf 116558434312324)) (node (lf 9076653869361651925158) (lf 918836586081779770) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769429) (lf 1130522265135022122) (lf 66526963769429) (lf 66526963769429)) (lf 3195179)) (node (node (lf 85232590957989897477251082) (lf 954875276826345500) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624713411) (lf 117655261200470) (lf 13624713411) (lf 13624713411)) (node (lf 15101206689) (lf 6124994647185017716744) (lf 15101206689) (lf 15101206689)) (lf 3424613))) (node (node (node (lf 11074084997) (lf 119855827861556) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 954857687056285740) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921869) (lf 1103472078054785036) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 7969714098252183502870) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 774702706844860440) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 1053962166686400564) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 1130512368859136032) (lf 14295916691) (lf 14295916691)) (lf 3350935)) (node (node (lf 118209782145171) (lf 819749693805658140) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911211163) (lf 1053944574500454458) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008925627905638552) (lf 138004682096688) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3244351)) (node (node (lf 18143888187405) (lf 981902372551442460) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758931139) (lf 9371999951612480929882) (lf 13758931139) (lf 13758931139)) (node (lf 1603336999258325028) (lf 5534689831825006821388) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3482023))) (node (node (node (lf 1122313) (lf 918834388602028086) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 918834384642424884) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 1103473178103300116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523800663) (lf 7453367393773962166294) (lf 8523800663) (lf 8523800663))) (node (node (lf 1543675923) (lf 7896044216647034552344) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 7517028404) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530389) (lf 1103496268921569316) (lf 119311307530389) (lf 119311307530389)) (lf 3244303)) (node (node (lf 48930482233353) (lf 116553870114844) (lf 48930482233353) (lf 48930482233353)) (node (lf 11732412989545260630046) (lf 8043744303011894837332) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101305037) (lf 1130517868430622782) (lf 15101305037) (lf 15101305037)) (lf 3162443)) (node (node (lf 12819095707) (lf 1053965465221333020) (lf 12819095707) (lf 12819095707)) (node (lf 14430101703) (lf 139646433427556) (lf 14430101703) (lf 14430101703)) (node (lf 130307900334283) (lf 6272568601973985820684) (lf 130307900334283) (lf 130307900334283)) (lf 3359103)))) (node (node (node (node (lf 548875) (lf 9060122652) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 837764092583641132) (lf 1335331) (lf 1335331)) (node (lf 1712265) (lf 1103472077786349576) (lf 1712265) (lf 1712265)) (node (lf 69826438324327) (lf 7010438369321756573716) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112711552868493) (lf 117656804704342) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131685) (lf 954875276826345524) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 134702523662358) (lf 1712209) (lf 1712209)) (node (lf 2105589) (lf 936849888703545382) (lf 2105589) (lf 2105589))) (node (node (lf 46732801187861) (lf 8043744270026546003992) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957911) (lf 100063075139638) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134423) (lf 1130522264866586662) (lf 14430134423) (lf 14430134423)) (lf 3277089)) (node (node (lf 6789122479188201341064) (lf 1144014369366392860) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17248542905) (lf 1053958868554301524) (lf 17248542905) (lf 17248542905)) (node (lf 1144037465285836958) (lf 6051162634893771505672) (lf 1144037465285836958) (lf 1144037465285836958)) (lf 3391835))) (node (node (node (lf 1089541) (lf 7516422151) (lf 1089541) (lf 1089541)) (node (lf 55528357404707) (lf 7822257251347178405932) (lf 55528357404707) (lf 55528357404707)) (node (lf 129206375243971) (lf 1103492968507588616) (lf 129206375243971) (lf 129206375243971)) (node (lf 974899) (lf 891813891221798932) (lf 974899) (lf 974899))) (node (node (lf 1433745) (lf 83569729044504) (lf 1433745) (lf 1433745)) (node (lf 129753983254668) (lf 116556286296116) (lf 129753983254668) (lf 129753983254668)) (node (lf 1008921229322190992) (lf 1130514567479771162) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9445881521099734106302) (lf 936857586492899398) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 47832447000599) (lf 1053925882802765848) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 954865382429720634) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210438565912) (lf 16845832240) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3178801)) (node (node (lf 120409073868947) (lf 112157702848540) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 9371999949413457674326) (lf 14161600707) (lf 14161600707)) (node (lf 9445746396616225063072) (lf 5903651732698609958920) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3408231))) (node (node (node (lf 13221601413) (lf 9060532276) (lf 13221601413) (lf 13221601413)) (node (lf 12282355879) (lf 9371927868729675431980) (lf 12282355879) (lf 12282355879)) (node (lf 1495239061920104460) (lf 134699570036748) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2056371) (lf 7969732112650693017622) (lf 2056371) (lf 2056371))) (node (node (lf 5435957257) (lf 918817891967991832) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 123152013983796) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 1103473179177041956) (lf 14698569923) (lf 14698569923)) (lf 3178761)) (node (node (lf 7896026205551489900678) (lf 963864884028997660) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1126004372998013082) (lf 9371999934020294885434) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 190221619183642) (lf 138001998348358) (lf 190221619183642) (lf 190221619183642)) (lf 3547567)) (node (node (lf 1302559) (lf 1053959967663112220) (lf 1302559) (lf 1302559)) (node (lf 13758931077) (lf 1144037459110953056) (lf 13758931077) (lf 13758931077)) (node (lf 61029808365607) (lf 6124985642184786214924) (lf 61029808365607) (lf 61029808365607)) (lf 3424627))) (node (node (node (lf 1188963496369373188) (lf 1053942377423388726) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 90068884478223274941366282) (lf 100062269456436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 1103486372243030036) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 972878684917268506) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 8633913979596758794264) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 128650914381876) (lf 12550856883) (lf 12550856883)) (node (lf 121510330671253) (lf 1130534359360454692) (lf 121510330671253) (lf 121510330671253)) (lf 3178773)) (node (node (lf 84122774184073) (lf 6711312412) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325103) (lf 8634040113371674230868) (lf 12819325103) (lf 12819325103)) (node (lf 17114603739) (lf 1130514570298343492) (lf 17114603739) (lf 17114603739)) (lf 3391821)) (node (node (lf 1564831) (lf 6845923356) (lf 1564831) (lf 1564831)) (node (lf 1630405) (lf 8053981286) (lf 1630405) (lf 1630405)) (node (lf 9224444023324234498250) (lf 7453160222693544607756) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3473791)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102258473926667) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6644097059) (lf 981879282806980652) (lf 6644097059) (lf 6644097059)) (node (lf 50033081294923) (lf 1103475376321282056) (lf 50033081294923) (lf 50033081294923)) (node (lf 139654017663182) (lf 6125057704176870785044) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 918828891648401540) (lf 9060679782) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 24741897609229) (lf 112157031759924) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395921) (lf 1130514567211335702) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007261) (lf 972870983906361386) (lf 2007261) (lf 2007261))) (node (node (lf 83418980840616371454885892) (lf 8634040080386325397528) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802102669479) (lf 1144014369366786102) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 134702523826218) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3309861)) (node (node (lf 7969822190145161576584) (lf 981886979388424220) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 140750240546976) (lf 1144030862041350228) (lf 140750240546976) (lf 140750240546976)) (node (lf 53332287299617) (lf 5903624711100845686792) (lf 53332287299617) (lf 53332287299617)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 139646432673799) (lf 4630585349) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 837764096207568940) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8634058124478226456770) (lf 1103500665089097736) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1666396739890462770) (lf 1071957876316946452) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695879) (lf 1143997876691763224) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 117654455762996) (lf 4228259887) (lf 4228259887)) (node (lf 5704933395) (lf 1130493677161185312) (lf 5704933395) (lf 5704933395)) (node (lf 3162371) (lf 972891881070067792) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546404981246148614) (lf 83570400739352) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515673) (lf 8265105217603160948794) (lf 1515673) (lf 1515673)) (node (lf 14564384981) (lf 134703462531120) (lf 14564384981) (lf 14564384981)) (lf 3309873)) (node (node (lf 119859250946194) (lf 981901273039798300) (lf 119859250946194) (lf 119859250946194)) (node (lf 8338874188302428700867) (lf 119853613351002) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778806307) (lf 738665108900970504) (lf 6778806307) (lf 6778806307)) (lf 3391851))) (node (node (node (lf 73735) (lf 128649974415371) (lf 73735) (lf 73735)) (node (lf 12416508041) (lf 1053936877919060012) (lf 12416508041) (lf 12416508041)) (node (lf 121509793849485) (lf 1130507969470382092) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224480056518695862450) (lf 765694403246637078) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9731940489) (lf 83569595023384) (lf 9731940489) (lf 9731940489)) (node (lf 1369121227842879504) (lf 123153356161076) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 48933972369477) (lf 134701180649508) (lf 48933972369477) (lf 48933972369477)) (lf 3293449)) (node (node (lf 13745439023113) (lf 94564845453340) (lf 13745439023113) (lf 13745439023113)) (node (lf 483357) (lf 963882477960216652) (lf 483357) (lf 483357)) (node (lf 14698569931) (lf 138002669437008) (lf 14698569931) (lf 14698569931)) (lf 3260741)) (node (node (lf 2080595991) (lf 119853479051292) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 128649974825060) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219110) (lf 7010429357724455305228) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424633))) (node (node (node (lf 1187977) (lf 981886982408585274) (lf 1187977) (lf 1187977)) (node (lf 129204361732267) (lf 1144014369366392884) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731147) (lf 1103496267847827476) (lf 7449731147) (lf 7449731147)) (node (lf 139654554370230) (lf 972878685319921696) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 12013723795) (lf 8633995044390051610648) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 139646433427508) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 137999849750566) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162391)) (node (node (lf 101715631349911) (lf 8053489692) (lf 101715631349911) (lf 101715631349911)) (node (lf 12819292319) (lf 1008922871475208276) (lf 12819292319) (lf 12819292319)) (node (lf 17114603727) (lf 1130514570432561222) (lf 17114603727) (lf 17114603727)) (lf 3244369)) (node (node (lf 53328528744465) (lf 139646433263644) (lf 53328528744465) (lf 53328528744465)) (node (lf 14027382921) (lf 1144042956669255786) (lf 14027382921) (lf 14027382921)) (node (lf 15906726093) (lf 828753600296828940) (lf 15906726093) (lf 15906726093)) (lf 83571943833624))))) (node (node (node (node (node (lf 155653) (lf 83570400100359) (lf 155653) (lf 155653)) (node (lf 10805829785) (lf 128650377510940) (lf 10805829785) (lf 10805829785)) (node (lf 1712325) (lf 1130484879457419272) (lf 1712325) (lf 1712325)) (node (lf 62129856929895) (lf 909828289194442764) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 614411) (lf 112159246712908) (lf 614411) (lf 614411)) (node (lf 129205167055019) (lf 1008908577555300404) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040730831) (lf 1130488178931875862) (lf 16040730831) (lf 16040730831)) (node (lf 2089211) (lf 1071957877390688292) (lf 2089211) (lf 2089211))) (node (node (lf 1220629) (lf 8265096191712208519192) (lf 1220629) (lf 1220629)) (node (lf 1387137825643986964) (lf 8634040096878999814198) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12618104419557713788950) (lf 1103489671985922086) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3162395)) (node (node (lf 88520954912905) (lf 963870381587218460) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911309471) (lf 116555749556308) (lf 105015911309471) (lf 105015911309471)) (node (lf 17114554575) (lf 1130522267282505802) (lf 17114554575) (lf 17114554575)) (lf 3490133))) (node (node (node (lf 1204359) (lf 9060515868) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 94565516607532) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 138001058430984) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1144045712696787118) (lf 828753600833699860) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 647185) (lf 819738698689249304) (lf 647185) (lf 647185)) (node (lf 130303739125925) (lf 963886874261880884) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396716473473078771728) (lf 1130494776270176282) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1720444884563640382) (lf 891817192172601406) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 116558434312338) (lf 1008889886126374936) (lf 116558434312338) (lf 116558434312338)) (node (lf 135802505322647) (lf 1144014369366933558) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769431) (lf 1130512369530224682) (lf 66526963769431) (lf 66526963769431)) (lf 3309863)) (node (node (lf 50031738740763) (lf 102262098051100) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 1053959967663226966) (lf 5033730115) (lf 5033730115)) (node (lf 15101272273) (lf 7969660047360073564168) (lf 15101272273) (lf 15101272273)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 102258474123275) (lf 4630814725) (lf 4630814725)) (node (lf 94569074278532) (lf 8265096202707324796972) (lf 94569074278532) (lf 94569074278532)) (node (lf 1053962173398212802) (lf 1130484879725854732) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2007219) (lf 7674755343157132083220) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 8264916047727113371672) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 1144031961552699444) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 137999447097376) (lf 14430150867) (lf 14430150867)) (lf 3252619)) (node (node (lf 100615985504407) (lf 1143997876692451352) (lf 100615985504407) (lf 100615985504407)) (node (lf 32439015923739) (lf 9371927876426256826426) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709622493337) (lf 134704670638128) (lf 123709622493337) (lf 123709622493337)) (lf 3506485)) (node (node (lf 15944730714125) (lf 116555749425180) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953868503918561476612) (lf 119854284456026) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 128658095751330) (lf 972878683709308936) (lf 128658095751330) (lf 128658095751330)) (lf 3375473))) (node (node (node (lf 1237127) (lf 8053489675) (lf 1237127) (lf 1237127)) (node (lf 1351817) (lf 1144008871808729132) (lf 1351817) (lf 1351817)) (node (lf 8707854109071898132676) (lf 1103464382010146836) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147479) (lf 972878684648833046) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027071633) (lf 1143997876691959832) (lf 14027071633) (lf 14027071633)) (node (lf 1369155862660481040) (lf 8053882932) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1531272257522515988) (lf 1103490771363348516) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3326221)) (node (node (lf 18143619751945) (lf 100059182432284) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823216705591) (lf 1144026463994675276) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853205) (lf 1130511271360757822) (lf 14832853205) (lf 14832853205)) (lf 3260743)) (node (node (lf 12819112095) (lf 1144034160575987740) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821735768159698950) (lf 1144042956669141092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098570) (lf 7969660049559096819724) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3187075)))) (node (node (node (node (lf 286727) (lf 1143997877296545816) (lf 286727) (lf 286727)) (node (lf 15100813465) (lf 139646433361948) (lf 15100813465) (lf 15100813465)) (node (lf 1613961) (lf 1130488177992351752) (lf 1613961) (lf 1613961)) (node (lf 62129856897071) (lf 6051207677487115059220) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 81000833945388945089052676) (lf 116557293224020) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1053944578930204834) (lf 102262098051124) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1695943) (lf 1130496975025029142) (lf 1695943) (lf 1695943)) (node (lf 2105595) (lf 882806693175001126) (lf 2105595) (lf 2105595))) (node (node (lf 46731190542357) (lf 954846691403137048) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503578646) (lf 1008906378800791606) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564384919) (lf 1103496269055787046) (lf 14564384919) (lf 14564384919)) (lf 3178785)) (node (node (lf 119309428007061) (lf 1053942375476805660) (lf 119309428007061) (lf 119309428007061)) (node (lf 140200551833775) (lf 116555749572692) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144037465285902542) (lf 1103512765085892696) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3227993))) (node (node (node (lf 1597587) (lf 128649974218759) (lf 1597587) (lf 1597587)) (node (lf 15235113123) (lf 7896026213243641315372) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 1130511267736879112) (lf 120410416455883) (lf 120410416455883)) (node (lf 202317723467824) (lf 101165002260500) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 81605370723245044590002182) (lf 963853888912588824) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129753983303844) (lf 116555078336564) (lf 129753983303844) (lf 129753983303844)) (node (lf 15101206733) (lf 1130507970409906202) (lf 15101206733) (lf 15101206733)) (node (lf 140204310388927) (lf 909834889216999492) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1237015) (lf 1008889887468552216) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 9371864826031473524794) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332377) (lf 1103512761998884906) (lf 53332287332377) (lf 53332287332377)) (lf 3244331)) (node (node (lf 85232590957989897410068490) (lf 112156897542172) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 117655798071382) (lf 14161584323) (lf 14161584323)) (node (lf 17248821409) (lf 828744803935240200) (lf 17248821409) (lf 17248821409)) (lf 3457381))) (node (node (node (lf 13221568645) (lf 123154362794036) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912193109417990) (lf 9371900847131911159852) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 42336231399437) (lf 1130493675819008012) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 6272631657866327261206) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 9371720692151699734552) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 119854284357684) (lf 12819226795) (lf 12819226795)) (node (lf 14698602707) (lf 1130514567882424352) (lf 14698602707) (lf 14698602707)) (lf 3482023)) (node (node (lf 6715326495144419672198) (lf 837764092583575580) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 102816351084699) (lf 102262098411578) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794139) (lf 138001461477438) (lf 1794139) (lf 1794139)) (lf 3277119)) (node (node (lf 2214830101) (lf 1008923970718318620) (lf 2214830101) (lf 2214830101)) (node (lf 14295802051) (lf 1144034160576168026) (lf 14295802051) (lf 14295802051)) (node (lf 1603336999258325028) (lf 5682263784414951669772) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506545))) (node (node (node (lf 9739988966106397196292) (lf 954863185621057590) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 954863182198259764) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854107422429315212) (lf 134700106907668) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800631) (lf 7674728322658879438870) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812111379) (lf 8264979098121896673304) (lf 1812111379) (lf 1812111379)) (node (lf 3557187619) (lf 8053899316) (lf 3557187619) (lf 3557187619)) (node (lf 117112149942421) (lf 1130517866685792292) (lf 117112149942421) (lf 117112149942421)) (lf 3260687)) (node (node (lf 10330573015638421454868) (lf 117653515960348) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11732696719070832476190) (lf 8265105231896812109908) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14832804045) (lf 1130522266477199422) (lf 14832804045) (lf 14832804045)) (lf 3195211)) (node (node (lf 1302683) (lf 123152819290140) (lf 1302683) (lf 1302683)) (node (lf 963883583311200390) (lf 128650377511014) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407411962059) (lf 675616913140924428) (lf 131407411962059) (lf 131407411962059)) (lf 3383707)))) (node (node (node (node (lf 286739) (lf 3489890315) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 918828887084269612) (lf 2617548835) (lf 2617548835)) (node (lf 1777801) (lf 1130493675550572552) (lf 1777801) (lf 1777801)) (node (lf 61030076833871) (lf 7969669061156398088212) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 112711552835717) (lf 117656804851798) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288703019) (lf 963882476215304244) (lf 3288703019) (lf 3288703019)) (node (lf 53331750412365) (lf 138001058545686) (lf 53331750412365) (lf 53331750412365)) (node (lf 2105581) (lf 972878685722574886) (lf 2105581) (lf 2105581))) (node (node (lf 46732801122309) (lf 8265105198911463276568) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015777091751) (lf 1144014369366769718) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577650887) (lf 1103512761730449446) (lf 16577650887) (lf 16577650887)) (lf 3326241)) (node (node (lf 7969714099905612644488) (lf 918836583665713180) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17248542881) (lf 9371999948313946046548) (lf 17248542881) (lf 17248542881)) (node (lf 1144037465017401502) (lf 6272523563778688778248) (lf 1144037465017401502) (lf 1144037465017401502)) (lf 3440987))) (node (node (node (lf 872488965) (lf 9060614172) (lf 872488965) (lf 872488965)) (node (lf 55528894275619) (lf 8043618180232095678508) (lf 55528894275619) (lf 55528894275619)) (node (lf 129207314784459) (lf 1130514566271811592) (lf 129207314784459) (lf 129207314784459)) (node (lf 811091) (lf 909828289731313684) (lf 811091) (lf 811091))) (node (node (lf 1695889) (lf 1053925882802176024) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 1144030862041055284) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1130517866014703642) (lf 1728595) (lf 1728595)) (node (lf 17249067233) (lf 972886383511928902) (lf 17249067233) (lf 17249067233))) (node (node (lf 47832447049751) (lf 83570400722968) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515703) (lf 8634031091878768312378) (lf 1515703) (lf 1515703)) (node (lf 12691900403601495457816) (lf 138001460478000) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3211569)) (node (node (lf 102265185853586) (lf 112158239719452) (lf 102265185853586) (lf 102265185853586)) (node (lf 15235342531) (lf 117655798153302) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 828750301493461000) (lf 1859683) (lf 1859683)) (lf 3424615))) (node (node (node (lf 11074183301) (lf 6845530123) (lf 11074183301) (lf 11074183301)) (node (lf 819750800901554310) (lf 1008900881242652716) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724082885) (lf 137998104920076) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859795) (lf 828753600967917590) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 954846689523826712) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 123152148201524) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 1130494776941264932) (lf 14698569875) (lf 14698569875)) (lf 3211529)) (node (node (lf 7896026205551422750854) (lf 981879282806915100) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1126002723126591642) (lf 1144016568390123578) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1558295504352788506) (lf 134703731900490) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178821)) (node (node (lf 2214846491) (lf 117655261069340) (lf 2214846491) (lf 2214846491)) (node (lf 14295801989) (lf 1144037459110969440) (lf 14295801989) (lf 14295801989)) (node (lf 65428391780391) (lf 6272559594774731063308) (lf 65428391780391) (lf 65428391780391)) (lf 3252619))) (node (node (node (lf 1188963496839159814) (lf 1053942375476805643) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 90068884532267570048622602) (lf 100062403674164) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465223) (lf 1103489670777962516) (lf 5436465223) (lf 5436465223)) (node (lf 17114783959) (lf 828753601639006240) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013707411) (lf 837753101628162072) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 1144042956669141044) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834406084) (lf 1103475378334548006) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195157)) (node (node (lf 101715094462613) (lf 6845530140) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819325087) (lf 963886876006727764) (lf 12819325087) (lf 12819325087)) (node (lf 15101255887) (lf 1130517868833275972) (lf 15101255887) (lf 15101255887)) (lf 3490125)) (node (node (lf 1318945) (lf 128649974808604) (lf 1318945) (lf 1318945)) (node (lf 13356277897) (lf 139646433362022) (lf 13356277897) (lf 13356277897)) (node (lf 9224444023324234498218) (lf 7674521151578461880332) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 112159246352412) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 1008900880973856812) (lf 11208532131) (lf 11208532131)) (node (lf 58829174317131) (lf 1130496974085505032) (lf 58829174317131) (lf 58829174317131)) (node (lf 139654017663150) (lf 738671705970737172) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 112161729937549) (lf 1144042957273284714) (lf 112161729937549) (lf 112161729937549)) (node (lf 3288703013) (lf 1053954470104891444) (lf 3288703013) (lf 3288703013)) (node (lf 62127843418129) (lf 1130517865746268182) (lf 62127843418129) (lf 62127843418129)) (node (lf 1941725) (lf 972878685991010346) (lf 1941725) (lf 1941725))) (node (node (lf 117108257235091) (lf 963853890657894424) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669463) (lf 1053942376416755766) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 138001058709546) (lf 1777753) (lf 1777753)) (lf 3162407)) (node (node (lf 7969822190145161560200) (lf 1008908577555300380) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17181425824) (lf 1008923970986836054) (lf 17181425824) (lf 17181425824)) (node (lf 193520556769360) (lf 6051198663690790535176) (lf 193520556769360) (lf 193520556769360)) (lf 3375457))) (node (node (node (lf 1409392645) (lf 139646432673803) (lf 1409392645) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 837764096744439852) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 981897982156300482) (lf 1130522262853320712) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2023669) (lf 7969849205141493235732) (lf 2023669) (lf 2023669))) (node (node (lf 1433759) (lf 774702702281457688) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 117654589980724) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 1103473178908606496) (lf 6107619411) (lf 6107619411)) (node (lf 3187075) (lf 1071971072872398928) (lf 3187075) (lf 3187075))) (node (node (lf 84023517546408279848181766) (lf 83570937610264) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1531963) (lf 963872581684478010) (lf 1531963) (lf 1531963)) (node (lf 119311441764505) (lf 138001997414448) (lf 119311441764505) (lf 119311441764505)) (lf 3326257)) (node (node (lf 981886983952621714) (lf 1008922871206674460) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1613893) (lf 1053962166686482522) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 828753600028393480) (lf 7181492323) (lf 7181492323)) (lf 3441003))) (node (node (node (lf 188423) (lf 7516618759) (lf 188423) (lf 188423)) (node (lf 1515687) (lf 94565517017132) (lf 1515687) (lf 1515687)) (node (lf 130305886871693) (lf 1130512367516958732) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007253) (lf 101165136478230) (lf 2007253) (lf 2007253))) (node (node (lf 10805715085) (lf 83569729241112) (lf 10805715085) (lf 10805715085)) (node (lf 1369155862660497452) (lf 1144037459110920244) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 48933972369429) (lf 137999715532836) (lf 48933972369429) (lf 48933972369429)) (lf 3326217)) (node (node (lf 48929945346069) (lf 1053936877918584860) (lf 48929945346069) (lf 48929945346069)) (node (lf 434221) (lf 963882478497087564) (lf 434221) (lf 434221)) (node (lf 14698569883) (lf 134704671424600) (lf 14698569883) (lf 14698569883)) (lf 3342661)) (node (node (lf 4228112411) (lf 119853613269020) (lf 4228112411) (lf 4228112411)) (node (lf 12027664488512300269574) (lf 7517028452) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13208400238163494748198) (lf 7231790286609372577804) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3449251))) (node (node (node (lf 1253513) (lf 102263641899066) (lf 1253513) (lf 1253513)) (node (lf 102815948431523) (lf 918836583665713204) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 1130517865612050452) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161176) (lf 828753601907441700) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161207443) (lf 918817894384107544) (lf 14161207443) (lf 14161207443)) (node (lf 837769598262853778) (lf 8043618185729653817398) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9003002018649834291348) (lf 134702523793446) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227927)) (node (node (lf 119307817394327) (lf 139646432870428) (lf 119307817394327) (lf 119307817394327)) (node (lf 17114325175) (lf 1008922871609426004) (lf 17114325175) (lf 17114325175)) (node (lf 17114603679) (lf 1130517868967493702) (lf 17114603679) (lf 17114603679)) (lf 3342673)) (node (node (lf 10625473221738958618640) (lf 128649974824988) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1777863) (lf 139646433427568) (lf 1777863) (lf 1777863)) (node (lf 15906726061) (lf 7969759128750899150860) (lf 15906726061) (lf 15906726061)) (lf 819738704125280280))))) (node (node (node (node (node (lf 286725) (lf 83571944325144) (lf 286725) (lf 286725)) (node (lf 15100813471) (lf 128650914381852) (lf 15100813471) (lf 15100813471)) (node (lf 14027366537) (lf 1103464381204840456) (lf 14027366537) (lf 14027366537)) (node (lf 69826572574827) (lf 936849886958714892) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1155085) (lf 963886877550231636) (lf 1155085) (lf 1155085)) (node (lf 837765199746654370) (lf 102261292744756) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 13893198023) (lf 1130491477466808342) (lf 13893198023) (lf 13893198023)) (node (lf 2056427) (lf 828755801064947750) (lf 2056427) (lf 2056427))) (node (node (lf 46730922074131) (lf 954846690597830680) (lf 46730922074131) (lf 46730922074131)) (node (lf 1499191) (lf 963870383869182006) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 1103490771497566246) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3195163)) (node (node (lf 101715631349909) (lf 1008906378532012060) (lf 101715631349909) (lf 101715631349909)) (node (lf 140200551866551) (lf 116556286427220) (lf 140200551866551) (lf 140200551866551)) (node (lf 17114554527) (lf 1130534361910591562) (lf 17114554527) (lf 17114554527)) (lf 3359063))) (node (node (node (lf 1335431) (lf 6711115787) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 94566053478444) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 1103486371437723656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856716849) (lf 7305658332095684329492) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 385055) (lf 837753097467166744) (lf 385055) (lf 385055)) (node (lf 130303739125901) (lf 981901273039798324) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448525) (lf 1130496975293464602) (lf 14027448525) (lf 14027448525)) (node (lf 210015244697662) (lf 936853188446388286) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 954846693886673028) (lf 1008889886260592664) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135801968320663) (lf 7822338323837052616762) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348761) (lf 1130514568553513002) (lf 53332287348761) (lf 53332287348761)) (lf 3326247)) (node (node (lf 85231410240267290920763402) (lf 102262634922012) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 117655798054998) (lf 5033746499) (lf 5033746499)) (node (lf 17248821465) (lf 5682272789415183171592) (lf 17248821465) (lf 17248821465)) (lf 3375461))) (node (node (node (lf 9463472261) (lf 116557292929076) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 954857685714108460) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 1130485979237498892) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 7969930269934786052116) (lf 2056439) (lf 2056439))) (node (node (lf 1140957193) (lf 774702705502683160) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 1008926169741606964) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 134702523744288) (lf 14698586323) (lf 14698586323)) (lf 3285391)) (node (node (lf 118209782161559) (lf 1143997876692516888) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015911276715) (lf 1008908579166224442) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368537) (lf 138003205521456) (lf 14564368537) (lf 14564368537)) (lf 3522869)) (node (node (lf 1946378261) (lf 116556286296092) (lf 1946378261) (lf 1946378261)) (node (lf 11953940561512599404548) (lf 1144034160576086106) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 195719848542276) (lf 1071957875511640072) (lf 195719848542276) (lf 195719848542276)) (lf 3408241))) (node (node (node (lf 1368199) (lf 139647037456436) (lf 1368199) (lf 1368199)) (node (lf 1515657) (lf 1144008871808794668) (lf 1515657) (lf 1515657)) (node (lf 8117504253868195217548) (lf 1103469879568367636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121147447) (lf 1071957876451164182) (lf 8121147447) (lf 8121147447))) (node (node (lf 936836693155217544) (lf 8633895965198249279512) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1466419) (lf 139646433263668) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 1130512369127571492) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162383)) (node (node (lf 48930482233365) (lf 102258474123292) (lf 48930482233365) (lf 48930482233365)) (node (lf 69823216705567) (lf 1053954471044661324) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832853197) (lf 1130512370872401982) (lf 14832853197) (lf 14832853197)) (lf 3293511)) (node (node (lf 1319071) (lf 123152013983772) (lf 1319071) (lf 1319071)) (node (lf 13893165251) (lf 8053981284) (lf 13893165251) (lf 13893165251)) (node (lf 1630363545429098538) (lf 8781316788803793485836) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3219847)))) (node (node (node (node (lf 155659) (lf 94567060045852) (lf 155659) (lf 155659)) (node (lf 15100813457) (lf 139646433427484) (lf 15100813457) (lf 15100813457)) (node (lf 1777873) (lf 1103469878763061256) (lf 1777873) (lf 1777873)) (node (lf 69826572574799) (lf 6124994653782087483412) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 81000834017446539126980612) (lf 1008923973335646294) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053944579064422562) (lf 102262634922036) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16040714439) (lf 134700241125398) (lf 16040714439) (lf 16040714439)) (node (lf 2056429) (lf 891813892429758502) (lf 2056429) (lf 2056429))) (node (node (lf 29138736029701) (lf 954846691940007960) (lf 29138736029701) (lf 29138736029701)) (node (lf 11437512780695877238806) (lf 1008906380142968886) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441649815) (lf 1130517866820010022) (lf 119311441649815) (lf 119311441649815)) (lf 3211553)) (node (node (lf 119307817394313) (lf 100063074762780) (lf 119307817394313) (lf 119307817394313)) (node (lf 9371806279240076607646) (lf 116556286443604) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1008926177661403294) (lf 1130534362850115672) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3277145))) (node (node (node (lf 1597603) (lf 128651921014812) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 8633895976193365557292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206509478091) (lf 1103490769484300296) (lf 129206509478091) (lf 129206509478091)) (node (lf 974947) (lf 972858889278455828) (lf 974947) (lf 974947))) (node (node (lf 1187975) (lf 1008889885857382424) (lf 1187975) (lf 1187975)) (node (lf 129753983303820) (lf 1053958868151468084) (lf 129753983303820) (lf 129753983303820)) (node (lf 14027432081) (lf 1130511268944838682) (lf 14027432081) (lf 14027432081)) (node (lf 17114783935) (lf 936856486981271620) (lf 17114783935) (lf 17114783935))) (node (node (lf 30238650343447) (lf 9371954879332323426328) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 7896161328929044070458) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865689) (lf 1130534359763107882) (lf 66526426865689) (lf 66526426865689)) (lf 3260715)) (node (node (lf 102815008776339) (lf 112157031759900) (lf 102815008776339) (lf 102815008776339)) (node (lf 15235326147) (lf 1144031961552830550) (lf 15235326147) (lf 15235326147)) (node (lf 123709890961569) (lf 7010438362724686807048) (lf 123709890961569) (lf 123709890961569)) (lf 3506533))) (node (node (node (lf 10000375941) (lf 9060515892) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 963864886311043116) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 1130494775330652172) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056419) (lf 738672805482364950) (lf 2056419) (lf 2056419))) (node (node (lf 2214731785) (lf 819738698689445912) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 119854821228596) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 1103496268653133856) (lf 14430134467) (lf 14430134467)) (lf 3514795)) (node (node (lf 7895918115861830975622) (lf 918828887084204060) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126004372998078634) (lf 1144016568390041658) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 50033349713947) (lf 134703329247300) (lf 50033349713947) (lf 50033349713947)) (lf 3309887)) (node (node (lf 2214830093) (lf 117654455762972) (lf 2214830093) (lf 2214830093)) (node (lf 117111747289283) (lf 1053965465221365856) (lf 117111747289283) (lf 117111747289283)) (node (lf 195719848296484) (lf 5903624713299868942348) (lf 195719848296484) (lf 195719848296484)) (lf 3359091))) (node (node (node (lf 9739988966106397196292) (lf 100064618643510) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 963870381587218484) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707854109071898083468) (lf 134702523645972) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986798679) (lf 7674755344256643710998) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 837753100285984792) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 139646433280052) (lf 3959873587) (lf 3959873587)) (node (lf 121510599237781) (lf 1103500666968145956) (lf 121510599237781) (lf 121510599237781)) (lf 3293455)) (node (node (lf 10330573011789929414664) (lf 119852807651356) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11732696719070564040734) (lf 963886875201421396) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101288663) (lf 1130534361105285182) (lf 15101288663) (lf 15101288663)) (lf 3244363)) (node (node (lf 12819095703) (lf 123153356161052) (lf 12819095703) (lf 12819095703)) (node (lf 14027382981) (lf 128650914381926) (lf 14027382981) (lf 14027382981)) (node (lf 131407411962027) (lf 828744804203675660) (lf 131407411962027) (lf 131407411962027)) (lf 3408255)))) (node (node (node (node (lf 548883) (lf 102258473926663) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 954857684640104492) (lf 2885984291) (lf 2885984291)) (node (lf 972891882010476680) (lf 1103473177297993736) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 140203773485263) (lf 828750302298767380) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 94567664820356) (lf 123154362990688) (lf 94567664820356) (lf 94567664820356)) (node (lf 26941055131661) (lf 1008918473160097844) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192783) (lf 1130507970141470742) (lf 62128917192783) (lf 62128917192783)) (node (lf 2105565) (lf 1071957877524906022) (lf 2105565) (lf 2105565))) (node (node (lf 83417800140907063963435012) (lf 963853889852588056) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015777091735) (lf 1053942375477198902) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430036119) (lf 1130534359494672422) (lf 14430036119) (lf 14430036119)) (lf 3195173)) (node (node (lf 7969822190145161576596) (lf 954865381221548060) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12752191648) (lf 116556286525524) (lf 12752191648) (lf 12752191648)) (node (lf 1144034166482518174) (lf 630578717843881992) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3473755))) (node (node (node (lf 1409359877) (lf 9060679708) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 837764095536480300) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416439491) (lf 1103496267042521096) (lf 120410416439491) (lf 120410416439491)) (node (lf 811059) (lf 936849887495585812) (lf 811059) (lf 811059))) (node (node (lf 1302663) (lf 83570400133144) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 981902372551442484) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 1130534358689366042) (lf 5839167571) (lf 5839167571)) (node (lf 2105599) (lf 936859785516154954) (lf 2105599) (lf 2105599))) (node (node (lf 84022336846697872777953286) (lf 83570937593880) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416639129) (lf 954865383100809274) (lf 12416639129) (lf 12416639129)) (node (lf 12691900407449987498008) (lf 134703328297008) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3244337)) (node (node (lf 119857371898002) (lf 1144026463994478620) (lf 119857371898002) (lf 119857371898002)) (node (lf 14161633475) (lf 1144031961552912470) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 7969714090555602108424) (lf 6913040483) (lf 6913040483)) (lf 3457383))) (node (node (node (lf 13221666949) (lf 128649974415367) (lf 13221666949) (lf 13221666949)) (node (lf 12416508069) (lf 1008900882584829996) (lf 12416508069) (lf 12416508069)) (node (lf 114912724082829) (lf 134702523580428) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859763) (lf 7305658333195195957270) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 963853888912785432) (lf 5436088337) (lf 5436088337)) (node (lf 1071961176664260774) (lf 1053965465221333044) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8043744303020015894674) (lf 1103475378200330276) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3227913)) (node (node (lf 1253401) (lf 1008900880973791260) (lf 1253401) (lf 1253401)) (node (lf 483381) (lf 954875278705459276) (lf 483381) (lf 483381)) (node (lf 14832853195) (lf 138002266783818) (lf 14832853195) (lf 14832853195)) (lf 3195205)) (node (node (lf 2214846487) (lf 117655797940252) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289221) (lf 123153356292192) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 666609713886167052) (lf 61029808136231) (lf 61029808136231)) (lf 3375481))) (node (node (node (lf 1122437) (lf 100064618741814) (lf 1122437) (lf 1122437)) (node (lf 90068884532267569981440010) (lf 100063074762804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 1103490770289606676) (lf 7449747535) (lf 7449747535)) (node (lf 17114783927) (lf 7305658338692754096160) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161191059) (lf 7896125281440327368728) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 8053981236) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 1130496976098770982) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3227925)) (node (node (lf 119307280507029) (lf 128649974415388) (lf 119307280507029) (lf 119307280507029)) (node (lf 17114325179) (lf 963886876543598676) (lf 17114325179) (lf 17114325179)) (node (lf 17114603735) (lf 1103500669115629636) (lf 17114603735) (lf 17114603735)) (lf 3178833)) (node (node (lf 53328528777241) (lf 7517011996) (lf 53328528777241) (lf 53328528777241)) (node (lf 14564335815) (lf 139646433427558) (lf 14564335815) (lf 14564335815)) (node (lf 9224444023324234301610) (lf 7969669056758351577100) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 83571943637016)))) (node (node (node (node (lf 1204357) (lf 116557292929052) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 94564711301164) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 134699301601288) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407344681134) (lf 828752501322055700) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 112161729912964) (lf 9060679792) (lf 112161729912964) (lf 112161729912964)) (node (lf 26941055082509) (lf 112157702848564) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192721) (lf 1130534358420930582) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153058959936815324) (lf 114361557975088) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 117108257235077) (lf 963853891194765336) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642841239) (lf 9371999931821271629878) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348821) (lf 1130507971483648042) (lf 53332287348821) (lf 53332287348821)) (lf 3211559)) (node (node (lf 1269787) (lf 102261292744732) (lf 1269787) (lf 1269787)) (node (lf 17181376672) (lf 8634085150467459645526) (lf 17181376672) (lf 17181376672)) (node (lf 193520556769312) (lf 6124985639985762959368) (lf 193520556769312) (lf 193520556769312)) (lf 3408225))) (node (node (node (lf 2483134469) (lf 819749699241558060) (lf 2483134469) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 9371783753541599313964) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1053955576194228418) (lf 1103512759717183496) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 2056437) (lf 7453367392674450538516) (lf 2056437) (lf 2056437))) (node (node (lf 1695903) (lf 7822194189957278826520) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 1053959967663112244) (lf 3154468903) (lf 3154468903)) (node (lf 5839151171) (lf 1130494776672829472) (lf 5839151171) (lf 5839151171)) (node (lf 3195139) (lf 1071975470918910040) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546408279781031942) (lf 1143997876692369432) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228341803) (lf 981886980193992762) (lf 4228341803) (lf 4228341803)) (node (lf 15101272279) (lf 138002265882672) (lf 15101272279) (lf 15101272279)) (lf 3375413)) (node (node (lf 18143888236565) (lf 116554944118812) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530505150531) (lf 119854821310554) (lf 55530505150531) (lf 55530505150531)) (node (lf 6913024035) (lf 7305658325498614562824) (lf 6913024035) (lf 6913024035)) (lf 3457387))) (node (node (node (lf 319495) (lf 9060614196) (lf 319495) (lf 319495)) (node (lf 1368201) (lf 1144008871808647212) (lf 1368201) (lf 1368201)) (node (lf 114912724033677) (lf 1130514566540247052) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023543) (lf 972859988790083606) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 1053925882802372632) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795126800) (lf 6845923380) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 46734814781461) (lf 134702523777060) (lf 46734814781461) (lf 46734814781461)) (lf 3178765)) (node (node (lf 18143619768329) (lf 94565516541980) (lf 18143619768329) (lf 18143619768329)) (node (lf 434205) (lf 9371909871923351961676) (lf 434205) (lf 434205)) (node (lf 14698504347) (lf 138003206307928) (lf 14698504347) (lf 14698504347)) (lf 3162439)) (node (node (lf 4228112407) (lf 1053962166686400540) (lf 4228112407) (lf 4228112407)) (node (lf 12027736546106338197510) (lf 139646433280100) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 7305577262904345001996) (lf 1925227) (lf 1925227)) (lf 3473785))) (node (node (node (lf 106507) (lf 102263641915450) (lf 106507) (lf 106507)) (node (lf 129204227498147) (lf 954865381221548084) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448523) (lf 1103500665894404116) (lf 14027448523) (lf 14027448523)) (node (lf 25233924214) (lf 7969759141945038684196) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013756563) (lf 9371864807339775852568) (lf 12013756563) (lf 12013756563)) (node (lf 3557187621) (lf 8633913996089433210934) (lf 3557187621) (lf 3557187621)) (node (lf 1761367) (lf 138001058676774) (lf 1761367) (lf 1761367)) (lf 3277079)) (node (node (lf 101715094462601) (lf 837769590141796380) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325167) (lf 1008922872280514644) (lf 17114325167) (lf 17114325167)) (node (lf 14698602703) (lf 1103500669249847366) (lf 14698602703) (lf 14698602703)) (lf 3375445)) (node (node (lf 87046200935750735069642768) (lf 7517028380) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14564253833) (lf 1103458883646619656) (lf 14564253833) (lf 14564253833)) (node (lf 15906480301) (lf 101164465389580) (lf 15906480301) (lf 15906480301)) (lf 837753102634795032))))))
set_option maxRecDepth 524288 in
private def p34572 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb0c0ed808108e21944327805d1efa03640688d5b184a011c23f848101363c0422f83ba9f9b32a40ed8c9099c334cc67082931a393f2e3f286fa9f8f017401c80cf02be3efe0368f77815a3ddc369470b8f861c2a7c3c2d10d161a141288f609f071a3406e839e8d8f1a2c3438f8283431a3c34586870d8e06847b782d1055a3e0e112828e9edf06846798d17042a017c36382910d1e1a2c3428f6f0146029c0e98d4b055a0b341c783071f953dfe78782da9edf352c0d08d170d8e0a44347868b0d0e0ab4166828f00563ec465b80811ede3d8c06a8f869edf1a2c1668687051e009c7b7847103e6030a7b1c2b91ac7017c7be41a183e6068239cc29105b506867df86c71a960a8c69782b701060a44346868b0d0a3ea465b81a105a20e3c18a8323073e327c02e81db1efd06866b181a1072233420d0cfbf0d8e352c7e68c4101a20a8c6978d170432017c7b18fa9196e01447b78099056e020c1488f8305b61ce43998d8b0d7a117c22b86bb0e5235e46c3827100760e940d0801a9f473e8c38e4f7f8d121a147bf4fad8e660b6a7d5c2d1065d3d8e7c38f631f9a31027b1cfc705a2345c05c8d4b1f5a3efc3638d4b054634bc10c82b7060e3eac7b14fcd84c2358a7e5c2db1e1e09227e4c7e50e393f1e0fa868d1f8b1a2c342838f1f870cd41cf4fc18fce1c1a7dfc6c71f7b1a3c3458687055e0acc1668fba9edf1b1c347868b0d0e02cc7b782af05663eee10f828e9edf1b1c6a58f6f016a0a4434686890d0e024c06f80dd01b611046c58cd1073e31046c38f83062a016c0428d1705721ce27dcc7e50ebd3ede3838fb58fce1ba2363c6c71ac53ece38681fe9f531a2c34481b89ee3194c323806500ce0cbc7b846c78722352c7c58d2f0d8e0a4c679829718c6014415b868b0d1233447c182611882025c0588f6f03720c1c18b8315196e327c68b80ef04323ea27d8c1eb1ecd3eb67d6815702ca057c6418c9f1f5f03c40a64fad81aa3e0c02f81fd0e221b1436b80749f57017c124871d0d7a1b4c0688f831f52057c002806c9f53017c0af813704921c8e37f87c30e453e9e09b806d1f4b1bec7d1c7e50da53e860fe81171f3f1c3c7cec7e70de93e6e3f687ce8d8f3e2c3638d2e9f2f03547be4f899dbe0e7a363cf9703e63e24344868501063e6c05980c1056a0b4468b8d4b00be1b1a7cdc0831f121a2c342838f060e0c8c68b805f04320afc124871d0d7a1ccc6a582db018a01946a58739019603446c58c631882011c06184a701353e6622b84409f2f327c02e81f31f121a243428f970166030415a82cd1a9634bc04186c69f2f07cc3458685071e0cd46b14f958d921c927c9c7ef0f771fa43dd4f9181ae07f27c7c725015a1b243774f8d8d161a247c04f8b8d161a1c166828a9f133e0c7c3ccd10722358a7c1c1d30d161a240ea81d71f053e1610c82489ec73d8c64f4f83993e32dc7c0c0f903791b1e3638cd11eff1ce476f8d8a9efb0b6c0568f7b8e663dde3f286e68e731a2434380d905b61ccc35e86e7015a11cc23a8f728d8f1a2c344868501aa0b6c39c86c70e26164c2cc82011eee06e465b4f798d161a147b04f77837e07046418c631eeb013c04b4f739b023c546c34f718d161a1405b80b9071d3dbe34586851edb02c43e4c0b3071d1b3636687c89ed7198436886a49ed3124c2324f678d161a240de4f65891a165a766c6611d993d8e18b8d629ec307cc1c742298cba0f442b684f4844f089c114865a9ebf13943c286810d9f1b3c3f046d18da21faa7aec1f70b3d3d6e03c820903353d660a3832e9eaf19843534f558fb21d063f487408da31b443eb86809ea73d342cf4f518cc21a023d0ceff00611e0e2cf84b70f421e0c2724f4f8cda1a9a3a4c7ed0e913d363c087e90f3d3d2e25e85529e9304cc18647d38fa618ea3c1c7dd0f053d1e072839e8e071b3c38147918fda1e427a2c7910fda1f5a7a1c20f01853d0631d87950fba1f4a3c3c7ed0f0d3cfe345835106a60be41444f3d805600b42e24f3b845a0b3c1444f398ce6149c79bc1330a093cd616682869e670f1400d87550fca1aea798c5fb0ace10d42324f2f8d4618a43f587ed0f893cb633e8f2b8b3a3ca63ed87dd0f413c9e25b84e29e4b088410f83549e470b341444f17891a3c5a790c37706a13c7e28b851102053c6e34b85691e353c7634b856b1e3708440f283989e3303d40904ee187623b8278bc5091ded3c5624383b108893c4e0b88f1181e20482787c71d0fca1cca1aac68b06a93c3624681f10a2e163a785c6850d6e1a7a784c0b5017e0842783c009000a000423a850107ba04e4782c7651e071f0c37f4f01817600c277fc2210446196a77ec48908893bee24880c29df3120c77bc1e70b1d3bd65ec867517453bce07081e302f20842778c54d1ddf1a1476f4eed82e203c40914eeb8ad611ba774c6850d0e1a2c5a94ee789423b963af8ee38fca1dda770c48708793b760f382110d72168c34f459187563b722c6c591017e163276fc1e70b56120c2c94edd88aa3b6e23f843c9db3199c29886809daf19fc2e48ed58fb21ea63f487a89da719443218ed18bfe15ac34f4ecf895612c40614ecd8cfe1a943eb8ecb8fda1faa764c6650a521a02763c101036d2e867638b7f0a422e82763c5250a562dd2762c4c9099600c2761c22505960952760c4bd0aa1) (ReplayFast.packedGroup 6 0xe9c21380511f051b2e0418fed1a1e35f465a8fcd08fa1b2c3904bc78c0e2f1a151c68b0d0e0b3414582a31f792d3e02380969697256c4ba823713e51b2634586870d0a2d3c3038b4a8143193c7f681ef1f1a068469c82bd0d161a240508fbd1f161b246288cf7194e3494065847d189230742098d290c4e2f145a681a313fd312601a893b00e2092c36980190d7a1d7c1ef46c983de3e340508fbd0c9e068469c82bd0d0e1a143648c491ff63dc414b8a5b14be3fc63038a5c9ee33fb46278c5d18023f3423e893a98931a2434280d501963b7c62446c99fe203640658c608143193c0f78f8d1a72068405082a31e0240243648ce11fe11b263648ef188fe3dc2364c2bd0d121a1c80586c901aa03446088c351de217845e1500b88f611f46bd46c99fda1a2c34486870d9234246588d7b1f9a17843908b4b17861b2e36281a520051b263658fcd0e4a24ec3648c350ece3e62365c68b0d121a1c6528d0b0bc20e9c5a58bc307be06943b480ad0d961bc249dc71d0e4a1af436486d30ece24ea804c64f05463fb40f78f8d034234e415e8cf71a4a307423e80d11fca037c80480c11ee2349c1d383df0ebe1d9c35e86c90da61c940388007049540260f78065200f120c06150058d8a400e37580ac854707bc34586870d0a0b34145838f05460c5c1344fe599c20af434586891e02329c6928d29183a11f43138bc5169a06947c3c0ad0dce1bac35e86c50da61d8c49dcf8700e1028632781ef1f1a068469c80db01423fec2098fe5127540063ea87629fff0b3468e4ffd85460a2a49dc07d12761a44328863f04ce103420a84f517e62e342978d5e9fcb3fb415e86271afa11f47f24ffb88263fc27fccfcd07be3fce392879b0ecd3fc67f68fe89fdf1a2c3438bed169a09b416f4fed80be01846844fe981060af434586890d0e3fa423b862717da2f145a6826d05be1ccc35e86e70e3a02b47e681a519493fa634486851a1e35f47e6847d1fd9028606d864f03de068469c82bd0d121a1405080a501aa03647f484131a1e35f47e68fed8e4a1b243b383df07c60e9c27f8d830912165a7f4c1ef00ca1a243428fe509063b7c06182cd19813f960f780650d161a146948d0f1afa0b341c780c3060e12241268d830e4a0e9c364876707bd3f8e109828e9f9b08641254f99874e0f7a662ccc51dbe350a7c1c44701353dc634486871f3134e669c8f711842033c7f74f7184ce34ca777c68d073d34e60d08fed0c9e33ec1638d3903a607bc0f581e5195202047f24d399dde193c67d81a11fe234e468c8f7101823e0c7e68fe89f070864163805f1f06092c2eb8ff71a793e0e7f682c700be1a2434287210e4a1b1436486eb0ece02b47fc8cc51dbe3f8c6a14f718c9e33ec0d08eef1a72346410c8ff11fda0b1c02f868b0d121a1c34286530c8e0e3c19a83071ee23e0c197824901863e343908ca90d8a1bac056848d091234f469f85d70bc22d2c0d28bc29a733fb467d82c700be1a2c3438685059a0a2c151838f051e0cd4183821304d2092439286c9081a10043b38d391a7a0e8c2eb83de9fe31a2c3438081010632a468c8f67059a00ac1474fe99fda0b1c7f48fe59a66098c1338fe49fcf017c345868704923e141098d191fc30b341474eef83423fb43278cfb058e017c34586851f7a31547c5807f1a323bbc7f88ff31fc202b41c780c11ff233147f38fcd9f523f327f3c219058e017c34486851fee34f42eb824b1dbe3f9c6a14ff983aa075c6548f8d19213fde34486851feb145c2cb4ff3843201fc163805f0d121a1c37486eb0d821b1439587210496175c69e8f151a7e1784139829b19ba098c6994ff198aa03247f7ccc51fd30e446994eef8c9e33ec7de8f8b1a32086462a81a11fda0b1c02f830704921c8436286eb1dde3f8603f81d303ca02b40648cc49ddf3fa46a18cfb1f7a3e2c68c8219058e017c18382490e421b143758c5500fe3fb47f080ad01923bbc6624fed8d121a1c23d847d1fd734fc78a8d3c9ddf1a247774fe18d121a147f08f8d1952075476f8cc49fd333ec7de8f8b1a320864163805f060e092462a8fe11fcf017c03f8477058e1c8436286eb019a02b40e987250d921d9c38f86c10eda3f8c244848d1a7e34f42f0844b074e109a7f1c47700be1a24342859709fe145c69e85d707c53f863298647066a0cba327c1a10d161a14168864f1f7a3f8c7f081d3071e0cd41918d330d1a0e7c344868518b20a5c76f81d31fce189c64e81db1f5232d27f3c6870d0a29747f38a609fc306847f1864f1f7a3e2c16880670d161a147f081e507220e3c1918d3318b21a24342800d08e2030c10785929fcf184c5324fe18d1a0e7c168868b0d0a3f827f2ccc519ba30847e38c90801b020c14b80cb00193f8e3278fbd1f160b4434586851a3a3f8618a8f609fbf01b400281369fbb036423b8fce85c30b840564fdb8dc23f663f387349fa33f440564fd78faa1bf27eac6fd1fa71f543754fd18dda3c0c09b464f84b2193a7e7c0ad0c4e0b8637782e10e771b2439d4f8780120f7a006c2bd0d121a1c16d8f7d0e66003402e80610d7a323464c87291e2a09cc2f08c9a9e0302040418ca699c303640688c38992b0144122464f85a21b1c03381a10d1e1a2c34286530ca20ab47c381f3071e0c541918f8301863ea47ba810319c2347464a8d331956)) (q (ReplayFast.packedGroup 6 0x86c77782a301820b345f68f15088a00b41d08fb10d8a3264646847d0bae3fe2362cf010d0e1a2478a805f057a34746a98cab043211f42eb81db049600343908c590d8a3bc43758d5b185b03640564bed8436294c6ab421b84c6086a185c68b0d121a1c34282cd051e00bc7b142d987ea35ca10dca530142068469c82bd0d121a1c133821b1e2a326c6748c3501a200e416c82db00be1cdc36286d700da057c1c88ccc85b30a441498f8b1a4d086e133805f14a602840d08d39057a32ec16c8ce919ce30547bc847d0bae2fb467686271276092c1268bdd17e6086c1858ed697db3054673805f1de2312462642d9834234e4529805f057a193c10a82d9186a0d148058d7b01a22fb216cc1a11a72028465d833b05b230b42eb86050c2630c43428ccb128930b669c8f79042a017c0d082bd04961c7435e86d3185a30c401c806d1997057c1c88cca9ef303440658ce11de23002616c1a108fa1c7435e87330dbe34e4344868712763e24778847f0b2230042208c2d00fe0a7c0208f789f13068469c82bd1872189c16f8fef05223e2c60e4f79888e023a65dc05f057a32246048c99042a034423e85d717db24ec12542d994a60284327868b0d121a1c34282d917da326c7bc8c8c97db0b6452980a11a72193c0d0868b0d121a1c3428bed197633dc7bcc2cd051e0a8c0178eef1ec7111419a8cc1817e0e3a65dc6530c8e32ec1978fff1ef132ee34386891e2a017415e833b066a0e447bc80c1059a11146928cc1005a0e8423e85d701aa075c7d88b17127204cc1f287631e0240125f6c68b0d0a349c16682a31dde0cd47b042d994a632ec6ab864f014232ec77782a30182068469c86890d0e11140168fb119fe1a1c3448f15057a1a1c7b18c990bae2fb47c482d9052e311a7b1c26b057a1a1c6a98cab08fa175c0ed800d17da3e2416c8c5899770e4465d4c5d8d121a1c78a844118ba115c6be4cbb8106294c05081a11a720af432786890d0e32ec6858c8b197e3c5416e847d1a1132ee69c826719b2098c0418a530142068415e86890d0e3fec1498c8919d232ec78a81d719ce11f47b14cd981aa03446084a539a723fb452980d501a20e448044a53834233642f08ff71fda294c23d80851a720af47b181d71ff60a4c1c88cbb84c632ea7fdc2191f8f09cc7d6c7290d7a3eb27b1c2951ec533667fb8fed034211ec0428d39057a3fec7c59011198233641338c1c99b3075c7e3826319b140461c88fec9ff73fb43478ffb201f098c1564ffb85223fdc7f68a53034211ec04280a11a72193c3458687059a0a3c151802b1f623fec7b180d501a240261338c109ff7075c0ed8ca09fef3fb452981a108f602140508d390c9e1a2c3438ff7191a0b34145828f05460a440158c871f62035464281d51ec53fde04282bd0d1e1a1c342826b0bc2086413382631812322415680d105263e241398a630c121cac7ec82de9fdb3bbc34281e50d123ea46558edf0342193c0508eef05460b3468e85e114a611ec0428d39057a356c06c86271ff5294e3278a5319fd3dc60ed8fa91949294e3278a53072232fa529c1a10c9e34e40508c8b08f6021415e82dd83ae099c1318c191f8e3352151c68b0d0a194c32381e507220cbc1c740a18c9e0684345868503de028416e82cd05460e3c18b8d530bae33fa1a2cd0b0bae35ea16ec0a103de3e340d08d39057a193c34486871e023fdc1a28ee905ba342c78a8fed1a1211f47de8a530c0a184c7b84fdb9fb6023a370c7e70dc13dc634586890d0a2f345aa826d034a0b82529c64f1a723ef40d08a531ee13ef606c80cb1a1e3bc46274f718342193c34386891e2a342423e8fed1a720af47b882df0e661af48048bc89ee30a4c66a826319fd294e34386850c4e18246878ef11f7a313c14b8a6285bb068432781ef1f1a02841a28ee91fee3c047b882dc8c2b098c6ab42dd8342175c10c8d39057a35ec807861504e61ca435e873305ba0b6c31380cb1afa3bc462e46158342175c69c868b0d121a1430a86050c26404c7788fbd18ba294c51f80cb2021404e69c868b0d121a146be8bcd16aa0364808c1a51ec5403e0d085d71a720af4345868505260a5c6738c5d04ca3bc46be8ce108ee189c7fd861304da2d527fdc21900be1a243438bc91ff61af4806c73305c53ba63448687194a32cc2eb8f1519610d160f78f8d0142193c0d08345194a175c3608cb0868b06847fb81ef014234e432783451f1a3c043608fed0bc211ec15e868b0d0e1a147748295068240245a986bd0c121ccc16e50098dce1ca41398275042e069466a80ad04ca034460c434583423fdc0f78f8d1e02028469c829506893fee3738729015a069413b4ee98d121a1c3428bcb0c122f222eacecb0f4d174e3608d7c8a9f1b0462e43458ba6175410c85e1057a1a3c34486870d0a09cc39486bd0e660b743048a6317963ba4156854f068a08c45f28f9b8b9218ec7cd87a69fef07bc05081a10c9e33dc2eb86c11a493f4e3048605179502860f786c101410a8e20082a29f13020c02f82191f9a09cc38f8f838fce1caa7b8c1ef0d812fc67e987208d97017c7e646c1891a3fda16cc2930522020c7f682bd0d1a1a2434386850c4e1b2416c826d17e22f0c365860f01be3bc436080ad034a328c1318f888d83020c7f686e90dd61b04362876d0e423f346848d0b19aa) (ReplayFast.packedGroup 6 0x1b4c3b18ffd1b021b042468c9f215f165c077830909fe086a7fec3a72082016c34486850d0e1a2c1ee807109fe00d401c859718c633cc0608ffca0a31244828908585a63e22828c6890d0a4104248859703ba42a482890850d8214248418cf71a5632340b190ad86121c02842d0ab1af6349423990851af942ae23c84751a4e42146c150a985760b1467d5051a08212440ee808100b61a1434380ad0dd61f543b19051214e420469250a78d121a14248859709fe077404086c1210633dc8528c8ca0a31a2434290410922165c27f805b20a20e9c1ee50519a4e421482850a581de428e184821aa143175c7c74b558d0a1a1c345862716aa184c5a8509f82ae054a84dc2972135427625780c2a13741ac84c4f8781a23e1a6b7c6870c0e182436481a313f906860d08d6e9f7b016c7de8d78a13300d4047509789163e2284ac2e31e1e3e127ccc47300b63e62394c0710da61f94394829504e1424e05686e70fca1ddc2515091890a3e22844c6870d160a3c0139088a11f03941ce50898d1e1a1c345828b051e030c10f9088a11b13fc0ab814ea117016c7b8508981be0aca843c68b0d0e0b3c147802f0d12122c222505180b61a1c3458d271b06404416780d320a1421624290838d0a1a1c840c2cf0c4141fe167828ea0a30a3c685821f058a33a4056803920a141f66318ef11b1541ee64f8d6f01de0d0c0d65079992e326c83bc42320c541d602d800900dd41ce37880aca0e3327c23d8c9aa0df312423d8d2ea0db3e9c836505380b6414a7b9c6890d0e3dca836cd1f058635ba835c447088141a60298096a0cf016c0af8138a0cb016c01980709f171b1c7c58cb6a0c717842154fa785823e9a830c6c50ef5417e2f0827704ea00541b081a688470b041a18017003206b421182769f0f016c7c3505d83ea0e72807c15f201d402e8058d8108f2361a82dc6e701591b5e36b87d50e6e0b8a82cd02f0576347a82bc73305c634fa7bdcf7b05c5415682a82c70592340a82acd17058a35ba829c0ad20a31b9c3f286d300e141362eb8fcc9f1f3e3c1255041a09a4102827c03900e141361b190498d1a4012820d0412091412e301800ca093079c0f98cc8a08f002403847d18fd21f4431d504183e6410281ac05b206941161a1836aa0871b1439b504183ea1c9281fcf7700e940f60af903b819e40e602d8074a06f13fc2cc858ca06b00e4036503382be033c15c8700a063016c7df502f85820adc69a4fdf80b600ec0374fa7859234ba392c68d07391c0602d87010f361c941248015000e3e9a380c05b0db61c047ef4bf197e20932816c7c30e9940ae69a8309192140a67eb87089f6b006c0568fb50d7d3eee3cd873099bb1a1c3458cdd1f763462812d025196d409e3b183dca04b0d0c69747598faa1d6265fc0f1197d1da63a88768a0471ba40564fb7868602b47db81a6a04302b42508ee30dcd407e01b805b019e06fc03786f5022d407668c83431a69406e52981fca033016c063808b00de405e36286e2a02b0d0c1385013810609c2808c6870d160892807c05b019e075c0fe81371fae1c42806c77d0ea21b92112c22505960a3a804cffb11be2abc08689769ff73fec085811113853fee4858113116930466088c8702d63022608c16302c230427f1c4b90a5e3d7a367c6cf0f093f76794859e9f5b198433f4ca78fde1e4e3f487928fb71f743ed4a2f8dde02b23c0c7e90f011b1e363889d83da3ea243ac6890d1a1a2c1ce81e103711b1e7fd8d53195a40345178ca905761a3434783990d8e329c7808fe3055a32941308219181a09cc0688fac8d8f1a346a98cad201a0e743638ca91ff61a1434382cb059e329465b805f201221d41ab8af490eb0aec34486850d0e0d941b388751fba2272806c6c71aa6194c3238253066a0caa804ccb719521a2434286870d163b7c65a88818c4e2d42363cd531ff61a343638ca5110240160f3839c8d8f1a343638fe31fff0cd41cc4fe3995a1a3c51782ad04ae32aa517c6850d0e1a2c5178a389103354c3468399073a0cd419d8ca91aa632b415d8ffb0d121a144408fe30e3a1f9439982db01b2227676f8cb4910322046a98cad1ff61a1434786870d160d941848a63113a3ffa440cd53195a3fec34786870d1628e44408aff06123ffe642814d00560a3c8074fe380be1a1c3458f8504923f8c6534a2f94c60d945174ffb86b21a1c345835d15153fe633586a69fef35a423d8d6e9fdb1a1c3458fec9fdf07ac1c74fed851a0a2c01580bd1ecd3ef601d80709f1b07a47c64fb181ba3dd23f5c7ed0fd63d5a37ac6f50fce1b527c5cca70bc232ca7c4c6850d0e18927bcc2b7057233da7b8c00700e13d8e0728eef890a030a6b9c4910b25354e00682d51a731a1468ec68709221892665c0db169d32fe03281ef062e053265dc0ad1f6a1caa62cc7e50e5131362d2851a98931a243438d271e2a34925f6c7d50e41294e38886c58faa1b5a35ec5e11a150c2e0af81fc85bb1a24343847b08fa342c78a8d08843701740568fd5027d028627f8596801b086c3278a531a16068469c80a1001a0c2c67b80830d0e1a2478a8d0908fa322c15e839105ba32fa006c6870d123c54684847d191601747de82bd1dde079415182cd1ee233dc0068083189e02b477886e71a1e1af4313900c843702840d08d39057a193c344868700be))) (q (q (ReplayFast.packedGroup 6 0x33162488275198a40443278d1e998b124424182750342122424684710182067c343868b11e60a2c1488c9b034a2d3464ec5d716aa33ea5a6c68b0d922d3264dcc890102016c8578fcf1a7d322615e82c719f523ce02d806b1a3233dc2eb8fe484eb09d416ec0cf01a2034c16e4729890612346be42dd8d121a1466242758d121a1c16e82c1068609d420c8f15091223cc64d87291b1e1a14343847719123dca394c6890d0e122422283ab1e2a35c40408d091a7a086401d805b0e51326e479868504ea122416e868708fa11d464d8c890e3b1a243438489088a0eac1d0802d00521a148208593088212b416080812082016c6878d75043200ec03886d30fca1aec38e801b1f0a03b4077830718fa32740a681751ab5326e344868709121a148208593088212b46c548f38d121a1482082750912164c2cc859709fe1a1c22283ab074211042238f1505ba0b040ee808100b602b437386eb0fca1f5436f87770ec633446b8803b1a7a128462e8297011d09d616e81dd2082016c344868504ea11c42cb859309fe16646bc88f31af61b042848c9b1b0a03bc0b181390df61f943868d89210a361c23b8d831dbe080c6664d8999360b048568d0a91e70b7413a8d79068611cc21086890d0a410423885930b2e0d8c82086890d0a1a34343868b1b1e14241ce820d1dbe23cc7ed81631b11363e1b186890d0a1a348078d7c9af31a24342904108e2164c2cc81dd00b611e423a8d831dbe16946668d8502d6294e03a861594a6080a13ac2dd05820774040904100b61a2434280ad0dd21bac3f387d50e0e1cac37e82751af218546bd86c1091a326c2cb80ef09fe142409c81631b0935e613a82dd058202040ee805b015a1bac3ea86fd1af2327c842902a993f1a2434290411af2165c27f805b1b02327c28480ef0272058c6c7502b8d121a148208d790b2e13fc16e82c10102077402d80ad0dd61f5437e868719163e9c30d8c9ea01f3b7c1ce4fdb8ba6327264fcd810d82327a7d3c1dd010242926bcc48d09223602674c36104e109d616e82c10102077402d80ad0dd21f9c383872b04ea185437387e50da60d0c8458271052a34fa30ac34305820774040905e84eb1a14343861504ea361c2488c8985a6188230ac2dd058202040ee805b015a1ba43f3872b06863e9c6858d3f043209c4149861519d1108e2cc84a484eb0b74160808103ba016c05686eb0faa1d8c37487e70e561c1c37387e50eee1b4c1a190410d121a142118d7919120f74223841f089613fc83282750b2e0a4405a84910136318a7d3c2dd058202040ee805b015a1bac3ea87630dd21f9c39587070dce1f943bb8343084635e4820805b0d121a1464483dd083e13fc13b85970432124468b4d79a082016c34486852162120c2488d8a9913016c344868507ba40dc25042dd83ba020434486870d160b7420c8f15091211042228447005e0eac6448ce7210e0a341488d791ee634f46b88477007631747ed90b29af311f423a8d7920fa3ef401d9017011d339e344868709121a148208593088210646248475095a34a2644c6890d0a4104244859709fe1a1c22283ab074200a478a836300b63224808908720aa02b437386eb0fca1f5436987631f7a33446738d0899a3016c1ee4c898d12122434384450742106402d8c491a261d8c3ea86eb015a0ad484b8fa685bb077482086890d0a41446688c8908fa402c23b847b20de1b046c1901120e23b7c16e8309199a40cc69f4c8999a20b240ee80812082016c3448685015a1b9c37587e50faa1ddc3b186fd19124044693900f1a4a1b042468c8d0b2e03bc27f85090272058c695500fa022016c3448685074e344c2418d291a32189c252903707b9344e820805b0d121a148584c8999a2403c84f81dd0592020402d80ad0dd61f5437e8c891917410402d86890d0a3424360848d1916165c07784ff0a1204e40b18d1299130b2402d80ad0dd61f5437e86e70fca1ccc1b190410d121a14343868b211202e4060859709fe339c36085091a8e322439cc7390519322637587d50e421b9c3f286d300b6084c10f82490612413c6444d4780b640ac6a38c9102c604f2673c6eb0faa1c8437387e50e661b4c164904100b61a1c3458d3d21660a44146802b0426087c1248ce7060e0c2481a8c9902ae0532859c2c905b5422682086910d121a14346868f0d0e1a2c145828f0522009c10f82b3216612342cb85930186422428480dd0b6542ce37387e50e660b2416d8d3ca13f0b2404081dd00b602b437587d50e421d8c37387e50da64104343868b07b642bc6858345049609341098019000e0c1c184828f07ca01b464d80b909fe427a857c08100b602b437587d50ec641043448685074e42bc66a80c12163165c27f83dc99ab1b9c3f286d300b61a1c345828f043e413c66a50af874e016c05686eb0faa1d8c82086890d0a1a1c34585d707ca13fc2cb80c1051e084c7c750a180b64282807c2c90102077402d80ad0dd61f543b190410d121a146938cf7201e3494360848d215e3232807d04100b61a2434283a70bae0f947cc84ff1a52120c2cb4cd1a0a20d8c82086890ca6191c34286870d1634bc6c390111a2e42c4805847308421b046c58333193e3b7c077830919a22bfc0d1900ea16334bc8088d1706c641540ee80812082016c3448685015a1b9c37587e50faa) (ReplayFast.packedGroup 6 0x16c13a83411936108c0ee80ad0dd21f9c38386e70fca1b4c0cf8cc48c9f34ac64d8345068209d482086890d0a32446a381dd03b6193a6a3c34520aa020402d80ad0dce1f943998c9b1a8e35b631382e29a8f0d1482a808100b602b437387e50da60d0464d8d2f9ee601c4040805b015a1ba43f3876d04ea00cc0048035084a337463184470522027a211c6890d0e06846b38d1f0c4e3c542114d2b99360d141a08275091a3242674c29119bb020402d8f7c998b40946624c919922360264dc345068209d4040805b1a6a34f46a58c9b03ba0b2480880ad19f61bac3ea86fd091a325e82086890d0a165c28b84ff0a12351a5e3c4912109193e7fa8c96868b12446b8434184ea1a243428687068a0d043278f6f192223cc67d85d70dff2f1c5e14341868a09d437f901119360d040ee8c9103410d061a286ff202241b413a8c9b0682020402d86890d0e02b437386e90fca1f9c3bb876d19ba068468f86271992128c8358d6899bb0d1437f901120da020402d80ad0dd21f9c38386e70fca1ddc369827519360d048208cdd0686331266ec6890d0a34bc31384a50b32164a37fc345068209d4040805b20aa1bfc05681dd0342324469a46ffa0821a2434286eb0faa1d8c05086fe9923189c4794bc98102016c81780ad0dd61f543b186e90fce1c1c37387e50da609ac13a90410d121a2c80e887b035a03a400b800501de0f74037908d19210d166b8834184ea1a243438345202212443278c9b068207740d08d1f0912189c211cd690bc22f221a0c275068a4044248864f20da020402d80ad0dce1ba437587e50fce1f5436987070ec6108c1a08cc584ea020402d8cc499371a2434286870d1640746a58b41168a32263038b4288471a2434286871a3234bc3138bcd1792184c7cc84891a4d0d1613a849119120d140ee81a111e6189c2118d3491e71a243428687179a2f243098bc48847016c67d8ce90bae24ea1a2c491001a124464488f304d6020402d80ad07b6326c6818d1709120d0c21183451699326e040805b015a1ba43f387070dce1f943698275033e1bc403885d7000a068481281ac991341546448f6e91e71a3c34380c10d16067c249849111e60a2c147821f05660a44017808100b602b437386eb0fca1f5436987770ec633746958c9b1ffa361a695c6890d0e110c22384590946189c7de48f387b623cc6974cdd99f633746a58215214133a6820868501821a2c1c783071fce33ea646c4ff00b6349428b8509191a34ac0778163027133261d39062998b06b4002807097e32fc40564c9f857e3e1264ec68908e21a1482085930d0e402c6bc8d7c88431a2434290410b2e13fc02d8421193d06ae10c8ce9035530463b0872f8fce1db237fc05b08411bc602d80ad0dce1f943698071000e3e3a21dc053013110861ed83dd07c60e841d38cd1068a361a13ac2dd0d0a1a1c662842104ea0b44312864e84eb1084808843b198a09d434486871ace34d478a908520b23fdc37844218842412c2108603087609d434486871ace362478a8ff68843331413a81a11ada108237dc1a10d0a0b5482086890d1a3b7c7e2442184ea331434486852082165c2c98cc90876166427f808100d61a1c6818d671ad634d464e86c91e2a1b048418edf1ef230440ea8d69192e347c378842101de086483386fb0dfe1f943e1870d0e5e07fc0d182769993331413a8cc9210a068423b864f1a6a0af43784cc984ea33240d08477001a362682a86f09b0b02b47ea8138999333143428687199209d4662843b0d121a1c6b68d670de23c542398d689adb1a14343862185aa1882378c43b0d121a148208cc50b2e09d4040805b1ace1b042848c971ada076c0b1903e88771a243429041198a165c27f859304ea020402d843b0de242140d0864f08fa34d464e86c9057a07540b58d75815a1b9c37587e50faa1b4c3b1806f00120f72378c43b198a09d4040805b0de2068423e8ccd19121d8c3ea86eb015a075400686c98d121a1436446f1998a10ec6ba86f108f21a2434290410b2609d43438f8905aa35ac6b48d79895a11026bac6850d0e332615a8620993b35ac2d28d6c8de310ec3448685208233142cb84ff0102016c3788b55815a1b9c37587e50faa1b4c3b1904707b91bc613a86890d0a07547c482d50d9335ac76f8cc888771a243429041198a164c2cc859709fe09d4040805b08ea10ec80890850342193c68f8d350586189c252877b0efa1f543a887630de20f8c05681a516a910ee23a86890d0a410466285930b32165c27f82750102016c6b881a119121b240d280ad084610ea364cc9d0d9135c634286870c35344e191838e999b11f41ed86890d0a41042cb84ff00b633341d083a719a20d141f14cd18d121a1c2224ccd88fa344a364c47d0d920f8c77284a4887711f41ed86890d0e1b9c37587e50faa1ddc3b184a107ba0f8c22383a108760d125a9c6850d0e1a2c5a986091699331613a848d092233140068d66998b09d42488483198a00346b54cc584ea12440d084890d0e1a2c6628ccd0c9e35a469a85e10c4e0d045a84ccd8922120c13a81a1198a0b0c244848d08e202040cf805b0d0a1a1c3458ccd0bc2108c05681a5169a2d4c3048b50999b410402d8d3f068a3fa2211c6eb0faa1d8c37387e50eee016c3448685074e3e641ee85d709fe33ec2c686270845)) (q (ReplayFast.packedGroup 6 0x32a46588cb7194216ac1ee8cb50ebe3b8c1a2428d8d0e1a2478a80a120821a2c16e828d19610b76343868920821a2c14682dc868b189c25142dd8142410402d86890d0a32a47808cb701a211f405686eb0faa1d8c2448cd1074242c213ac48b2109084e343868900663c54050904100b61a1410980a3015212242cb8cd1090213fc1d083ab1f1a32bc658803b04ea01c2109d0a90d0e1a240198f1508320284820868b0426108c6588d0901a23e340de80f30ba5084e01986870d1241043458213051b06f40168efc842742a410984190142016c65b8ca9194a3ba423e80d10de224ec008824a84271a1c342848b0c3500ce1a286bd06ce0d1482090551f5202848208cb705ba32a46598cb1194a021423d803303be1b04642403381a20284363805b0d0e1a2c05686e70dd61f943ea86d30e661c840198c8506122fc4124860504260a32019c0d10d0e1a2c019802b0e7100ce03480a100b61b2481a806d194600cc01d821f00620ea465746c9a08201a402d8157029a0c1c7b8824886cf0d141b386bda022227416e4367868a415444e83db201602843448685196e32a46598ca50bae1af40ec8ca11dbe32d45a6862706ce2fd235ec5d7010a02847c38ca88ba7326463c830902b61c02240d0410d12191c342865103be076464385970b2610a62d4851a868340bc82c8d1885bb02847c542d78106086a13ac3dd03433ee436940a185ba0684050800c8357016c84a40a181420684343868508e218820d0c6890d0a1a340d0900f0355068635e81a1014211c41a0827520821a2432986470d1635ac84283431a1e0b5c7ed85d306120ccc57e42d7814211c4842834108f21c746c141a183421af40d5428b86720caa0d5c0a106821a243438d8b08fa11ec64e8f151b05068605081a11a3e06ac624841920a106ae67390aa834311c484140a18142003434280a105aa3472050c1ab068209d4040904100b61a2434384810516404482c80ad0dd21f9c383872b0eda0b5c36480a10dfa35ac0d08d671e2a35a42f0906308520064223827305220a5c62d86ff81be027237ec72920b2120404086890d0e1a2c1a18b41035a1bf400a80ed01de09c414882970526317437f90790bc21b046bd40a18d920b5c1a084810102016c0d5828b2022416405686e90fce1db437387e50dbe09d43448687014235ac0d08cc91ad23bc423f909b18b5028636482d706821204040805b03560a2c8089059015a1bac3ea87630dd21f9c395870704ea410434486850d0e1a2c1a18b41168a06b400b801501da09c4148829705261bf424186ff0c2602841f246ff9906318c67980550df51bf6342868b0d122d143438b411912362a364c28b20220d0469486bd8d121a14210c68d201d0b5e1a084810102016c0d5828b2022416405686e90fce1cac38386850d0e0b4c21086bd05ae35aa35ec2d3068209d40408343035a0054076827105220a5c149909118fa3184676908500aa02d404b442185a6404434286871a520b5e242862485170d0424081ab04ea020402d86890d0e0a2c82a80ad0dce1ba437587e50fce1f5436987330e0e1cac3b6872108420b5c35e8d6b1ace068478a8d6920c60e941f78d648d7b09d41a0872920aa120404086890d0e1a2c1a18b41035a0054138829718ba1b2435e8d168d930d04240808104ea0d0c0d6800501d21a2c344887b0d0a2d14820805b1f0a3f3403683071686055c0a6907a85af10841a084810102016c1459055015a1bac3ea86fd191610841a084810102016c1459055015a1b9c3f28733035609d434486850d0e1bfc16b86c9167e2d0c5e5860517992d0e30482e2967f06ac040805b015a1b9c3f286d31a5d0b5e210828b0682410434682d71a4a1ca4034908f01851bfe34486850d0e34a46c586c91fa623ca364c0ad0dce1f9439986870d163e3c109873888430d04240808100b60a2c82a80ad0dd61f5439086e90fce1cac38386e70fca1b4c0d582750d92108437f83431a0641340d046ff84ea020434486850d0e1a2c5a08b45035a2cfc00a80ed0c2609c46418fbd05220a5c02b8c630df7037c04b428d851a0a44170442186820a2c240808100b6415405686eb0faa1d8c2108d1719ee33340608cd488430d04145848120aa1bec13a86890d0a1a1c21085d70dfe23ca210c08100b602b437587d50dfa1d8c21046fb84ea0d0414584830d931a2434286871a1e362c2eb86ff178912060ee81d50d910a2e1458481205e06ac1a0868d1ad6077466e829319da193e131839885170a2c240c4851ae10a2e0d583410d0e1a2c6878d291ad60b14167828b03ba33a20d5c1ab001a06ac1b183411a86180c37d41ab8682350c13a808100b634d40ee81ab1a960b2405686e90dd61f9c3ea87070e561db437e864f1a7a108c240901120ee3462240c4811a6a077464b8cfa8c9f34d40ee808100b606ac6a582c9015a1bac3ea876306822d0c808864e9687352c6a18483199906ae1a08d43090a42141a08d43090a34d40ee82750102016c8548cfb015a1ba43f387070e56420c68c901d0355193e5e48d1886830d04239847508ee3dcc343868508e2186a211c6890d0e3faa1a0c345001a0d141a082750102410402d86890d0a1a2c64d8d2b0c9e4044836842303ba02b437587d50dfa32443138b43068632342cb4c91868a193c808906d0102) (q (ReplayFast.packedGroup 6 0x138408c4bc787520fb25e2c30704350e4e1c9869e97873bfc1224b53807201c257ec0d115f92d467ca86db20712d3e1d183de969b07bc5a2c0f102992d0e2fd869e913b020c44e4b418f22154259fc6c520710ebe0418293042e22721d6c3af075a196a57ec62708ee128a529c0d1056e00e4149821704e623cc3964a39872a1a7a51ac7a30b3928c61ab81168dd7013c375433182ae40e2194c3290c9a0cc249dcff307bd23ce362807080eb016c03a426d80be09b237ec05b0df9227615b8fc69103017c7c7487b80be2fc243ac0d9068906ae15c81aa8fdb018449d47e9810640523f3c0d309411f9615d82e28fbb021483147d5810a33223e9c2c51f4d1f3e076901e8f9701fc80c47c383ae419a3dfc1d720651ee603f90988f6f1a2c790407180b601c2039c05b00e501be02d806e8493017c124408f80fe023a139c08304e506a604081a8835b02040d643e180c20f821efc06107bd022e03f808a884f021421343dd80c20f721f2c06107c90f8e03083e2849f017c127424d80be093209fc05d027d04e602e81388277017409d413d80ba04f209bc05d026d10960428424811b01fc04644518932114213bc08304ed10ae042842a884305ec21047b58fba1f4a3d5c7dd0f691e263ee87888f4b1f743d547738fd21dca00dc7d500351e363ea878c8e331f5438c46f78faa1bda3b5c7e520b51aee3f286ba8ea71f943b547478ea61d1a3d1c7a50f451e663d287988f0b1e943c247758f4a1dd23d8c7cb0f7d1eb63e587b68f371f2c3d6463b8fda18ea3c7c7ed0f711df63f687b08ea31d443be475d8ea21d7238dc79b0e351d5e3e1878e8e271f0c38946bf8fce1afa38bc7e70ead1b0e3f387168c771f3c31d401b8d86006a35fc6bf00351aee35d801a80db033c02d806c8ee30d0c0ee82c106d51db602f8c9e834f07540d347638b523c5a3afc0551e3117d634385f484ab019c12a46b38d0a1aca1a8c68b06a113de32e84f68bf31a1c2fc45618d1215820a6c0650299054e032815282ab01940aa415180ca05420a7c065029d13f632e84fc89f3197427c44f58cba13d227dc65d09f517de34385f68be71a1c2f943538d160d4a1a7c68b069d1d3e0ba8cbe8e9b019c7614033806630f239cc03318691cd60198c308e6300cc610472b80663062394c03318111c960198c048e4300cc606471d8d6a1a7a383c2d51ddd1c1603281e302f60532036d01b00d91c060f1806502e23eba0d3c08101da06fc0d346fd8b36294a37cc5c100611bae06e8099012e1bac10846f18bfe0ab2377c2bb01aa0b6a376cfd90e551bae35c8ed08dd30a447d846e78bfe1192364c5ab1df101d606880748d8f1cd416d46c183ce16a410843ed80d20fb235ec5930b2a13342b0468d8bfa0aba2e9c79b0e9d153e34b839884271b1c34486850d0e153c10986850d0e068c5048d6f1409084e343868b0425153e5e588f30c122f0a240c7510ee1108e3f2870484db3e141368f7e815b21d405642d980fe032c14f803f01150a360198c24815b00cc056828d181a096c655428d815a00cc14680ad0d1a0b6412d839885b31c940569011178e0b62210c06703c60c640a642d98066308461a86890d0a310476f82d886cf078c061428d9852096c6a64271997609da056c0ad195600cc1338c0c815b02b46a6803304ce30a2056c0810d121a140ee90a904e21c9476f828d1a1634fc6c38d8300be11dc06c8627015a1b9c3f29056851b09c4392868d0d121a1476f90a903ba02041cc828d08f60d9c13380331832338461c805f015a189c7bd43678066099c61042d980661a1c3458c1d18720d0c2f08880851b1a243428edf006631046a58d8b01c2098423980d905b20a346318291169d0b6667980cb053e0a366b18d168497017c125427184e20b3c69c4271a09242a40ee808100661a24342868f051a30d46858d2700be08641a1872504e23b7c24082ad04c2355a138cd271a7e00cc61a86910d121a14347868b055e317c14b80cb04e21cac3f386e9015a3b7c6c1846b08ea28c46bd844f05b10a36344868508420a321a0c6ed01590a36347828d068233dc1a1872506ce1204156826119fd0d9e67d8cf71a1e1a44347868b055e11ac627844b052e28c21a0c28d21520774040868f00be1c941a08367068608642408291055a108c13882610e621e6c3778d5b08e630b2240c04701c21a44347809b081a1192211c68f055a0984699436789221a24342859709fe42a40ee80811a3234a406c83668683124434486850b2e13fc2c9859900be42a4348868f0d0e1a2c157846b08460d0c1a08d4318c20a5c51c8a35083e28c21a0c05f03ba0204239848118aa03640568fa70dd6311c3ea83410a9d1206239805f03ba0204066844b2041108e24886890d0a165c27f90a903ba020468c8c511a52032c1b3c473015a429c3758d250faa0d061d39026851b42a40ee80810066306461c8c1d1842017c06c84730686086405686e90dda1f9c3e1872b0e9a09c414882970526300460a8051051a0b7606e8096851b077401986910d121a1434684910b26165c82285b30612143460442758a9216ca109cb5316a102863e186f88067354c0508033113a32b2019c0a12082016c34486850d0e00cc78a821320220d0413a828d014602a40ec84890b2e164c6688441090213fc1d084471f1a) (ReplayFast.packedGroup 6 0x422e10a8248a11318242ec50878cca1a02842c84906be2082841c21911011b2e15f86ca91071fac7d6473180c61cc2426c3571105208e411835f109941f633e907b8c761f5a83cc76520023c0c801800f027141de16290aca0eb218c838c35f106d30560e58c14a0df1984351506d886a17ca835c2152095419e1d384249f0f076c7c34a319462069a82fc67520bd22662b2869e908321044318237113141963f081f50f46167a60ac08d182a0462658c019000e32c2831c5b70b8d41663698fb907b932961d18ca49c1f410c16f4dab817602dc03480650b2a41642c94d9f80ce01940318d9f1b5605a47074d9f80ce018c0b1815d1b3d417e0348065098a146a82dc71707894166266851aa0af37140b08dac9c9305646d64e179c2e057c0b28e109c2f385c0ad8e488e47093c391813ea0ab007401385ff04891e763ce8f38a01f0ddc1ce47ff8ff60d5c3ff500ba016403a3cec7870f394146033806506fa0ca2827c1111aad413636c876520ea0f72825c2b911011fb63f6824aa093195432c822e8a1f07a42878181029d411e4e7852513cd411610a9041858e092a81fc3df0156092a81bc4a111e723cc3bd50338eb21dba689c2d11a25189605a80b30d621892817c45920570eac21e50278cee1aca812c2bd0196400a80fc55d037940760b8814ea037157c7704bab8aee2eaa80cc65b202b122c2f683b9087d2eae331866517551e5e3d88796a023404480a88b1022226fa80ac10b0226241a808c8db12e60434555500f8fee200408987faa017402c4098111103d402e086810b108d401e3ec87a90b8d3ff6345869e9fef198c33e4ff5898a3fce33c865a9eab18dc18247438b72171a319c6330f36172431786370cfe3d5418246338e861f7c18286330cfd33ee0f28d8a8f331e6431a863119f617923ccc7990aa13fbe31a84df0b993fae21a846c9a7316e469c85e49fd318142de85e49fcf014c04f4e6d9d0e3a442f08e969beb04347d74df19cda37d42248df09cdb112c2268e6c9fcb3b2c3524fdb8f0a138a7ecc41f1d813f5630186a49fa7180c3594fcf8a8613d27e6c33b02413f1e34e82ae9f8b15a429c8d0a9f7b16e42e44fb78a5a3ece25c84e49e9319cc7a44faf896e148c2724fa9806a01bc80b87b89f4f3e9409b422d845608b432d4fa38f261e7c2cf4f9b81060adc5174f8f88f20e9c1f28c1108553e362d485949f17017c10a86ba9f1311ec1d385d707c93e1e0778d829f0b07ac1a581b49ef719a43524f7983ce030a7b9c21f050d1fae3f587d69ee316e476b4f6f8972154a790c5cf1e333b5433f4f178b72173277dc44b0892377277cccc90bcd3bc63158eef8d9a1f7a774c3a708f2328e65183dc9dcb37940b18dca994f329c2a94caf81ca03746f143e388ea32bc1f14ee385720af47154edf8526404a768c0351d87112c0464d8f8b3212825e4c0431791362e16680c29b1303440374d8781a601ba37ac4e10dea01ba6c2c0eb01de373237ac6f50231317662e806e9b0701746c24d8180b200c26bec2170536404a6bdc5ff01260aba376c2b705b61bb48094d79856e085c14982729ae307a407c81549adf179c3fac36304d60d3a3ccc7990fea1e5c3d886070bca18bc3514d6b86e20bcc1a74d699d961a8a6b3ca9106ba28fa6b2c20d073d1e0e28f87829ac707d42cf4d5b8b6e17226abc4b70a3e13926a9c5b71f3535362b48cba9a9715a427a412b81e606d2092c12b003e04926a3c6070d49350e26382289a7f131c27a4d3d81be12ca69cc5c71a6b1e943de4d338aca131c27b4d2f8d7216ca695cce71e6134a63c087a90b8e18d42714d27896e1e042714d25898e13ea68fc6790659347626284f89a3314942cf4d1786760672687c07d0339342e26284f69a1319e40a3832c9a070a041aa4cfb8f6233de3f986a299e71e7c2ce4ced8e2e1de2674c7d90d01339e249859c99c30cec1cf4cdd850217d242ac281069d20ae415835f10a9335610f828888a7021403f845299a302140418cbe999b124430f4cc98fb61ef2229c49908a533163ed8680997f16e42f44cbb8d721a7a2aac4b90aa932de166834b1fdd32d606e80c29967159c2b04cb187be32be0d08070995b079c0729006995703440384ca9945e174c1b54ca580760f7c651c1a100dd32860238098993f15ec2b980c3004a06da64ec1e901f206d264dc55d1d8d30860458c2103fd32660ec806c992f0ce40aa4c91829a0554286819c8e3303cc0f081b4847f0334020844f011d046e37b8719003608fc08d46f98b861be2646c02d07d90ed62e2865a87670ed41d9865a99171da41ee4c8981060b047db427181060b041a18270990f12e42a84c859f460922641c48d07d931f60e081fc98f301940f780c298c700d42278c6180de317e80b808c98bb1b743a884a498b705d40904c5583e20532628c5fb0bf1313e7e58fb286cf01941b34c49818e00d40374c478586400a620c6b70d6530f62b6869e98731b140394c3586ea030a60cc1f3183130c629d84c5045130b62cd84a098530e8c1ee4c2581e20552383c1ef00ca1c1a610c6e10e1d30762488c0898330b5477d423f878208fa60ac6f70dc5303681c9061094130263588bcc980b113c0464c018da601c25fac59b03fd0aa6154869e8daf1b5c81c4bf18ed63eca5e6c2d50c452f2e34a839e9793))))) (q (q (q (ReplayFast.packedGroup 6 0x14a455c51bb8a62149446b512395e62b3c550841f224546e68d98350a36f124477b51b5816a163a8d9c2f905f600c28a0d14108d93cfe35b83771e7e0d4c8d8c2cf0d653d1620f84bd1d923d142a84f3b869e3cec32d4f9f82323e7c0ff51af8c0e41ba8d6c41f0f3133ce6798ec0a12f425c7a84d6f8b7a184c6b78f7aa1a7131486951ab8cc246a63048f2ea34f0dc4179833321b20cdc0a751a5896a13d28d1cef11f5946863048628a33f1494368519d85e60e1c1a7519b8756110a3cac6690c1235a23c4c7890f29462e8c59157a2ae25da8b8d171144146661b0897c9e470d547918350a32f195c1a751959daa19f28c9c35d129d447e3de87ab0bb53d5e88f8f5685130a248c8c375069d3cae7958f509e333c643a1518f833e0d528bfd15d1f2645fa7edcfdb0f5d25661af8958a31b0d7c4ad518b86ba46261af895ca30f0d845145185822213928c1c35d12c546061ae8954a2ff184c33486a2a2fb0ba483e517b878634a28bcc02b051145de08688e4a2eb285c1b0896a89d313a43d7517386c225928b8c36112e945be1b089728efb1df43eb516d8b6e198c76b516b85d219c431d51698cc629d28b3c52b15a9459629788daa2c7198c33f516186be2ad28afc5210a562e728aec5bd0c2617928adc35d12a125661ae8958a2b30bcc1b88350a2af0d84511515580a202628a9c0df013113a63c284e8a2a30d7c4e3514f86be26fa8a6c35f13592e9e5e8851f174d452e1e18f26a2930ec4243843ea28f14844e64845869e07ac0db481b908a0d7c1ab881a908b20541ad8844a1bf437c42d51458d0a19d432d514380fa04828a0c44508fe11ba873c0310242439a89fc59f1e533ca433e4cc58cc2331289ec335065144ee3de87a50e8544e60798120a26f15b41e8822909f6151c0904cf38f2633ca5ddc613177544d61748304a26704447f15123a2462bda898c35b12dd44665539119155d434633190d11fd144be88d87db8fb61fc2896c6091ed544ae196912983d2449e07c81b68c7318e4272512586be281a88cd1191569448e567879915f544863ec8682a23f0d8c0cf8350a23b0d7c4fb511b8cd2182435151198f322ac288bc35f139144561af89faa2270d7c4e94b9386be28225c5cb8b1725444671d86271c6d2e2e3048b8aa21f0d7c4e14b8d8c0e184c5c6510d8226044445d510b8c0e184c575510980620bec268865aa20f34a43ec509381b2424a882c10d1fc5440e29584e8a20343240cd50ff9e521a0a87ec6051721417e7a8867d0cca2b12545d05f151543ee3d887f30d491f6e3ed8faca1f3282c0898b96a1ef18247bd4d359a6a172287aca8d06b625e2879c0f3025143c62928900a1df0d5c45350ed86760e62875d0b506be0d5c4ce50b5950a0d6c4b850b1a122426e1ab835f132d42464b5835b14fd42261b1839ca0bf0d7c1ab89a2a09b19843338a7aa06f14ac28f8ac295172a2c1ad8976a04b14ac29688e2a03b034c81b4c2181923082648c1f1192132260ee8c8884e3077413846fd81a61bf27fac66921113fae069904c8dd71a3c3754fcf80fe40926b6c0d91ad90f8e06983e2993f07b464f4c8d891e32327c6c47710e906ae06881aa9ecf17f48584f01807e42423ccc6070f3136262b38fea9a2719747fa4c05819a301266cc1e71f19318e0668c628fd30b043f447e581aa1f923eec47b0fb91f5623c87d48f9f05943e74bc58ad23f3a3dcc47321691ce60f68d888e6b07b485047319f8a417a395c03d21351ca60f1901c8e4307bc689450f81f2143a151c0c70f7100a634580270d0e02e41478025016e3d9c780806500c61ca439080ef00d21cd401486890176111439c84790e62019c39582b90d0a165c27f81db015a0a8c66c8bc5071d409e35b9026a03f07b480f4c9b83da326a79dc5ef1e7543a6220843f098e439e1d584faa1cb175c3f650e389220b3c061482b8bae20aa870c4990b39437e1af88308d9f435c3678ec8a1bb19343db50db8cfe198c41550d985e60caa86bc1111f5d435633586a2a1a714ec27a502786fa409a6bacd750006004c6514c418cea3102868ccc90d01433e0af9076a19b196419750cb87460f82864c153184a0672863c2930ddd32c624582cf0be2187a3f6ccb10fd9431624881f30d62164a861c35f06c2289a860c56909ed42fe33786650cd62fda85ec93511fa0f0c48647cb806a1f2a7b2c5111ec9407e080901e858b085416282489943036c65050bb809203c40b98122a173253c4ac83c312a142de0f6812a8da3198436850b5874a112421250b386aa0e3a6c4c4890abe164a193c0371b110c8603283270642089c32d83b90061187610e82548c37186c060861ca1630a041565029a05206b2676c44f0082033423a83a319da30a43b090010e2e1dec1e2852d094133b62278041019a148c29383c519da128208dc04302352e0629185270a522e02803ccbb0421223e33185b7200e19fa444c88f11121494443488f8a561484447507b8b6e41ec33f50418bae4102857c56d09f542ae2b5871d8d0a1c72854c4b909c51b4636886a2a14f1c7c12450a58a9a163a850c55f036d3e6e8098fbb1f35417e05d80b71a66417c2c9509f8ace11aa84dc1cb0192023260ac03d0192305284cc56d098a13ea84bceef0c51425618487bea1230a7c047508f8fbe1a0a846c30710f5) (ReplayFast.packedGroup 6 0x151c405869f026641542ff88411ca1200633b88791136227c41180bb015e01a40338065110a12cc24c8eb31d26398c18485d71d4e1ab475e450ba0ea142c33a8679100220341af8828901b142c33c8675100219d405d80b70a76164c69f83bd111e0d7c4124801904602ec05b886710a6200429e85931a7e0ef4447884e9003210c3fd8ed90fae3b2c88d885e8a17197c411806500c6009400e850b1002218c423852b101a1fec0938e1903ea494a406c8470cbe01940318025003a2032400c50b0cbe208c0328063004a007483890651002222c401880da4a607d40948194900313fc32f806500c6009400e925b101a066c093880124ba14ac71c8dc51cca044c900480d8cea0cec400880d0a561b443048806a4b7197c0328063004a00740fa925d0252496c0cc525da4a6200292dc1f50cbe494c19d8800a4a714ac89f5065904641c4285865f00ca018c012801d02ae14c4093868120ca3862913c33b0335480606781d703fa1c443628fd700de001409c5079825206627c5ceef0cfd300601c8f8b18013fae3d487bb1ab63f468fb823104d60ab2693cd270fb13e1e66e8281232d33762fe8cdc912f13fc444888d0a3e225a780c4751fd51bae34c86ea9adb0af46b64b1782b22c5a6c4c0cb1e0135962fd8d889a7f159469f472981e21ca2651c05d1fa109be35c8d6484db09bc136446980ba41e2233c4690d3a119a49dc5d71276410258bc1d724812c2e0af8feb1e061f0c00b800519452bfe0408f868097012c3d048e795fe239c9134aff95fe0d6c4c648e790e615ec473820f24a52c1613c835291cf2c742bb8b050ae62c2c25e857b0afa2c5c35a8873041e08341c880c311ce263492c8ec915fe1f640d19200a4b31acc16791b106a603fc0db52578462173a92ac20f07012c5e92a8675160a2c7410688e70a52263458b864d0ae62c2c25e8ff70fb21e4c2a9835b033e0d4457f5255931a0ddc1ad8afea4a71ad41cc838187020dfc0615251841e0e72927c07d028e15040cc524d9c7237140ad8e648fd71fac7a84333865a095c199524b8c96193408150bf81b6026a7f9c6570c920cb274dc251045d3a067e086d49c93015c0934e178286040a5d7d0bf175d36d670b8db51c92368273fce9d1d420a5c7044e0183e60d426fec6891fe537e66fc8e9b1c020a6c7404df99bf20a4c14f8dfc9bf337e414b8e7e9fe748cc7f95249890616527f9c4cd1fe5491e0f4814e980b0104602524583d203e40a648f591ea0d5c4715243875600c2725c35906ae28a270cce4b1c3236940af8e14a48303ac09c4e4b9b6e36c40b28e4a9b6f05640ad8db6968f0d5c5a3523f876e10f2197c32f065607bc0a74b198d4e3d3c58c5221816248828e2d1c50ac148f621884649c7b47642b04dc99b9238f291dc32f247303f432d52379d423a0c1498e9ca4670bd4919523583e2066a919c2f70061138e31884e29eb319e47ac4e698cb20caa58cc66916313726734815b1b9135d60308d74a46303d407b865a960f1984583522f83ce1652138c21904e12ebe3318baea38f19fc7d691c6986b1f6c837491386e630d2481c9030a4214bc489522d8c0e3cba912d2251a8d242e48585210a5e246a5b5c5291219240e481852916d52dce5cb89430a462ed2521ca430a4214bc4604a43948614a445f490b96e614a44854a4f9496293c29188caa457315428d4bb78cc219945db4b238cc2199c59152298b721792913c6b9201d48963fa91f69e6f12dc79b4b078cd619b458352238e5e1de2653c66b097a329c3515221816a165a13ac4ad04e946c61c491b1069d2e7649285291739487e2928531122d48762928b6ea34b0ef48d2521b879e13ea90cc7db235d0a563038294a42f12e47abc7d90fae1e4c7658f570aa548562a6858ca11f423c2e44cc59ff233143f852138a4a14ac52152118a76342a907c465241b10642a847b585d219b43da4f938c0e47747c985e6a417036437652098676481e35b83988f231e447b7508f8f36423a14ac2950f8e1ea43dd8fbd053247da89dd13b23ed3b5676a86829f370adc7cd517d8cce45f2902c67d1dab3b547de49158a5e148448a4b4196821e9a901cfe50f8948063c98552a3ff11ec8fec76f084947ee2ea8fbca3f316dc3e84fa38a4e3e8c7604d35833e154a14ac5b90c560a5414e8d3523ed43ee87d91f78b72179a7f8c6131fe147d63028aee87cf0f9c1dd4789826619cc25e8f4b0f1214128f9c4890b1d4276253909c8f2f1e5c2f244d7805e135a1d9c3b307d947c628d848d0b2547be02781269e771a2c79d51ed816a16528f5c0c1059e479a8f4c4910b1d479e620858e8f3b1e742ce4f6988323da2267c4cf07d20eea8f2c47f0881478e30391a2a3c31064232511988320ef42324aa795262a9c557841f22311f363d187cca3bf107c7f451dd8c0e19b435151db89323cb28ecc489087d475e3f08a35893228d28d0d1a11dde3fda8eac7df0f5a176a86ec1111f6d3cfe86e8f3ea3a741742cf51d1842e006c3969012a39f0cdc68451cd8c0641ba8e5c2e90619472624c86070c513be677c867e97072e0c2988910a38f198c577504b8bae412a216c483085a11928e2c4890b29470e8d9834e9637198433386631635470625e8f38a37f16f430285e6a37b199c3328a6e9fb32b0454f8acd1fb22bc28ddd1bb11b2)) (q (ReplayFast.packedGroup 6 0x4a760f1869b0cba1a64010802b005e025c0aa92af09124a7420b52bd8676041428e807d033a08240cc81e30d264af41cc832305a2095463c802b07d6055295ec33b020a147403e819d041208340cc81e3104218f43228517091a165495e838105154b1e10a92c58572092a961c09305654b061318c22a57f3ee43aa4ee788ea3b9c41152bd8d36190c28b8f0d1ae23acc2b052bb88b20f6295cc45f08754ade28b8eb2a56b077c92052a181a63f7a410d2a110414ace32e8afb02262e6a958c65d140e27e44f189c7168226d294dcac30cba4a6a0cbc19504ce065a957d2a119592df65be8531121108de4718237126d4ab632e8ab3121e042c4e349278a5614bc49352ab938e04444bd52a98a5614bc49552a795ca044c4fc524f8672493a952c52b02262b4a951c65d137e14ac4f352a18c7a190c03280690a354a7e19d8198a53b11ac1ec529b96ee044c4eb49178a5e245a94cc1111285240632e88d7115a044c48047fd80861ff2443c65d139a2ae40898b6c904319744438821022621228fdd1fb1a8d3be62de86051df13fa61a68c9b1e7536c63028db11fd14a5e0798734876f0edc2ad8444a52b1adc1bb8398a52742dc65952919a5233a2947c8d906be22ba476c8d906ae23b204fc04f013d4a360708210a5171adc944c37d073138060f68e00a50f076c0ea8da8a50b480481a5283898a4a0633c81470a35226632e8689113149fe3328f2c9f3f03ac0eb8f9ea0670e942139033078d42fe02390be98b713146858c5b09e92d0625c85b90786171c20f8b40a4fb3f142b4853924f7015c27a52798c0e179a93bc5fd05020d4c1a7865701fe1cd42fc527589221882797c6090cd23cba939c2cf1ec52eb644689468a472eb449e8523171d39a63258e68a1cb11f48725271818e01c2937c1d901ae41ca936c56d09f924ee23e8215074624ea935c6b90739415e82b816b02be3992934c65d1a99499e0158120a4cb00d4045526381de04e2930d2310241316e078805718b5497e1168286a05712242af902aa4bb1224815525b8a9a06da923c3570475480682182daa3a71c4c10151cd8a0214ca87bc3a708f20f7a2a2cfc50ad215140ce819509ee0cdc0f890d781fa055251dca2506ae28ea842c1ed036942060f88152a0e30c8c18c8396a0cb085c14986eca0a325841ae897aa09f05646ec4fd181060adc1498f7c9e231d743724bf581ae2fd276cc0f9248d3af60248f10824f01240934eb3890e0ec41f6488180322202754c3ab23b13a9e23b859c9d4b017402f830e9d331a541564e81886a32ca73bc60f0d45397e07881509cb31e0486b4e57828e066a50ac35f1429394e01c8e0f81a2383c0384e5188e6128a662c525198938ae33186130d452916244843c918b2914462852b117d389e5258a570a5a232a522c5310a5e2912527ca43149d37de6fb89ee8f2b182431587950f89225644a8ecc9bef27a489789ec9b7f3c649148db1889218a269ec56d08dd349e102837b072d31863d687f2913f181c3cd489ba39a337244bc88d112b0d8c1cc489389a2146a448c95706ba25c2446d0f70baa356a3cdc5b90f361ec47e885c891170164921488988ae34f2442c5211a4e3d4243cc7a90f02173c18184e68e7b036416f84a30ea21cf2436c03701da06fc06781a91d0201ba435c4750a0230a2426c2cb0185208e23c83a707b9203607681d50351202e2268c608fff03e439a46f5806e1bd23fec3a309c20f123fcc5f1210102e606f847f08ae0264011843c816f421441187fd101621ac09980b7109a203409a80670d6e1ffc1bb86b301723a541848ea8817302ec05c82630c3e3d9c1ae87f890171494293880a90d72134057806700ca018c00e8db11cb239941318e531cbe00e415c80d100e21b6c39d82db05220a7c04b8df6816f21343fe8823017602dc3fd88631d921f643eb87a90f0e163c79c8635096e211c69f83bd0b8e213a426c54b10d61594204884c90d702ec05b858e909b131c012801d024213ea3fec0b70176163c406882300521adc43588430ffa21e42938ec90fb21f843c087a3209e21b432e8565109a1a7a435c33520a120de07584c10a09142e20c85f2826b02ec28580b7026a165221fc5f1087d04d635b86af0cbe04d428588370d021f843d191d310452136426883f86ba20fa426c5ff10d6438443b484183463d2a41bc8230a4a224c32580bb015e01a4031851d111208a441b84b3082d20de1de888f112120061af87f68ba3177c30f4507896e140a09ac8630a16208c4008895109a19dc44d8879108204d435586af0a0e175c442830906763aaa283c89b0cee21e4174865f111a12dc0338025003a20dc6ab81290efe38ac2e8863a826b142c400884d0cee21e44208157112a225c446865f104601a403380650a0e3a6472b813511163a3a420c895112e22340328025003a202c093854b0266044470a4507896e01a419d88371aae1dfc3c38507061221047524837822620da445c06900c6019c6df818d0322389c73b8113022a01b2442c33b111a0194012801d106e04a40898e10909b142c40648018a1622544008335067621e440581331016208c05b80af00ca009400e8837024208440fb810b1c1521061bb884c901b02ec05b85949003142c05d80b70b2a142c44a863d0c9600a403286770d6e21e440082290ada) (q (ReplayFast.packedGroup 6 0x1bf60b586fca63f033c0b5806e88d311a41ee531d81a64c5298cc06f00120f7a867d315219e033c98c4fa59f4a40e298dc22d051d433e9598dd303a607c40f981e71b96376c8678dcea633079c6e7531781a24c567278d90a5bf4b7c6ed531387ee378a988c15f049f093c6c852cb9b22376c15d80cf2596374494282930e9a3752987d0351ba14c3624783eca61707bc0aa52db8576375a391c473074a109a127c25b1bb100561a181ac801f077c02e8309001e400c10d8bed002a093a007c00f00221c8a787c62701b20ad416882cd1ba6375496d8dd10d963c3c97250938c4e424a983d30704054c262cc8202a47303ec91c4227988a310c23984751bc2377c1138eb2a60f055c0af9305829a372a981c2b705264a12980c02b05a24b7c12a52ffa5be1d3297ec0c51bc632bc07183f71b9e36446f2816b2071449e0f986b10be2449c2cb52fb9bb2095c6e8426184c2374297cc1d905761daa64bc0830582400a5a8cb5125ea325c97bc17b1bb14bd60c18dd896a306045a852f38572375a978c4850d6216942ca4b5182f24bc45a88de2a5e3051c977c4751c4f11cc6ef8eb31bc1325e0a38471188a310c0ce831d06262d446f1847525c12d460a38141028a2d440718c9696a3051c0a2806502ae0c1c2388c451886389c6c8819d06320c741898dd325c20294055847108fa379c06182cf1baa08645a88248a5db376418c8dd29b030eb46c052eb83e2053a974c0e1195e3644822c03925cd1d9e70585d70ece3e5482252e781a601c2972c29305bd4b8e18c8dd8a5c30ecc6ef43b789120eda96fc3151bb1420e0419082a5bb03e47c252dba5aa4b3a96cc5d708fa40045f683df25af006482052d581b24b4e16390e4a5a3157c78a52cf9b2209861308dd8a15b372c77290aca59b4ab46ec52bda57a375a965c2571bb14af615e80d921ca4aee6e992b384ba3762958c2d50d62465431052ada55a373c38280f91b9a0774957c3911bb54ab60ea8dcd06764912727c2671bb1389e0bf8dd89c17175c1d1847d07c937b645588af0a5622e252cc52f0a622dea2eed1630efa1772113c5110a2a089a2eec5b70bb929365338a590a5629326f4c16302d205ac705430b819e0c2a14dcde905360a4c6f64de99bd20a5c72748c5918a389a953d10d1221347e9198d1e917f22fc953895102222522953c10b021a285a45fc8bf1142044c45e4797897a1e5a720cefb1c8139169538e45089a378a953c44f08923782479c0d311e639427d4c0c71f514a960278128a537014c32e929aa547112472885e10ef21cbc213529d80ae04a294dc3ab257539462248e5098bb034c62e52998602300a8d3cd8308d2005c1ee51779166270408889748ab307b42ac81b8a21b44348bb897ca32b195c2f790b2a2a308c47b34fb781fe06d26ddc10d1eba3d347db4c97833a325c0ca45a189321682272c4b70a4213926cbc5432181365606c90648f2f107c3cb85509b2736546dd8d930526365a6ddc297053636ea893c5951b83158c2b04db9838207fa6cacd951b720a7c6e0507b823a050c29e81989ec746543a14f219a8209f48e14d41806206cc8dc4d0f8a82343a5c7c3c30e852d062458bcc958f2b1c5594b198cba2bdc94c8b96958f0f0c55043eb87d6146a553c55f1ded240606980d11a8104ee075813a914b1ea42e748978c063372443c1a11045208606c82da8fb70c0c8b645cb85aa079c7b144dd850235aa180c7db0cba2084443830102ce05a448092ad0a62137408589bd0aee27044e4912f1389137632e900b066a225a180c7db0cba404418088d509c22a9a180c7db06be197480888ab1172228c27084dd116616dc331867f20f61f6418087a90b95221e3ed865d2022221c26e8901158e044c45c88a50cce0ba483d88b2958f2404270865d20222a9e471888f11b924062978111021a25ea443c7db1042197480592ad110e0d7c46a815d0a62059c0b48aa9112e099c32e8a6d0c8a301c6079245072215dc1a88c27156a0d9453f48978d2619746638c2304be10040708cfd0732225c5564887a55a1974805869311560574298816702d226f44438cc71846097c20080e119fa0e644e088979aa230642eb8d60910f19744c1864504ce301c6079245072215dc1a88c2713920d944cb48218cba240494d852f1372042c55247db8a3a041419d807d0332067410492bd0fb62084349869904b21d341cc82ad05a231e494e825490431f6c19d81050a3a01f40cc869306460e623edc51d067601f40828821033a08241068693110e03041cc826906c60e041bc82310fb61384553852b22464a940898ad515ba225c56c4aa7a54e173c3d38ecb16324acc50747db8cba1f6c5c38b97171e22345cd47db8fb619744418b888fb72c6c32e87db22da2e423edc7db0d4d221e28e833b00fa0414410819d0332078c10480c309120cec03e82690d260e64082851d033a0824410819903c6030c34d863d0c86221c2bf85611ae203e48d38c9c910f01f428e92bd020a0cec0cc819d041a0824957841700b20ef4118882103c6030c3208699224e221c92781430b120e3c60c8f250be600c41e58aa71e4214ac89192a502262a5c56b8b41158d448e6fb89f09e43448c08992b0954f1974553915116363c841af92a2910f1974443929b0a564b264dc835f15494abe28e88211959) (ReplayFast.packedGroup 6 0x37842a687d4826f393c6c881311bae4c5c00a8dcb05a2376c0ef82cb1baa020c059813f01d2360c0ab86c11dc904c600a8dcb027e03a40158881026204dc6f3817f04aa0c1c10d81df2602376a09bc1ad04be364435692bd1bbd04c60d686ad1bbe04c49938de6826300546e5824f026204cc0d68493110203f46e680ff0d5a377c02e813f01d2009401590cf02fe124412a876b0682030c3698f03026e1ac433b8333065a374412d92e901cd093e12786ad1bbe00546e585011bca13fc0d68881027e03a401583e50686075c0ef8dcf1bb61c7c95e8de68e3f12443588cd88857122455343e581fa373401690cf010a000c6f0806f0912157c21e86dd0b1e111c3a88d8e8687328c1838254835b220407e8dcd0d5a377c00a8dcb00ba04fc01290cf1bc632b42418dcf0186075c0718d9102be06b427f85011bca16942c7855f1bc202143b586d3264906b63568ddf027e35d20bfc0fd1b9a00b40158083010a37546f0848b0be20a3c0d9844481fb05fc6f384911bae00546e592b31ba606b41848ddb060e03f40bf8de7033e492c8678c4518860094061802d003e00ac358862525620e3c8d9910926460d520d6cdd7035a376c0bf871e835b03f498b817f1bce4acc6e980151b96076c04086ad1bbe017409f80250056433c0d69023145e1f4c3b88ca90e5e174c27f8dd5067a124414780c30bbe17c46f083a70856153491086a106dd06b63568ddf002a372c01290cf08e211d40618de301c632bc6c890951b9d03f698b817f1bce4acc6e98015033e492c6e581db0d5a377c09f80e9005a433c06082d5059e376c6ea8309068603f43b881ad08f211d42a68de11bc6111430c85971ae61344626417fa566374c00a8dcb03b61ab46ef813f0bae11f40bf8dd7262e3f7c1848f1f1bb505fe44086ad1bbe11f49598dd30bae00546e581db0102017409f8a2f20e63e543b48fdf1bae05fc8208d910032001c1f281331f7d3f7e3568ddf08fa00546e581db027e02049598dd30bae21ea440c025219e22027ddc6b124413e9698b8dd6995300546e5808103b604fc02e8ca88ee300546e5808103b604fc02e8a2f0ba61dc278fc2cd1bae375498b90828d5b1ab4644c3f91bc51ab6016848d07da00546e58493263a14247278d911dca1ab405481df03b6376c6e68dd707e637747ef86dd0ea21fa42518447203639123f4c6270e3f30746f346ad805a12341f68509002a393c6c88ee5263a13fc6e580e90bdf3e9409c431786124aba13bd31720710986130807084e332ac130c007049103f63848bed04320c241244015802a03f46f382cf1baa375c16a8ddb1bb203e46e68343262e098c8328dd081fb375c07e8dd301f2373400a82d11bb60b2c6ea8343262e419497d417fa62e175c835826081fb4cac98b817f00be03e46e68081027e400c00a80c1005a03f496c8dde82ff005406080b301f2373409f802d004a028c0ee8ddb1832393c1688de71b22374c07e90e51bbd03f628b83ec802b00546f38025219e05fc06193111ba604fc07e8ddf018a069672790e51b2103f60bf802d07da03e407d8f1e802b0094867817f0186031400a8ddb2622374c02f80f91b9a020407e80fb027e00b46228c430d5a1fa42ef8c891bc209c496f865b0bde46546ea8307029608643b6871f17da3e0c397900304ee069418b427182fe433c07c80fb002a376c3f482710a324c8a644c5ed0be209c432d47e98d5a05fc00a86211bb51ab600a86b11bb50c5e2ef842b261a0e9c6ef42718d5a0c94859417fa5e600546ed817f1bb20c5c956417f88e24c446e9805f01f23734040813f145e400c7ca90010922379c0bf84871bbe175c96b847107bd05fe07c8dcd010204fc23893111ba6017c2488de7200640046f0848d1bbe175c1d383de802b05fc24892fd0e1605fc84680f91b9a07741b193111ba603f407d80e9005a00ac96f82711bc24cb49948efd1baa153400a4271805a05fc98c8ddf211a03e46e68081027e07749888dd300be03ec07e92df20e612045178fbb06c603a401583a704e24ca46ea821919120d843f4427180be433c6228c430bbe10ac2a6932f0cb617bc138532f8d5614642cb532d80be177c2f8827184e2375296fcc4518864b7c98cc51726194bf60bf908d01f237340ee93111ba6017c040813f06824bf423a84731bbe4adc6f052fd81f603f40bf86d901f237340ee8081027e4c446e9805f211a0d0401290cf08e2030c6228c4325fa4b7e6ef84791bc2187c31185ed0d56196a846c025219e031498e80c3090a378a0bfc025219e05fc440c0c5263a4b7c061417f9bce03e46e681dd2622374c02f8081027e4cac801900102fe13fc28b8ddf0bae22041f2417fa65600b46418ddf1bb24c446e985d700be03e46e68081027e077480186c520024234840815702fe4c646c8508da622374c2eb80f91b9a020409f81dd21194cae07d80f908fa11ec6ef8de11e3e3aca994c351051d4c469719310a64f097c95e8d90a62300ac12a52f3a63a4b7e2418de2827f00ac15a92f325be095209bd0cf026e04fc27f85010b2a37942d493111b9d4c966f18caf01c6373c6c8815f20714b7e9798dd705764b7a979d2f31ba54c8e358912709aa165a987c3911b9d4b6e3508dcf03ae0c1c062815f1bb20c546ed92db06de1d2c3628257261d4c8623b82c92005)))) (q (q (ReplayFast.packedGroup 6 0x378c098813f1bbe01a46eb92b31ba60ae47278d91262e433c1b38dd506de377401d834320a61b6c042873b1bc2121c06182cf1ada379a1b7c13f07e6377a1b3c1311bae4acc6e982b91c9e364498b805b0106400c7278d911bae4acc6e983331bc61b141a18ddd027e377c1f8825a868700ec9734333827e06b61fc8dde834b003c8678157029a0c4c6ec4131827e377c6448dd72566374c15c93171c9e364409881a50436376c09f8ddf00d211dc60c8de6834b04fc6ef8509262604fc7134131827e377c00790cf026204fc6ef800f219e2d4428b8154825f0c1c00790cf02ae04bc98241a182fa053a09bc5d7026d04fe09f8de31bae4acc6e982b91c9e364498b90e5026f04dc6f3413f87b6375c9598dd30572393c6c89317219e4b540d084751bce06946ea82cf018601946e581ad065a021409f432d80b61dac801905316aa1b4c5f68007207204cc12441a5a566374c7278d911bae4b546f381a52566374c10c808308ea393c6c88dd705724c5c02d800f219e0cb43b5900316aa1b4c5f684ff207209240ab8309029e372a196c4751c9e36446eb92b31ba60ae498b800f219e077c6e5832d04921c9c7e486d3195640e40048157029e13fc645432d83be372c18392cc86370a4416f4319856e4b9218bc5ff19750c562498e4511e60e9497386050da61d4c2134311847a1c6c36d42d78a2e372a169c2bd20050b2e23a81d702c214041658013234d0b2e0b082ca836b06d46e642cb83ae1404234422788ea2d3a0d0cddf1ba612446f392d5262904f61fe8de5091a019c02d90cf1bae06841f685171b963b9413b86c5044e04f40614227a63a0b4416582d31bb637546f381df01064c820d0c3a91bba00ec1d88de1091a4c7403888f30c4e379c16981a0827b0b5c28e800f219e375c6ec810102ae3b9418c814c8203095c6e886db0e76003c18a8ddb027a372c18c8421020207646e7413d8da60c546ed82571ba21b6c39d8fcb016a311462181df02020c1c18d8311027a13fc28092e082030314059810104aa1d341138dd5195e431c6e7431584ae374406283150e9a4c0c6ea42d7a5f60b0601c8261818a01c212dc2b9262e003c86786c517da40e413881571dca0c1c0a6424f9bba00ec3f488f31bc21b6c39d851d05724c5c75985170436376c3f482e28437372c0ef90ac83431b743a886d30ea611cc1f98ddd1df60e9443a84270ba2379a09bcdd71bb204dc6e7931704ce098c6c88dd10072103c6f2816b206a1b6c39d81a502d61bbc1b08c9882ff0764101413781ca4c5c242817f043637543698c590342374c16981368437393c6c88071007610146ee41a1801e3f243b683070e0a0c5c6e5417f9c9e36440728485219e0b3c939836700d2372c6ef840f1bca3b9428090390342208c09fccb11bc104de8678067109a096430f8dd51ba2177c6bc41318a2e053a080c05b0e9a18746ea8dd101060b0401c8fbe81fb17f415940159b9e36440808dd7002a057c05280a9001e433c03380691ba6377c3df909508f20c1c6ed8de120721ac436c8735071e1c4c6c28dcd067a4c1c2cc80fc8203373c6c88dd7002a11c486780c30202374c098813f25b6373c6c88015026d04fe6c8815f259504de2388622826311c46044101a12a069207ec6b1015211c42ca90c509fe153481487c2802b0b4c16a8dd3212a376a007cc45188600b43568ddf01fa373407f8101001e11c423e847908ea379c6f08de30abe111421e85ed0cb61aac2568738801f1ab46ef81311bce393c6c880151b9604fc02e8137001e22040bf8b55035b077c0d2cc1d1bb504c600786ad1bbe04c46e98881027e0692007c1370262374c3568ddf002a372c09f81ad1f4a086c6f385d7001e376c1668dd71baa3c3c3658de30e4e1da47c48e0b1bc216446ee421b826e04c46e980151b9604fc07482d5059e376c6ea81df06120b5a0d6c1370262374c07e8dcd002a372c09f80e90abe37840428fa5035a379c16a8ddb03be428a0d6cfa501fa37342af8de10a9a04dc0988dd30d5a377c00a8dcb027e175c0078f8f1bb617841668dd4826f3e943568ddf002a372c2808de509fe04c46e98025026e075c0ef8dcf1bb6393c38f8d911bce06b46568de325aa375a0d6c0c106fe336209bc1311ba61ab46ef824f1bb604dc16682d51bae37546f380830432412a09bc13702fe06b46f34137802a372c09b813300ba04fc80186c520724c5209bc24f1bb61ab46ef80151b9614046f284ff027e03a401290cf026e086c6f3817f25e21c7c60c8ca31b9e413c13380e6849f00546e581311ba6017409f8309026e086c6f3817f20061b145f682c504c24b3c6e8421b8262374c3568ddf027e175c43d81ad8d5a377c098882b1ba504de0988dd30d5a377c09b80831baa0b3c4158de6826f04c46e980151b96017409f900317da04dc6f382cf0eda375209bc6ad1bbe04fc2eb824c826304c41658dd505a6379c041813f1bae4c5c00a8dcb00ba0b446ed81df20e612040d6876b0e1a28bc2e990031fae030407490cf026e373c10d8d830f86413c12d8d908437077c27f858f0b2e1664350820302660dba0d6c0fd1b9a1ab46ef854d0abe1f546f0413782620b2c6ea8083027e375c98b80151b9601741688ddb03be41cc24082d31bce030407e8dcd0d5a377c09b84ff0a0237942d4842b1dee) (ReplayFast.packedGroup 6 0x2bca5b6c3cd09e9154e42c8b6d15ea1ad42bb85730afa15ec55f8acb0cca12f48ab867f0fb21e4c2a9819f15160ddc1a9839d04f23d0a5bbcef10cfd2db65788c350c122ba25aac10d1ebd2d46304866911e52d3e2ff8ffc944725dc1b0869f0bfe288a585c37715152a9e12a874d069d29365268bf30c262fe2526c6070c122fba524cbf717fa18145fd4a47853e032c7bf4a3d8b7a184c2ed4a3383b21faa515c5850b0e030a4a8cb790a5e2482496c5b7223631847fa49278bf217cc48ac2cf0c4523ce90186288d5715b427a429b8d560a6c6f5415f9cea39540af8dbc90f709a412ac2d104a91e7e3c9879f039a167a2eec5dd0b3221ec29588f3149a292430491a2920b0dc41798d0891e721ec29592130b322314479833706fa34244a882f306b628ca479c87b0a5628ac90985dd142e199c33f87df0d9a0d5c3158a330c060ddc620488184120e7a2eec5dd0a5621ee513835f12c121d638d896090db0bbc3e8460b84120e022eec599149623145238a490a4a14c403e88c5067616dc331916d111e458c11880450fbe09a43d682470bb6177430186050c1618246148a4d0ec21da48138f830dba1d346bc80731b8521363318f8b0c5120ae23a84a28fdb01041e28f1101191fa62da862f1faa17d23eac475161507fe0eb81fe8fa7059c5fa47bf82ce2f223b8c16510d91db628690808e3f0b5c2e28f3d0042048238dc36106b628f2356cdf11cd51aae043829b1c9a0a7c72d4647a2ee191c086811311b9191e484810b1559187606e809c8bdb1ae47fe45e18c0e47da2e9c7610daa0f74052806e8ba33b8476d8416890f03b437a4481a5ce11d482c447184a23d62222c04f22a510ae07981e1036d108606e83e5809e02621f0c35f15890ece29d858c86df0d7c56e43678bf641b218bc63d0c8e0c5a199c5c3026d0cc61a5901e856317f414082b0865b1264314432b8f521d047aa85c8863b2f045dd8bbc862b0f0c2e3431387ae42ba185c69708dd05b6341816d0e061f8216bc02d00460482169c2d3021a04444bc42d3938a042c558425b9702096c297853116d90b064938b7c84ef12247bc42718d2a0e6212dcb8104b62e8a130c4ad1dd5096e5c0852d16ed095e35c8398849f07849464249849224b4487851f123d09360f691f2837b07b40de424ba49a092c70881691b59092e0b1815d1b41092612489151209092629590f0843b3c242ca421ba2ba16f488f420b898e198469984fb0a3a0ef47b141b58a7a342a0d6c3d124d906ae25e8f56834b14848a5413f83e6165209ec5fd050217e209bc43518a104d632b8649065504be09a8daa820303cc0db40e781aa0b4a00cc0532485005630d8623091617e2007c00f1bae0aec6ed82b71baa0ae497f8dd2801f006409780c51c9e364400780151bbe039c65792ef0202374c284821b255e3762073c00f1c9e04bc07380150359040600a8ddf1c9e04f46c840158032372c0978e4f08ea11f465780151bcd004607e8224801f003c7278d910032372c0088dd902be4c3a008c00f0032372c09780c51c9e36446eb82770db21b6c00887130e76373c16d81d706c20c2a008c3911bb1003e6eb812f018a393c6c8805b0032372c6ed81df001e400c5f6876b0da600446e9830904e100460088e4f1b22040401c8dd1043a04bc0598254820300646e58ddb03be393c6c8805b025e0314007876b0da60402007c0811b9a02146f0800f0e69004600892ba826316a421541019c9e3644130812e802300646e58ddb03be04bc0628e4f1b2241dc18380191b96376c0ef812f018a393c6c88ee502be373c6578dd7020237741f88ddf065a000c0088c851955040601d834320a61b4c0088fc904910066098836f1bae04046e982b9026213fc09f86d31f723f240d28137049600641f041a5826213fc09f86d31f72375c0808dd30572393c0978fc9001e378c073847507ba006412483070e0a376209fce4f1b2204bc062800f219e04fc198814c827f393c6c88131025e0314057800f188a310c33c8513058201c481c8dd10076069477f8d811bb9040600790cf02024b8c0a6410182ae375c09780c51c9e36446ec818304ae37946e88101206904c600790cf02aa4bb46eb81311bbe003c8678155029e2d440ab8307025e031405a8e4f1b22016c12382b9027e175c09b8de701ce082c0d0817b2072096c3698fc90492165400886b10cee400c6ed90d903ba06d209fcdd70572393c6c881311bbe003c8678155029e2d4409780c50fd904c600790cf029e4bd400790cf02aa053c09780b51c9e31146218131195e067418e8313076504c67278493001e433c0a7812f25ee039a097c13f1bbe12341b383331bc604fc6ef80692566374c6eb8e4f1b22433c0988dcb03be376c6c58c191baa379c313824d025e06aa126c13f1bbe375c9598dd306ce04c46e581df1bb6433c0348c191bce0ccc6f186271b16375415c931704ee1b6c39d92e51bb2098c6e84131849e0ccc6f18131027e377c0348dd72566374c15c8e4f1b22003c8678155029e0c1c0ab82770da63f243b68249049a37540038eb3178e030c6f08ddd059e0c546f342779c9e364413b8dd6849f0b5c6ed83331bc604fc6ef8e4f1b22375c9598dd3262e0f942848de51dca40e41f9824e87cb04fc1b7c5171bbd0b5e1b3813f1bbe077c16b43678666)) (q (ReplayFast.packedGroup 6 0x3d0e2db91d49e4f12dc83e4f1f8c0a18a250fc95922de287a763c4c71d8d3c464af835f14493c3e32d834d24bd3bee19d85471df5220619d88809df7018c03281989df30b3465745e58bca18a2778c10d09c913b632e923109da1e82772ca1d0a56285a008c01105553a7e6508ccb0ad61b9a6ffce9f1c0e03646ff4e9f8196033474f44698d260e7a009d1a7002611a22adc55b091248fa584c66516113b6e239844b094240340474ec38a8615a427e4e6f9d8a13ea124c25b049137ce5f58be717c61e645df44d598c213e21e4c4e100860f22269c4d509a600c26f8cebf0c4e3a82356cdf10d5a37cc2278e6e84c317fc1304eb1807a07147614e9b88ee189c2524e6b8e262aba72dc1e70b65393e33f87d90f762ddc14985e69c9b198c30291631c2645b45bb87df20ca1b3406c86289c4f118421d4e138cc63be2708c13d091633725ebc35b06ae25ea5d0cba117ae2ed428f8b969b670d7c57142bf84320afc1394da7a50e36cc0eb8da69c1717f42e1827f0be917be0b185ee8d1b0a043464b6b8a422daa21fc48b087d07ae0f583491f6d37ae06390e49bcf17042e18c608bcb11242f24c3d8cba30f26f2c377069d33267fb8cc9237d095619182549bc70b4c45b811311c117ae32a85eb0ac11c6e38d89a706b225825ecc47721252e6e5cd852d17b12ba6280882287970f2c5744de19e0a288a6efc037019e05940374a4d81060adc801431b9d7e3a0c75d8eb506363a52524ca4d149130466218c111045377635c827124aa0e7a274c3c309d20c522acd01f216e156427b446b88d641a42324ddb85ae43a26ecc27f0b863a6a6ebc4cb0241349e2658d269bab151c0d64dd38a8e350a6e8c4990c59373e03e85411cad373626281b50a7a2eec63083a909e9372e2958fb289030e8c2404dc393e214ac4e44db9891610f26d1cda302c6384a6ccc1611b31042e88692a71392042c55a4db7805a008c0944dad803a009403190789aeb35d43884dab9dc248fc28d4d1fa466347a59cca911352044c59c4d918482090c0184d759fae288a68fc6791f56347a53fca7f1aea234253fc10b021a29fa6c2c4c51a95243e48792ab021a042c559490f921e22e408988e29b073b2c7bd4d759aea265c08888a69aeb044c08588e8966b2cd459b49a3934608ea59ac9a502262a324d1c9a302262cd2693c09502413426134874d055532be32686450ca6196498d4ca9a1ea0d5c1af89a4993303ec9854c8ba10a1582642cc8519132a041ad896c990b0d7c1ab89989613199c3308b088ce72c1c3398b2498c3047408f8030955f07545574a3d8cd228f23b8c1d50ee1313619d8f5a988b07cc97842cb81ae0b2a2a2c20d0a892bce05e8af2988711e4833472388921c8a496c54712590c5e2b58316981311d461441a183c606825fec56d24352fde358927497e705cc75e4bc1866a4a2a5dec03524e12eee29e9282911311fc44447f989161fe2406c1bf10192ebe19b8d269703131493e41e983d23e025bcc0df25712c2e1c492588097018c0254af585ee48ea579c37f23d52bc60ae8db695d3159c91e4ad78cc22eba13ac56b04e910b62b3842c9597037421d4abf81ba0262126c55f04991e8602a87a0955f03246dc4a9d8242049402b8d3e9447076c9314977852e499218dc21520822fb439b87270ed2175c163847d0462091c1138eb112ee38241ef83a71d72116418d4977842a41041638a471d410c6e750826901b2189c18d90be91bf157c77e4857859e17c466a48378c9643322cec3c30a564a422a9c53121fe3d72281d1070d0508ee2818abf0aa62bd4335823a8aa72bcc35b86850aa61674321883710ae2a7242dc6590aba1eda2a9c503157e19942a98ad70a4a2b2c33e87d90fc21e4c3d18f4b0b3e070c4bb48378aa62b5c578849914451676511859d0a062afc332855315ae149433e87e10f46216c2cf855315ae140c55f852515e2199433e87d90f02237c2a38aaf1e4e12dc7af80430fae1e1c24f8505106e075c0e68fa090b72bc42a98ad70a06126454e859d0d6e1a140ab885b0a9505b6099816c8b3b140c55f86650aa62b5c2928af10b3a476c54e4a238aa62b5c2818abf10b3149493f459d8a062afc332855315ae149433e87d90fc21e4c3d18229155e12dc7af859d1596167c7a581bf12ed16762ce86b70d0a159c511863d16161aca2cec4910b39182e82e92528b3b140c55f855315ae1494305859d11bd182e42c833b240e182c35b839e8a07154c5798ae90a061adc33a858b0b0216248628b7896fb1adc8074b798c3e49645454ae995e6140c5858c40910b0d94896485b8cba15b451148578ace288a308cfdd210d183e7a581c30b3d140e57a86610477140c307823a843b079c10e460f91be2bcc2a98ad70a4e167676487e10f463d744bb45038aa608ec27f858d15ae2bd442b885b15e22bcc2928cc5210e1b443eb87e10c1e182430887870f462ba42a38aaf096e221492985030b392ba62a98ad70a4a421c3f087a30b3a154c56b8525210e1f5c3c386d10c2218243078cc510ae216c24c8a9d1a862abc25b888524a6140e281926f0ed2089a570c603186924b608f83d509f108ee5708af115d2154c56b8af5223618242db8f2f125a1fbc3f887f3092e1ea43d586cd1ab6171c2ed862b008a30a410a87610d860a7411d45538aa6) (q (ReplayFast.packedGroup 6 0xd74450500b86ba252a7fec35d22e52c0e33286671605386e70d82ac9fef0d7c1ab89a09f433e848b84fdf81ba0aba5d5c5ff18792c8e5d58b2289db07b42764fdd81be45520dac53d098a15b405b887d03693f6e440884a8ae315a426385610ae2367a7ead0a91599284e509835906b60d5c4a44a139faa284c1af894c9fab0d847e6c35d12cd3efe1af894a8b1316241c04fab831206341cd4fa581e24baa7d0c35d23193e567ca8a2506c225e25bfd2a916fe14c44864f9f953e08ec20f8acc9f2b0d7478846398d021f643c087410c720c127a3cf4709650fae869853b0aca0faa7c7c1f30b253d4e0fa8f5287d707cc8f843858a820faa0a2c145070a0ca27c5cb2f0a4a2cc2762d1471379386e8aa82ae96e319e42628ec4885b10b42ca4b6f9e7a48c248bce1b122e2dba484cf8b16e214a44844f8b8a5e148448c4e078a8e34cc7038d3e9ebf273c1af8aba933f0d7c4cf4907924a14ac4834f55953a34ca79dc5630d3d3bee2448efa9e6f1c7c9304f2184220e7277dc4c70aca322c07985609de302c405a85929d9f02c48f64ec58cba196c34884f696f748745bd43d7809e0aca1c1c383070a030a1e7c56d07ae13dc27a83cf10f90f5e2b684c9102621f41eb84fc9d6f49ec27b48d791ae23542948aa491af148429788d692a32544757c5210a52244263ccc7903353ab60f980c29cdf0f340184e5786be22da651c8191946030a5dbcbab176d39360fa83969c8712448134e2185e60dc489591589c3b0ce429f807d041a395a706c35f15cd38167028e0c9c3714a429089069c1b25cc1ab899e96932b9c1ab8b489c0f0f3443e4d9186fa3642702c35b06be2a1a57acaf5065d380e62680c29b6736cc4fb4dfd93ce0d7c5694df1841e0e7a091c0f3024537ae6f88eba9bcf07dc2d04ddd9b2a18a26edc84b10a509be19d826e96ab14bc5aa4dcd82b23e7a3e4c1e50f9208426d6c3bd1b0b14e46c242c7841a0b1a6cfcddb23b1367606e839c85370a6c0b18d929b230cdc9034d8b9ece08ea6c0cccd0d6535063d3878f23ed34962b6880e9a3f1a741594cfb83c6054a674c589018532d665a8ce9089611247014ce99d5a113c7024cb59c0e3adc2268eae995b46dc3594ca3841e16ca276cc9b036e0bec79d401d803a13b2630c01d1cdd306600e90e289a7007426944d5803a1352515c01d1bcd244e00e8dcc8f4300743d0488b803a364243ec01d18c121de00e8d1e8b9700742e54873803a28aa13bc01d04ed006600e801890e300746c0486f803a222a434c01d1e41218e00e8d4090bf00748844853803a470a1c0c01d0701213e00e8dfc909700744894849803a48ca423c01d2139210e00e91b2907f00748dc4835803a439a417c01d19f520a600e8d8a904b007465a481f803a32b240ec01d1831030e00e80c2903300747674031803a00c2409c01d1d89203e2ff8f0a900f18d418a46318fb20bfc3e8459d8786167431786311fb6171a3cfd17b19d11e4629788028f070a3c83f82cd0d651dfe3cf8fb30f061dfc0e187908f3f071c3cf8f6e89af00ac26b4803a2f64482400c01d1bb91fee140919702791fde3fb834b1d011fde2fd8435183a17da3e6c6f90cb51d9e17d81208df3007437c47318a7a34ca367c567168512062b385fb1ff90b1e19d839682db1f34196412f8bfa1a7a05dc01d254a00c476280b7879e1aaa057c4210242049407b822880d303c40a74067a472053a032c7b50fe1018e01d848080530b1c6f5402787460f12012c52902d90076013840f20ea009c249806900ce018c012801d005208c4057812900ca402c1348335101e19fc3ec87a90f0202ec409884f108e1fec42f88531de214bc6929063016e213205dc67f0fb21ea4034835f106a20943fb8829103e14bc6929063109a1b3c05bc7671c850196032833b1b5902be0148231004e02bc77d806700c6328c13440af804a00740574029804e009400e8801005202be0908731016e15a420284fc805320040138029017602bc03380631df6328c1348d9f025e1adc25990551879200600e80250252009c249806900ce019403188010676098c8058d9d1c3a386c7108e231c1a034415c816321ca201c426880290030074012812900ca018c6d6824b10021fea407c6670cc621c2013d075004e203c19a88430cce19fc3eb8787103a0cec28e8f550ff6211c40c854b105e402c7af482f8972212c2c08862903b01a40318417077a213c44788529033199c28e8f550a7e211c79b8848901f019c03182690462213c8b68852804f41d4407806700ca018c0138335227a09a41b8823106ae21f2013c02700ce018c40c8269046221bc8b688709033098c1ab886f10ee21c44348f671c9a21ca013c027066a20fa013c06700c60074013824504d1203e83a835f1f163d5440f851d0cce19fc3ec882506ba20d4407917b103a17fc414916d04620ab41358cc906ae20bc7b388189f1701a40318417077a209444788289eab151c7aa4ca3804a00747e648678d2e0e7a0fcc1f91945218e431885f10ce44bc42944e98a5e04342744f898cba15a438e4d9f80ca018c106819a9a4b019c6cf8e2890ff1594692487d90fa45b443f4f819f921b4c6554f7f81de3de27bdc47507b93de62a681a896ef198c3028b768c2314943084f5b877a34fa7acc0a300dd3d5629d8543016d) (ReplayFast.packedGroup 6 0x15a42d985392441051e262853d0cf2051c8f85175857641fa8b9c3711fc141c619a826920e2064a8b7c6b906fa409c2be92510c2d2e362048b8c9fab3f54558516986ca3d3a8b3ca1b06c225ba4bfc35f06ae25fa805c35f2015457e69f8596a2bb1adc1bb839d1e12079c412515ba28a25c2276c3770cea31042c084eca2af1ae419d820d0a9201f42bb839aa2a72284297900da01a45d28a6ca1512d1451e11d860522e122868a3835f1141451e45e836111452246448914586c20d7c50e4fd98f263f6289ed1af047526c677c89b0a25728548c98968942b0d8450a512786be26da74ec35f1451227691b8e9d1d063a8410b889ca24306740cc81e302a9433e29590cea23f0ab41f280b3051d0a0e1418dda9e771ae479d4a5194a20d844ec4f5d8a5e1e7a274c4e90a5e18bc3cf45278a4e3d7284ec67d0fb21e043cf89b716be37d447f47cd8d0e1f32819c60502d937b61d683b49a83211c2374be3816246d255fc517082d06566508abf03292efe5b18bbf083e2f8a5d3c04320652cde6a08fbc876b3bfc1da46178c32185c06149cb8b6e42724dec685045a1e0a4ddcded0a6226f22abc5571e1526e64e589b9097a26ea4e6c1f70fc21e8c2d042758a8609d246cc8d90a622732598c8190b652c9e5d38b8691d32c9c59b8b3111d216824e5c4b9096e272a88cc49910b1273629489cca21b12f48fc510993de271c28f89d6a20f431c1ce510192a63b044aa4b9f973e14a4494416d82da168287fc053056543f61408d5ea1eb13348a250798bba295a78bc4d120f12fbe2e68f170b6e2fba222c421088a16ca878c87f081234ca874c5f50bee170421e50d1881a13d27b4cf1f1ed24342857c491124d1bee37d8464a14718a424990b29f17428c2324b3b9f1614842958b3a9dd70ef48574d959d4e1b4269ec3d11a790a2605e8288975b36543154b7380ae013c7754b6b96d62dca4a3cbb9128e04cc5924b958ada2d0a5c6c4050b652e2e91a9100927b24f45c68b8a8777192c32483ba928702cc05a8622927b2e6487e8b94926f250c49e8bad126d3bae25685fb1dd5439e0998bb496871a1c5a14f3b8d123cea872c57b070131467a38c5087db0fb420b50e3850e3ff27b0c2d11ec131461328416886710cc62850d9a38a1632867c52f125d087610e839697372e6c4a3446d8d2a11b2733c4910185398615582b30bfa4c6a722c701085111b62fe846c91d323a40fb89969c8302c41c74e3f9c8a390471f45cb873e172c1cc4defa2b20dc476c832888db09c41cf8421068e0aaa0b1c56d08d900a686690cf02c639846f780291ccd433e7048eb500523afa866ce9502c639527fec0150be90e6e7fe839aa18f02cc05e8210a18b00dc01a800e8407033c10150bf90f60e626f8c6b91be123ce30388f29cc7085452392c49cbb1e046fa4ba38bfe401a48fc91f174607dc4eb4cc18182330243cce671cc6189c72e477d8efa19fa375c07d095a21e213ac6b507a208a437581ad1da609d2859c7a90f761d0c88c92289e2b131c45683ab0ac121e620b85ff1d661192403c80710f12ae6290879e8987130c1614275895a1ad413a8fb1030a15cc78a8466858733449148cbf05864742552cab9154a149455450ad9c7a21f2851ceb3082d3c5678a84169dfb16e42e391a50c7538f617c827d1abf0d548c88100915b131c71e46eb8d6a1a142b481ad1a8608a41e884ad187a132472d85b30dd63bf423348ab9156148445648d9915e149445648d591aa14ac46c428d9abe105414650799e7a45126f1d07913e924366f182d31219427625c886ca12b453454c4ce98b1633a2849c74d04d14236458835f11b53be61af823a9017031c405459d8a561672367c6890d9d3ac60668eb09d37036474d46738cca19ca4bbc0c712ed30b606b8c2c8fab033c3ea45eb8d3a17aa1a3c3471df1326618f8c9897fb13245fe4fe986963fa2523c2b9148d420e23992a290bf1a2c42f421b8c26086a840c491224d2f6615e8bd8961702f4585480b8082202a243c169090d242606a92f88a472424291507f81a24a12616c47518591bd60b486f49d8b3b142958525137141f64e184e513a523ae83e85210a5e23aa83ec8e90a522cba83cc9b10f3e270a83bc5ff258541d6011809500ae4502839cfad113e1f7a1c5c51d0b6609221c4c38b0712030a2c4c589188141b61bb8d80a0d727144ea8faf116d41a67d9859f034e3dba5ced21f1739397e30390d482a3054472f84cb21813ff688081ef244d15c669990690ae12dd635c820d04e92dae5b58b750a5e2472772cee506c225ac295897094e329c42958a6c92973ff44a54ab98a56148455c4d17841a345a4e7c9cf157614a446d49cfa0d60d7c4e7506b8a520d7c458506981e62a72833c9bf09ca273a82cca7306be262282ac6650cce2c02827c19d01e2066a825c53b1a39410615c8e0ea06b0f5402a84fca053204c5b6812100620f346304b6d8a8e13dc2a38b6d10f9408e569852b15552c463338663162106be0d88560829300b400f8853107e09e40d780c282070bec2688149035e040a5bdd15f16f52e4633391689607198c581493f972214bc49f501f91ba0d7c4594e4b971214ac5e94bd5972214ac5ea4a59a2ce2ab2483ca59120d359e7258d66937b14bc4de500f8a8e34fa806c35f22b528461b08a109143)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ea418882cf0aee2c0c2ec87831daa0bfc271478386be239c4fe89d30ae616dc8b584bd13bd17662bb8b0300662d6c2be856904de1ae411d8f19077a150c5e28ec30c9619642658ec7088a04843db82ab00421e0a167c6830fae1f643d485690d722c6c2ec835f0a860b3c902887b85fe3bf2167ca09059e27f22eccb1b0d061f7c36687d90f7608ec78c85b9077a0c6c2a18bc51d8634fc32c83e39abe09ac2f091bf15dd0c6e3dd91a3234e14f2188cecb0f761ea465485d906360f8c18845d9964615a41af898f140a0ba4271c5431df90f8e575823b20c635bc1de865917890c6e2bb85731fb10c4657c835f1419054613781510d061f643c0831120220c6c1af857720cd0c6e80888db15563ebc2bb8aba862300cc13781510d061f643c087df0d9a1ea43eb831106360f8c331835f07c616dc6ad82ff0c7615cc2bb89b886371e0418d888f0bd6138c2ec88d28bd71eec54990911b62362a2ecc78109c625a46fa857715290c465918577062105461378b1b02a2407c846826f0cfa1f643c086b9111e42f42ec82cf1222138c47f45d984de223c85e853f225e4274488415184de2c6c33e87d90f02054429f85d92022419c1af8aab1f5e2aea2ecc26f02a214fc58d867d0fb21e041f18311225e4274272d16113910c4648684e520d60d7c7ae4151806609bc092829102a2404471c8e231c5e09741338e291b4a085401c831119550546019826f163619f43ec8781024a0a4435c815107c645b44478045059e042c71c8e2f04ba099c7148da5057232ac068920087c70c6c1af89c109c626ba18dcaad0dfe140a167c67d0fbe1eb42db91a10c12223c2ec8493112a0ef41ed8267082d05460928291121a32a471c8e231c5e3d9c12e82670c3636947718e528067054401982c7a52a284a0a8c0330d720b1c2b481510a3a0b3c0a88b1b063619fc3eb8ecb1f2a228429491eb14a10c6e16385690d7200cc9088d8517021034090802b217d0546163856900661ae42a18151059f083403e8b8d21a62e2a0a8c033058e150c741809f1c1200fc2b486b90b32054475d8e5b059e0f8c2cb84910912123418d8eb90e9a39fc76d43e38d72457a167c543163619f43ec87a909fe36141de83f3081a287c8318eb507c637120a8c5430ad216642d58413080a39ec6e28bc521a62ef464d81510db239cc82b8e6a858f00cc8e1820d142a147403e8d17209e04a4010887b058d00ce35c8033059e17ac5218df9983a0e72521c207041e3e2430b86008bd74754167c0330676186c8e88569148612443118bcd017a0b3c2f58597242204041a98a128bd714742b4865d0d0e17ac65d4a43a3a215a40198943013a2c6c301833b0d7219f43ef86cd0a8612443118bcd017a0b3c6fc8f110c52124c2d9915f1486165a019c03323aa15cc35c91ed07221acc325864d1b2e10ac7f651ed8af6150c35c85690b6612c41c0839ca3ab15dc19d84ab1429290e8ea8a128957290c1ae88d680672c6c19d86b904ce470c2a184ab006649ac8af8f951142284c33f852923aa1f5c5288ecb23d7446c8ca89d0a2bf1a2444c85eb0c0112ae2a185690d720e440f985b3171a12ac869915e80672c6c33e87d90f52470c2a180330ad2197435c926b040e16ac34f86010bd6287c50991d50cf6165c060848d082e0ef41e683d50b8e20fc42985b51d8e3c3a8eac56924222e0421582d7107d17ae32e856f1a6619ec54e80f30bd648c28e8c33b2387454c50ad00d143e200c2818a1521720d744b44fed8f6e284a6e7c3391b9d3c562b28f14915b15944564b958cba2e52339c4ff0ce510ce2e08432816f132405b43eb898a0faa6cfc4891b3d02ee02780ba9e1f3fb4787420b8aca082a841c3a5210502be02780ae843719a410d51b9a2ce0d741af89549d3b3a748ccc35d23313a7674e8962a2df45148914dbfa04e13746b5827919992ae633f87d90fbe32a464487bb23461b3455c909116b636fc11d4f459e8a409c1be86b70afa267c6b5925118313d1654c89731b22236c2a98ad30aee45bc2b98abb04763d1456441d383a6163a8dad1b5153d46de92880c29e4f148479350efa3ae1a0a720c35f06ae26a26a6c13d1c2210f24f3cf67138526fe7d687e10f460d7c4f389ad13ee26fc29590e0973f0ef40828ec2900f1ea440348b1a0223eb43ec87810cc20d7c45889bf20ce44cc2b789da971f0d7c877499f86ae267a5adc65d1a99246e5cf85250a62246a261c0b309852d5e45a852913a521765028b8f138913965ab84e516b5130e720839c877f1ea411d87431f7a01141de85b90f760efc8d3833d234a2b644bc91b710ba08ec3dd87931f3e2b342618550a36f159480790d311c2149c56051b595b2167455851b39ece468c848859d21d5469e3dd8ca9234b181c2f24e1da3463eb43ec87810cc242443cf81a50a5e322470e88d191460d6c4684f5d95623d7447051a392d20d6c53e517793ce27dc8e489f49a9b1a1c2fe8d4c9fcf3d9c5434a4186ba2902271c3c309c61e7a7aac1b31ea91bfe54d83c31559027e7f386ff0c3a027c04e887f22ed383670689fa900f0f0c40351978786173a044c97d01122a8a8cac36106be288276dc0cd1db514f66d88aee8a17180c28544d5898a14f426a5113a22608ea1f0c3e113b12a064cc835f1501464e2a18b30a31b1ae47ff51778d72) (ReplayFast.packedGroup 6 0x22a2236c3e3059e0efc298820b06be2e3c45b88b31ece127445a43bf841600cc1af8df684170b3c1f184e30a6219841058a9f11a62a6c19d83bf0c121eb43f9906e84170b3c04483e309c614c433084e9067601f41348247041612648d5897506b62a247b3922d0475082e1888ca915d608ec8858a3d04361ecc3d68f9f0f763fac3f9820b08da35ba274c8e111ba12648d444e380662b648758f67243208ea24ec6070b723eb444784538fb21f7c3dd86cd0bc90f8e01983e322de0d7c1ae8f95129e12648d5895a87c700cc8b78f95229a12648d59170877f01f413483e315350cfe1af88ba859f00cc19f82cf06be448c50690ef136d0b3e19f803315f22b74551897d06b60b3c54883bf0d2a09c41cf837103ea413479485a0877f0cfc4be836114520d6c5488f6704762be4156826b19922bba19fc08900663d443eb8ecb067e0d5c1af835d22460efc22984e31365114e1af835d077e0d5c7a887d71d961f643d4866109d2114c50285710b723d8c7de826b077a0bfc15582ad0c761a5434e84b521a613ec4ea842121123fe2229cf510fc21e8c3eb8ecb0fbe1b343ec87730cc247242298e770b423744196882d093915c67a887d90f76198450285b91ec617a42248f2a89d33d443f087a30fae3b2c3ef86cd0fb21dcc33083111ece114c73b85a11ba20cb440b849d94660af47cb43bf9ea21f843d18f9521c2253a19fcf510fae3b2c1df914d153e0cfc8d143bf9ea21f843d187df0d9a1f640448033093a0a441df83111ece4384875449d9ea21f843d18f9521c245ba167c33b0d0627344724089811200cc1679023137e392a18dc26905660aac008827106964562167c08900660b3c1af8a1f133e26b44fd8f671ea23bbc8bb42cf811200cc5698ae715c62a6424c91a115bd02260448033059e0c6c1af91230a56426c4d589c51ece12644e0893d10990c6e1678033201a14ac8b742cf811200cc167835706be448c18d85d9136d0c6e3308f510fae3b2c18d89b3132a3d9c8d78de286371f843d187d9100e43844e242cf86be0d748068803129d022601982cf067646d418d86610112127452c87ad0c1233da24ec07d0cc209a452c83e3848e16dc30485da8113198401991b51ea215c43eb80891d960cfe7b3913c86372b7455a859d15450b3e01982cf0636241c1af912313ee43bc4d6431b80660cfc167c31b066a049401982cf07c62b4c8118a99202238e424c840f1c6d0f8e18d82cf066a1e7c27486611f5a12743ef83711ece09c444f823a86370c6c019835f238626ec34187df0d9a0f8c4cf8e0d135a1cf67b3917687c700cc18d833f86be26ec34187e10f461f5c76587df0d9a448c8e1835707c60cfc89385d99006272219fc033067e138e4ca8f670f050cfe4dd91c91006279c474431ba09a00cc167867f0fc21e8c18d8ad32046236c54c8de712e50c6e8e18291059e00cc19f91b3047505460a88ae715be2aec57188db0a5244b20a8c8d115ae05445ad823b0b7232a464485291d923d8c3ec87df0d9a0c6a0a8c8d71912417c3ec8781212206948d1408982a24032019c26f006602247a2808900660cd435c839906c60dc44418b48813f189c39e408980662f042718033066a1ae40448b5b07320d8c1b8885d013e14f64418e40813f08ec56b91c71e322ae43ec87df221632a43dd91a30d9a14f2044c4e300660cd435c8089013e0d742ec409f86ba3e541af88950c12256a044c33510ba150c04f86b910ee28a44728ac5011214a470448779f2a2254304917090bb150c2b486b91b0a15e45c08d0b079a048407888770aea328a271c033178200cc19a86b907320d8c1b8885d1c8232a41ab835f09c644b44d0479f8f3e40341af835d22a642e4281479f89d2454c3cf485d9c3a13a23cfcfad0fb240348bd914c8737083419d86b900fa15241cd479194320d844b64783a35e26c22ecc35f12c5127624e8571a1221e7c8d1433f8b724134274867f1dae181c8f187d90fbe3b343dd86cd24f218a419f8217241513a64728ab50f222a8a1f1c35f138a22dc3c889b286233e547b38ca8859f2b8c5588979153e13a4470415190064532019c1510a3a00cc13782cf06222d6c2b885eb0cfe1f643dd83e306be17644fa89f3135a477c4ed45d986be17ac33f87d90f521f5c2b4851d0bb221ec7de45d993fa2d5c6d6888e87c70b3c18885eb0cfe1f643dd803304de054428e8b5b0ae208ec1f18adf1532477c56443e380660c445ad823b04de054428e82cf0ae217ac33f87df0d9a1f643dd87a90fae15a42ec85b91e323bf418d83bd05ce0f8c27e45eb963615dc5814311859e0544019826f0f060c441af885d0bd6198c333898a90bb245c458857713f517ae33f87d90bd614bc40388a88bd719fc3ef86cd0fb21eec4e189ab138236c478c4311972208ec188867f0fbe1b343ec87bb1e321bfc6d885eb0a5e234a3c1c151006609bc7b3849d09c7426c2978b8e893b234429790908623459455542cf82a200cc1378b23195219fc7b387d90fae1ea46d98311059e0d7c42e89b2859f2ac429788e082a300cc148815116b60b3c588867d0fbe1eb43668db309c60d5c1af89f3135a27d478f86050939138e33e87df0d9a1eb456f8a9912e608ec78f860506b612762de8cc916ee12742ed82190dd90b3e019815116b615a434187d90fae)) (q (ReplayFast.packedGroup 6 0x3dbc6e58c8720d242a431d80ed022a0e9438485bb003500960d28305131a27ac17488311f5a1f8438187d70f0e1d2433081af18620f446e989d316ae21fc45a8133020a009479c816f061e18cc0fd84c1097e30020d7cfad060a27ac19f87d90f02270c29581a50bfe06bc1df823122da27f21dfc33b06cb01f484982ac835f270c2b385ff116a3fec8c2863320fa12d4118857f055a0acc83b884b04fa09e404a8863018610c40d743599f5a1f64182833f15161a2c11d81a50bfe15ac35c85ed1756270c5ba88b51ff6049472c852f18fe14fc889433f94260cf419f83591f5a1f643d48fbd0b721f7c36687bb06ca3c421acc30523150cfe1b08305067e0cf47d687df0d9a1f643dd87a906b225744af85b91f7a0d9630391e31bba49e21accfad0fb21ea4330835d047625e42dc8fbd0c0e393a19fcfad0fae3b2c330894b067e0d941ac895d1a8e257a18dc09507a63592182cfad0fae3b2c330830506360d7c1ad906f0c061a9c1b18f8719521824544431b860a3eb43eb8ecb0cc241bc30186a706c63e1c654860906350c1618281a51f5a1f5c7658f95077e41bc3049194877f3eb43eb8ecb0fb21ea48378609077e16d45a585c8877f3eb43eb8ecb237241bc30185fb0fb21e4c1b784bd097217cc8068419186244041ae879086df41bc2858550860b0efc7d687e10f461f5c76587d90f521a840d2846d027a32a487583e306de16d42e383bd223634ac2958304827b10d409e87fb0caa1fda236c1a51f5a1f5c76587d90f523e541b785b50b92446c8ca8b4a877f06942fd86871f5a15ac35c83bf168630f4322864108da2dd4273842d093a0d9444144e7a01a46e45098645242d138e8c09166893b198424e835f14fe42444688fe31505127633089671336265c89988a688db069435c856b1686190432280fd085a252c8058a10885b0a0442a8e111af6212a07ec97f01f90f8e2fd84c718620f4474081ed08590e6e4bc8acd15622b642958dcb07363dba1dfc6cf0c820dba1cdc1bf0b3d0dbe5708366867f3f344a6431b931645a44d04311805a06da182c9c106b62cca163cd5b1b061e9a0d2c2c7034a00cc118916d06be26ba163c1a5006608c453586670cfe1f643d48d5b153506960d2835f058e0694019823106b60c141b0831106360c868b68b9115123b5c1bb85b924ee08ea18dd15b14264a5419d855311410c468268add15f228a45488ed70cfe16d42dc87df04761b341884305806608c48b682cf1dae19fc2dc87d904761ea42e783bd0dfe15a45ad8ec3178a150c81a8e9d0996455c09042cfa37a15dc82642c7834a00cc11882c70cc20d7c18242c78cc20694019823106be3eb41ad916d1dae1f643ef87d706c216d43d486cd1d96173c1de83c3058e0b3c56a8a8922e20c4644b832c859f289444d8a8c858f00cc35c82c71b0a3b0c1cd80551bae2f12163d00d212217f414087e906c61a346ce8e1a834b00cc11882c7059e0694188831b22da199c33f87d90656229408283bd209627fc4f4911913a10c6e019823122da262a188c03304620c44333867f0fb20cac5cf88a4862308c44c98577130a19941888f7113190c465ad900a834b00cc11881a5006608c418889830b3a261a0d2c1a50623199c8b6867f0fb2201c4e041a59326260c1e185cf0f5e15dc3c281a513090c167b8823a858f0b1c01942cf8cc200cc11882cf1f5a3b5c3ec86350b721ea43a08793047626342e79135100e0ef408289c310fe412c76189df13a627ac42c84490aa10b3e019823122da19847d68ed70fb216d431a86370f521d043c985cf077a0f0c163835706ba0c1408289c110fe26844ad89dd241a04f2163c23122da25d2109cb01198a2c32105d11f056508161e184e6806702245e0803281fb29a41ad89648067022401982050d6e03f2102c33b058d00ce044803304160b3c1028212859f43ac298821b971e2342109c8a10a622242105c20b01121adc019821306ee3d9c1ce90c70d0645743f082ab0f4609ac6b1821b06be27a44f68cc913d5086e56a8ad9199208ea109d0eb1952084c1ab835f0d06475c4ca4213972219f43f08a352345082e0448a1306ee1adc01986830fc21e8c7ca8891225641742d042058a3a1adc1bb8f67073a079c8638f091b02187c326867523ce1edc7aa824881fb0cec03e90bf0042084a044c0fd1c1a03f4044820b2129022601980fd1bfa287c04485310a4a423410d835f040a411a10dc2051575082e07e8a1f00663d443ef87d70d9a3b2c1058ae312e646bc1ad8fe70475082e4cf835f0e7903f61058033059e022407e8aa316c214c429288ff16be081452040fd84160b3c04483110436149407e835f06ba27644b1820580fa0cec262892d040a084e19d82691a121d3404c82ad0d2a2202102cdcf249e108418d4147840a051a07ec2cf04361494188833b04161474044865d15f225f45778ac5093201f4262907b125a461c19d884d04d2180c3028213047617f407e86f9055a17cc04c874d0642313210dc20b0066086a188c20b00660b3c10d8531067e239210dc36f13e1082e105821b06be26cc89789ae84370f8c236833b00fa09a412383bf04161984167851d01120d5c1af821b093246ac4d08f67245a27f210dc31113fe281451e821b0f66107c3d489e11eb6418a236c2cf077e14c4105846d06be) (q (ReplayFast.packedGroup 6 0xddc35b867f0fb21f7c3c0879304660a6417786030d663104326863d0f6e3c2c929819f0ace07347b78d57156d0bbe33f82cf8f361f7a14ccad90f36181456a4233867e25c20fdc5ff14e21a0c3ef8a770f36181453a41c3835e04dc08d81c3201a16e4805866705d20d7c1ae8f2712ae254c295917d0b0212e44aa41c3823604dc0e18a110cce03f419e85b90bbe3b5c33f87d90fbe45143dd86cd1f2a451c314862b0bce127c83241c3823616e42ef89651292199c76b867f0fb20a643dd85e7228e25e20d7c13701fa0cf408d80251d3a06bc88b81a50bfe0a442dc8025088e0c14333835f107620f46e18ed70cfe3c648be8239046a1f643ef83c1097212ec3dd801b058647fc3cd41af834a009408d8e9d0bfe05be82681c2826f03f40d286b9026e0ddc2b982ef02de403209bc16f026e009488b416f8d7203f40d2816f06ee15cc177816f034a15dc2b98137023616e41ae81af06be1a0c76a8fbf13721f6417f86670fa105be09b81a50ad603f4345811b004a0d7c4c991830bfe32ec2dc866705d23c9c4ec8ed70cfe3c6418187d904de1f4429f812509b631fa09bc6b901fa046c01281a5059e04dc55a83770cfe1f7c80685ff062e3f4c3cd4137834a009408d80fd059e04dc0b786b903f60ddc2b9823305df0c5c585857d0af646da119c361237244145ba88bc83f70694012811b059e3a742ff81c395f219fc3ef91f50f3505be2dc897d12d615cc2bb896f12da148479382e716ea1edc451819f0f1104de1678025034a25945368a7b0aee29bc290867d16ea1f6472e88ce81fb046c012816f026e03f41af82e90cce16e48758357213639042958f2722fa2a0425c8581133504de0b7802501fa199c09b90eb21220d6c33f8a910fb21e043c99253038607347b78d57150616046444137823603f433385b9004a259c4be896b026e0bbc33f87d90fa212e42c0896e82df07ec1af81fb023616e4012897f06ae426c720866705d23c9c2bb8998826f46f44b3896512d625b41778f26823700940d2811b0bfe04dc32e856d1e1605bc5c9823a82df04dc32e811b034a17fc2b68f0b004a2d6c0b7823306be264c333828108661a347b380950462210c76b85b5085908ce012811b026e19740d285ff0ada3c2c5ad8e4102df06944be904d15ba19fc3ec87e10f260d6c3d18a91027a2b44119852502dd08ce307816f98622b1209bc11b046604dc187802502de2e4c1af89eb13862634333833f86ee1adc305416f834a17fc012856b0bda05bc32286670cfe0d7c3ec8a090f2615cc2bb87b713be26e469a430f823608cc5458137867e0c8409b866701f904de1ac833f034a19fc3ec8781026e0d7c8758357213614ac4cd8fb30fb6268209bc7d90f521adc18786cf077a19042e78367026e08c42c3907718310d6619f8573034a0d7c4bf83572136199c4cd913316ea2e3a19fc025034a0cfc1ac813d060a199c33f87d90f020d7c4e489e513e2372c3ed8a0286b31a1c2ff856b19761914320842c867f0094720430586be264a119c11b047608cc182832186ee49da182c233060a069487590910a56140c1de830f0a561a0c3ec80fd0cce06942ff833f06b62a0c190910504620efc468433f92ce25bc4e58974861f1adc2ff84350d9e359432080930bf209ec4394233860a00940d2897d209a2ad41788add0cfe04f43ec8ad10f021e4c11943058d0e06942ff856b19761914320842d03f7069401282f10aee15cc07e90910cce19fc3ec8c8916ea12dc4688b5503f50bc64be835b1521046e08d918b004a3a740d286b7172907ee4b3896512de25d44b682ef2219046e01281a503f6046c74e8a1323160d741af900d12ae14ac34185030fb20ef43c0830509c6372c3ed895a823707ec01281a50476046c4a48a29142e287429586830a061f6450983bd0f021e4c1828a1b0467372c0e38f6e823707ec772802503f608ec5098e9d034a1a0c3ec87df0f021e4c366836122b63e54806881512ca20446948667077a0c144b784b91b9615448b885b722da1f44119829d05e218b408d876f0e450c1635b85871e623594240858501be191431e91b1018507ee01281a514260c141878e9d03f64622187c35d060b284c0d2802504763a740fdc6b90ad62d0c31e864506ee1edc8d89251193d06be2bb8b75095505be4738b1e822b1ae47698bc4804b06947d687df067e00943ec87a91f7a08c408a85ff113e05bc1af8ad9077e154c470416f9f5a1f643dd87d71d9600940b7833f034a15ac2ff85ed0c8a35bc3ef889f022a0d7c57541158cc2009478c83bd1f5a1f643d48fbd04620cfc3ef81a50bfe227c2dc87e10f461eec3eb816f0d1625e44c782e90c760ab425a826b022a1aac65f865d0ada147420c8cbb0dce339c4f641158cc23eb43eb80250b720cfc3ef81a50bfe227c3ec87a91f7a05bc4c7897905d218ec11a8833067a3c6402287bb19a20a443f087a30f261e0422381af13da271429583c1022a365425d801b23fa0b0a0d7c16f004a0cfc7d687df034a17fc44f87d71d961f643dd856b0bda19146b789fe82df0cfc7d687df034a17fc012889f19510096182823b06be0c1411d8fad0fc21e8c3eb87870fb21e4c3c081a5131a20b441882e915160cf41ac89eb004a277c08a89c30ada30c44e981ab2382196417c8b6d11690456330852b0972) (ReplayFast.packedGroup 6 0x532242c65b1dfe03fc437447180c2021423c9002888b0ae484543ed853e0b6a1c4c0f1075a1e82185c69506150dee02c90fe86df0fb488d43678c0a1e6a1a4c54303590bf61af89ee85df144c28c8efe85630a2491187b885371f643eb87931d960dba065c0cb14990a2623984490fcd08de1a482fc845300ec03792a1019e39e210ece191bd2087457881671b5108766f48d991b3505766e48da302d205746d74151851206dc7914077a22238b2014c1df20a500462428622801f004409283350052004403b928b045208dc1bc837b10320d8c19a8def001e087420a8150801f0cd4183890f1c4a38b471b82b901b2003c14882db0e6e2fb484582651c3d003e19a8e2d1c4a332c00782b9060e099470f8a47211508de19a825700ed08a603b8011005246341bc837b10320d8c19a8def25161664134823105de368471b822902a20cd40148def085908a671680d11c4a10241fe8e311c6600ec96984751c7640745a084491c6900a60088077024a097c19a928b231a0d8c1b887210052092c47a821d02a338e4475835711ad00a6129918d06f6206419a928b02a216641b18029043b042c29f8ecc8053368471680291c6d054640c8599121e38dc4878e2d1b4200a612c840907fa387c7188e3300720d0c23a901d0db6112439d8e351ada2d0471d4011866a01dc94586b90cba150c2b4821d002237bc21982291d6e048401580f106520d8c1bc837b1946124424683270d72150c2b4844504d208c41b38b5b005214f40a84029926e29240148dc68023097c19a807704a609442a1821d0ad2197494586b9231a0d8c1bd83710e42136c40c8ca3147202bc6ff8efb002209642368f35006618042ef889d046e0a6c43a4237846e24da10ec5691b2e3b0c32584cb07aa0ac4814407780ee049419a928b066a01dc2a582491c7208741c4824906c6243c085853f1ed50e266ae84330a9e15c41cb421d84be087203bc335251601da193c41521a101de19a821d00f60c9c1c48076864f0cd42a840778cba01dc1938251086611c22a8cf1b10cd0c9e4098c61081613da10ec3352516087211bc2371195087610e85870afa09242a58125066a3714750837106f20c9c71c8325006e0ac465590430aa110ce32584328b0f08741b883350e4215f4124854b024a0c9e6e28ea101a20c9c12580a720721b6c09f848309221cec6f582e28afb15f41c4c21d06e20dec09583888b0b00cc2164389871216322bed0f10b19004612c80108ae30ca476c81e321b10c9e7328dc5060e092c71c832701d63e9a10ec3350439154e015801f0489154674a8ea10572371413480d105b60a447b98c951cfd0bbe17790108a7f243408586090c8d142e5df8df28a073f7c70d44ed9dfe08b2273c4e70b3d13a65dd83e910f9139e7a68fb289c71214493446d895a15ac2a180fd1cb611b42cb44db8ad2464a260c569122512fe1b88398897719f43ef86cd1ed112ae2b38435191512a63048be4893f196417b8eb7024213da163c613058e1fd459b449da1864142240c2d717f911c627b840b09f510e615782b3043e45ca1dbc2f5076d0f9e21c83cd07cd11b62fd80b5085e12a423544678a8606b45b982988867195432c8af4885b2f5c547835f134d0fb62ea906287c72b6c81b8ab2871315941c443d38ac2163a1e0d04909e908b611682ac876f09046ec41638ada1bec0b14389898e47121b3c05504890d6689492270856066219fc2f508e10cbe05a84af07d90c3e885823a860b4afc01342ef821624344468646825f1a1c09742c38c0e428a158c02b05ea09441974225855a089413442998452375c0d6423990262db2119c5430ad230c41e88229035a09843758d2683f7087c12241cda15e17ca0e1d017177906be8678b82834b0d5c51b416f91aa14bc2988aa8826f0d8c446411b9a86150c1f140938bf60a041588095012610cc421885323220e2430b842f0bed03f6256856b07a2150c5e28ec30b660edc7d88466804b00940d280fd0cba15b40d785ff1e1605bc08d86670609046e09b81a5035e17fc07e856d0cba3c2c012811b02de16e433f8f191dae1f643eb87e1077a08c43d487bb0f460d7c17f89f11dfa1474156826b197e106467386e682df06940d785ff01fa15b432e8f0b023600940b741af81fa197408d85df004a070c5098e9d1e7e13b41ae81af0cca199c51641af8386046c09b81a501fa284c1ae80251d3a19742ef8f3f09da16e433f8f191dae1f641de835f05fe1f440d78953097a25520e1c13701fa197408d85df004a069474e8a131e7e067c27691bd0cfe3c643ec83bd0f2606bc3c88f4b237106be12683770d6e131c2c381b310fe34fc7d59137009e119c2578f20826f069407e856d0cba009435c81370bfe3c2c5a78e4105e104de09b80fd0236177c0d28a130ae63cfc2f5857d02023b1c7758f18826f009474e40fd823603f409b81af0386073411981a50bfe16e411c86671dae08c41bb86b703f508e61af898284670a4419e85b9034a111c119866705d219fc76b8f190fb21f5c11c823507821eec3e8874919a212e425d8ea500360b0c396876f084a02ac23d90130bcd08ce0d285ff06ee1adc2dc835f130e14ac847823103f743b4159839d218e45720e6c1a5038617fc07e81af026e046c0fd86670cfe07343ef8ab10f36181455641cd8bfe)))) (q (q (ReplayFast.packedGroup 6 0x389403480f10a32144c1d687a10c1d072674480091b7a007474984470896113c7488e8d07563aa492e85871ce2080415081c90f9508060048dbd0bee3a5467e8157219a05a47128057040203c437c42018162015c07884da81df111c2258622809b17ac712400980121004747400981b637ec0708e750bee3a5400e8e93018a33f43048e8d009a0024223844b1d220eac2ad8ea924ba161c2a68e7103820754100880d0352389407480ef0f9a395428c817325d508062cd84230e1a0802004c01d1d2611d40708e7501b637ec2fb8e95016230b43bd877920021cbc370872b1c4a032c00483dd09fe140472a817300d1032e06d8dfb01c239d43958e25018a02c404680cb0c5307042a681011ce118260708e7501b637ec00e8e93089e0104616877b20021d6443580270ffa395426c90bb1c4917de20a86091bf636f42fb8e890c522ef2316c4ff181118a636a86e105420a8a307ce891cfa115480b8d888bef18246fd801d1d26113c25241cf9bf636f401a801d1d2611d406281f50bee182c1c386e30e221dbc3bd81cf1d1a183c2508aaf088e112c312ce710c4740ac748460f803a3a4c062859917c61534065844b1d22157c73881c103aa07f2065c0c501621cac0468c430195073e0e78c628c1713fc28687d51ca918261fe80db01ba0e1c04584a588123a32045c0dd1cea3a2406d8dbd003a3a4c747847500c2031405a80b3007601bc36986dd0d8a1d4c3a8808b0c4e3a5c60e861f1d16177c0ec8c970e463a1c2f88e90811700747498fb9181213fc06e8e751d1211d403080c51ca212947488599049a39c404081d51212039c5268e8b1d2e022c74343879cea0e1c6de41c383860a8a2fbc03500d607d400e8e93016240043628c49263e055c0af81651d2a3894078806909fe302425f8e8c88ab36f48228e7c87db070473842ef803a3a4c06284a1088e3b8400e8e9319fa3a6c74b90151d6643d44a142d987e23a52071c1691c49032e71285eb1d21023e0e58c4f162d022e2f88624803b037c0718dfb1b7a0bbc62486d50dc21b4c7dc8c5901c636f406f8dfb006a039473a8e89018a33f467f80cb0116029c05481d903aa075c7458e711caa327496e80f90ffe0cf4743808f1d2235f42268e7d1d1a00741f78e8e81171b6438982ef01ca39d406f8dfb018a022c7128223839607f2045c6d50dc2088c74b80e31b7a037c6fd803501ca39d474480c501620fb42f5808b05b225dc14884548bd7070473880f32141179e39a8e7089af3ea46c48291052e115673e88571d0d0fb674883ed087f0fe474743ed8da6088c74b80e31b7a016c06f8dfb00fe039473a8e8908f2242460e8e8a8197088c74b80e51cea0fb41fb80ca87db07640eb8e8b1caa143462240cb9d1e1b6438986d31f960bbc1118e9701c636f402d80e51cea037c6fd8e89018a032c23c8e9107da13fc2868e55144604e473880e90e690fb62d2824d18fa39c2065c6d31f721b1403f890901963a2c74383ed09fe31121f6c3dd1852208c1d08e8d1d22115421f42ef81c636f40728e750162055c0b5815f02ca3a54712850d00d1088e0718dbd01be37ec01a80e51cea03141118e9505de01bc1c3c15702be05942868fa51c490bbe1778e8f08fa3a2415e80e31b7a016c06f8dfb00fe039473a80c50da60e1c3b581d51ce10bbe11183f71d29088e06280e301be37ec0728e7505de3a346de8035263e088c36a86e11d120e1c73881c112ee022c2438e870522389402a81fa870f1b5437086d305de3a3474482bd01c636f402d80df1bf600d403f80e51cea03141c389090ed63a2c0eb8e5501f2023c22687ff1d21023e04782971f0a3a1a1c3c47d08f63a3c74884af2035088e36d873b1d120af411142ef9d120af40718dbd00b6037c6fd803500fe039473a80c519fa33fc1f78e8f08fa0e1c74a931f0da61b6c7dc89090ed61cec74581d503ae39c472a801d04470fb473e401d81f2038c072801d033a324476c8679063e0bbc438401d81f2007427f85190a260f741d087a0803b03e407180e50162432464c832510e20eb41118eff003a157426b438787de3a3c23e8e89057a038c6de805b01be37ec01a807f01ca39d406280b10bce0e1c7e786c52062377c0ab815f00d238921c3c0e51cea07640ea81d71d1639c472a85a51ae23b3c1c38c9c8bcf039473a85e703ae17a62868e548bcf0fbc747847d1d120af40718dbd00b6037c6fd803500fe039473a80c501623f3c36290311bbe055c0af85e71c4a052c25f45e79cea36f40af8165168a389221cc439073117960ec876a8b93172457641498292030c0db8b048bb3250c70d45d59a8e1fcc36690fb23f62eb447944e783ee139a2e4c35f1401171e0678bf08b774044012890e8b6b19c43348b248b430d7c4f1458f86be27e22c3c55f148915f62418eac8ae3062c25fc4f11c9111ae3318f4322c505be0b78c312375008601092668107020c62341359642009458940898d0e003a008cbc1097e0cd46b5915906e209c41cb854f002215c4044846b0be6096409a446b866a0e5c0f089431831004625f8335178235ac14284dd002217cc3248e21103e427c06e846a802300444a1846b8bf611aa2b8c4dd093912fe5e09159097e1ae439c44bf866a12fa273c52d09cd14fe862806e8a7b3b1488441af835e2e6a26dc14f109e) (ReplayFast.packedGroup 6 0xf473e8e2501ea012a03cc0631cea001400186570c9a02c467e8cff02ae05840338e548033018c73a801d1d26056472a80191d2a00a403c404d83960132014c5010fa900660318e7502b239540eb806b011e016c001801d1d2603141f88e8f08ea073c744903b0d8a2934743822b005202140408e911ce203fc00c4029800601ac0318e7507e23a3c744805b02b239540eb801d1d2611d4062808f20761b145268e87000a19640148e8b01ce3a5c1a3908101fe3e12014c06b00c639d41f88e8f1d1200747498475011e016c48486d300510566035808f00b6018c73a80050006007474980c50162326407d92eb02aa3a2c17a81591c4a067401b83f100de3a3c3698475039e00647448e91010a24220acc003000a02c407d815500ae21241e6929c811f018c00280030cae19340588cfd19fe055c033815e80c7001400186570c9a02c467e8cff01c236f40318e8d011e055c0338e55219a056c2d48e2509e2152a047c0631d1a02d40598e89016220946fd80e11b7a000c3268659003a3a4c67e8cff18921b4c62c808f088e112c74883ab0b0e476473885df01961f2c0e28e2501ea015c01887a1045639f46bc8e868197000c0598291053e0a5c73e8e87044201644218286811f312436a86e10006193432c8cfd19fe3ea46c482911cfa01645e14063816a02cc74480b1104a37ec0708dbd0006193432c801d1d2633f467f844f00c639c40478c631f520714148829f1c4a39f402a8bc2811f02c405980b5104a37ec0708dbd1d12001400186570c9a33f467f815700ce39540ad8e25011e0a7c3af8e7c811f0074749844f0385018e05880b3016a20946fd801d1d26113c74480e11b7a0014001800905463ea436f80630ea616a45f1824d00d315340ac40639d2a05fc86640098006195c3268659016633f4148829700d10016001801d1d2613fc0048e8d00c6023c6de92a10da61b747dc8fcb0ea61d446048e8f0a12145c74a8e55000a288c7458e71256a03fc71280cb1cea07ee215854d0abe05663dc8e908197166c14487351d21023e03180091d1a13fc00e8e93018a036c07080cb1d1237ec73a8e8f00fe113c28485171d2a39542cd805d03ae023c5ec8e251d2e01240ac86e31fae1e3451185331ce2136487941598006193400e8e9319fa301411f81c105220a5c7388e871fd242da031c06301c239d40658e8f0a12145c74a81611ca9032e0048e8d01b637ec020801d1d26113c27f8c090ec21cbc37080ca80c713fc0048e8d003a3a4c6de815900c63a3a0acc5090a2e4332004c01d1d260024045c47500f30fcc74740699e1e3a1a014d03b1b79002627f8003003a3a4c01480091d2a14242868e8f1caa01a42058dbd1e023c0c0ac4069800601a4070808b1ce901a60ab80031b7a056c71280f5097d002601480030a3a01a46de800902d643340b48e75063e1c0471240698a3a000c326865900d20fd428d40698006193432c831f01f6145c03c922a801300a427f8003003a3a4c6de80691cea166c0048e55063e03ec28b8c911d1e015c78087570a661364094400980d239d40028f030db240ea002c0691cea075c27f801d1d2603143e18005001101a627f8003016a02c405988251bf631243698fcb00d239540acca2303d639c2034c003063e03ec1048c54805313fc00186570c9a196400e8e9319fa33fc74580691bf6393473a80e11b7a3a2415d80291d2a05640ee81df1ce2395428b8e8f02fe31243698fb91ef6208c1d08e910b0e1214223860e82ff055c0b492451c4a0bcc38c41599b7a00d403f80c520a500a67458e4d1cea3a2415d80691bf603846de803500fe031428680291ca9022e0ac8e2501ea15c2034c01d1d26036c06e8dbd1cea076403486fd1d2901a6284860b1d1d00262cd816b0c2a4c7a001c01d1d2603142fb8e95001236f40348dfb01ba39d42cd816b01163a34001820102fe07ec98f8e8b0db207648e9420199fa33fc23b847508e63a5c7478e910a22145422c901883f701a46fd85f71d2a00246de80dd1cea05ac00e8e930b363a240bf8c5d0c4e307474b417f800613fc0458e8d00d237ec06e8e75001236f400e8e9319fa33fc00280370072389473e817f1d1e1f5472a85190a260e220bfc00309fe01a46fd80dd1cea00246de85f71d2a031428b8e5503ae17ba001c08b1d1a17dc74a80091b7a01a46fd80dd1cea05ac00e8e930b363a2402d80c5016233f467f81fb1d1e11d40bf8e97057a189c74d82cb18ba1ddc72a8003006e00e4484876b2192389473e8e8b03aa03c41928e71075a1e842ae810082ff01a46fd85f71d2a00246de80dd1cea05ac81d801d1d2601a46fd85f71d2a00246de80dd1cea05ac2cd80c50db21c4c100817f1d15080605a86b11f7604fc2b18d2e83f7022c74681c98752320a045c5f71d2a00246de80691bf6037473a816b003a3a4c2cd8e89011608a436c86dd0e261d441448e9105de02a41014069801236f42fb8e95003a3a4c05881fb1d1a07240ab90cd02d233b47128e8f0a2e01a20e4c1fb1d1a07240598e89001236f400e8e9318923ea436986dd05220a7c14b87530ea239f47438afd19aa3a5c2ef85f10e463a420fdc1c91d1200246de82011f520a4414f82971cfa3a1c02c81fa854311cc7484201839200246de85f71d2a007474980b119fa33fc0ab90cd02d2)) (q (ReplayFast.packedGroup 6 0x3c3428b854d056207020bbc1771b7a059e03e816682ef04b407381f5003201ac0cd812481cf05640b381891cea05dc72a81d7031636f402d8e9301ae150423a82031ce2020411490031d12000407382bb1d2e207474542299b7a001459f42039b7a001412681ed1d222cfc0008471056a030c24882019d2e0af474441719bc230220a7c001088e053a0b3c0190249036e2c6854d000a36f495086d30ea61ee47488489245e48d42ca40c5874e11c487b8427056a18342ef8ccd1d2d00a60028f0100523c0c73a8a23085639c200cc0db1d2a006474980c502ce3a3469f817f1d1e105c0b881cf8a0205840b98e5482ff00142008dbd25421b743a8817f03870a240e0ceb31d2105c606d81671a7e3a340628e9500323a4c26c800502e23a3c2008dbd25421b643ab853302ff166c73a848d1ded05c60b38e8d01b63a5400c8e9309b200141ed8c09082e1d943ab85330b3639d40c2815e82cf031406d8e9500323a4c26c800107a20f3420683f31b7a3a3c08a80a7800a312436c86dd0e261d4405385011caa1ca473a859b155e30b4738844b0b0e3a42053c00518921b643ab86d31f96023c2998e910b3639d43948587014e3952062c01901b603147478c3109fe3a5474984d9000a00041f28dfb02ce3a341e6840d1b7a3c040478f030eae3a44299859b1cea079c2c382111ce205c45118e5482cf3024020844f060903166188e9309b20014000840107e636f47468d3f00764a8477083e50daa3a4465a8717018905862808fa51ca9057e0f3928c81b7136400c8e9309d613c474680db088e057c6de84ef064d057e002803b25421b5438b802702b30ff474740db89e23a3400c8e9309b200141fe8e8f074605640af8dbd0076036c950415f89de13ac193415989e23a34000814f889e04561f28dfa81c74a8422483a501b7416c36a4019880a3a3406d8e91074a006426c80050002103c74a83e51bf6010422683c50eaa1d747dc86dd189236f41fd8bf31d1e2ba472a40db8032000423f84b2819710846fd40c5874a0f12053ca231ce1028e280808f910e3122036c0d11d11006622380191cea01b41e88e8d011e104c6de408f9d2a111c26c803b263e1b5438b8027087d01b626c841109e236f474680cf007600141fb806f1d1e1b5438b80268033111c26c800507a23a3400c841107ee36f4747803b004e1d7436e80751d1100666188d430d91001600c8e93000a39d42d5806c80d316ac73a4063824a048407b84f480a71a5c784812505323d1a00cc0051cea055c000801900a6018c6de8f1d1941018e0298019000a39d40ab800100c608442d7856b1d2a0f94071406380a6001473a81e50a9d014e0318e8f08ea00640028e7502ae000467e8cff00da1664047807900d236f4051805302ae00040028e7500da023c03480a3014e1ae467f8cfd003201e414882a91d12480422a408f8032001473a815703ca078c194808f1942332c11985bb024a3892047c0051cea078c72a81571b7a43340ad8e250a860492034c06d0b32018c74784750032001473a8157000233f467f820700f236f4069806900a73ec430e82dd1c4a111c00f805302b612847468e550ef60e8c0a7900109fe0f72034ccff19fa00040ab80051cea0064036820700f236f406986b900c63a3c23a80610552401c0348e7c80f332845d18cca80db001473a81570002079c1084069854e3a247e88e8680c7100400c80051cea01a47128fb1009e10846de806302ae000403681e31dda0454108406d800a39d46de815700021b0486640699b7a05a41fe8e9480c700640028e75000233f467f80631c4a05a416c406382ae10842308463200e078c1f890cc803b003c0a9401980323a3420680191d1a001473a8dbd04d2016400e8e95219a05a47898e24803b129400ccdfb003236f422783430daa1b846028361054500666fd841508023a546768e8e800b00146de80191caa058400e404b889e1fb200cc0051b7a00647128167003b105474a4019800a36f40ab8ebc800b07d4035816b070e3a52001c44b09410006001800500c639d40ac80011d1a00646de808f007601b40008e8d003a018c00c808f1b7a08a436c87130006001473a8159018a012c9848be28097012c6fd80631cea01a473881bf1c4a013c00180f500024a94807812080d30004746801d00c600640478dbd04521b4c3a980031d2602c407f81b70e6a01a2025c0011d1a00740318019011e36f411486d30ea639d40018e93016207040268e711d2203fc0db854d0f71006600080631cea000c05880db1bf600640e081cb1ce2389407f8fb7036e01240948767031634fa00cc0011d1a007474980db1bf6113c7448003000a018c73a8159180a1b7c37284230ea23e3474b8019193207ac7dd8e551efe39c200cc063072d00261ff8e8e800300646de800108163a52000c0191b7a036c6fd8e89000600140318e7502b2007474980c50162166c02581c1009a39c474880091f6e11cc76d833d069a00040038f9b1d0d012e03c80191b7a036c6fd8003000a018c73a8159003a3a4c5fa87150ea2032c02583a907563a3c748844b1859032e00e8e9300f2018c73a8003000a05645fa870f0dc2166c00c8dbd01b637ec74480c518420234065844b07563a420acc1d903ae3a2c64c8e548097036c6fd80030c9a196467e8cff007e) (q (ReplayFast.packedGroup 6 0x10fa024c08d1d1a000c2cc8005000201240798e7100d236f401d806b1d2601d436c8713095a16ac1f28e75155e37ea035c0691b7a01240798e71004e3a3c0468e8d000a062c95084770da63a5c7e58c8d09fe288a034c0490006070404680f71a9602aa026c3fb1d1d0126096804d1ce201a40358dbd0092450a035ce75011a3a340e08e9500061664002806b0082066c36c8713155e37ec027812080d3023474681c10006000467e8cff0b5a079c2d585a31d26053c0348dbd03f6062c6fd84771eea0f9474b82a918324a941e080ba80d301240c28120809b04b404681c1000607b439a8c9b02023a446a5854d024a01340cd8049025101360468e8d000616642d581851d260ac46de404180764c7a013c08d03823a540018599000a010426c856909ea03dc0138e550a0247343c58fb91f96208c51185e71d21009e00180410ad202340e084f501ee34fc6c284d91d1a166400280010e5244a473a8e7125d605cc6de803b019e01bc36a86d90e2e1c4c0138aaf088e0452020c04d1bf601040458e5480830104000804d1bf63dd42ff80030ad6070474a808d1d1a001428084ad1d2611940b880ca809b010400180a7095a3a4a020c08d1d1a001400083e51bf60134748844d0082395485d8dbd1016312404786d309fe1d4c3948c431cea07c43144041809a3a4423c800107ca37ec0468e8d089a01041d181c11d2a000c2cc80050a0230a460887610eca153438b8f030eae04941e38a230a6e39c401280f3020205140dd404d80020f946fd80a71d26070474a80030b3200140268e550a0216ac73a806901974a5c73840699aea2aba026c0a71d2602347468003217636f42d581f10ffe39d40268068814f070474a808d1d1a000c2cc8475029e03340c584a11b7a1dec85d900110d63952046c1c11d2a000c2cc800500020fcc7478061011a3a4c5bc8dfb00fe029c7488479019636f462480c7011e1b4c36c84ff0a0205843898e55090616ac0f88e7517162abc738812b01860e0c15a85e51d15032e04680ca814f07040468e93080e36f45bc8dfb07e63a3c02b8e95000a312436986d91f961c4c3ab80a709b204a407880f31caa39c42808a22814f070474a80030b3200148e685331caa13fc07887290e6a0722046c3f31d1e070474a8005000211d405381890ef61ddc36281671d22073c6fd8c491b7a42ec09281851caa39d428081d70119073e22c83e483130fcc74780a71b6e11d402b80030b3206246de80d30942111c1ec41c99ce22abc73a418987e6029c055416783823a540018599000a4004362882309fe14040e78e551b7a1ca46248e75031237ea053c1c10002029c1d580b71d2210ec6fd844b03f610346de40a789b23a3c101840d1b7a034c0e480d303823a5423a80030b32059c2508dfb088e029a101c4d91d1e070474a84750006166400284ff0a661e2c3c68fb90ef6208c748856f0912291481784471bf6033425041fb800a312436e87510daa1b8406380030b32128423b84731d2e3a4426b8e8882cf2de4749800107ca000c2cc80d302cd0726114877a8383000c2a185490249062e0018599000a053c95090610fcd05de2038dbc82cf111c22c82a1094104e6743812392ee3a22073c4071d19032e2038e92814b1b1462440699ce2000c2cc800518c6312474986d90e262abc03440299892031c62f4019954a0f8a001c0290006000400c845707c9006600c80a51b7a02ae03e8124814b000c6fd800518921b54370802908fe00040528e7d0966111c6c48e88814b000c002802908fe00640008055025212cc0158447048a0a447d4408b81e24a92014c019011642ec6de80291d1a3a441d28003000a0fe47478479014a37ec624844d011e1b4c27f8753084a120c0f890a4814b013c00c808b01e204a2045ce9100523a3400180050002395420783f908263a547478dbd0a0200ec04788231bf61d943b483e51e061b742238a23263e30447388e750a9a10aa03acdbd000a01ca014c4050007006474980e71d2a05dc74680570006166c73a8eed1caa3a4c0738e950006166c73a81771d1a001403a8e8f0a0210346de80291e0215347818a231ce2157c7488c11011e111c06540759d2605dc746800301ce3a542cd8e7500ea123409c84ff178d01d600280ab014a11dc23a8473092a125c74b8e8f1d223a241fa8dbd00ea1b5436d86e10e76135c16f86e91bf5000e0bb8e8d1d26006400181671caa022c091416780ae3bb2091c1771d1a039c74a812309fe14040e48e8e8247000c0bb8e8d00ae006409c8e8f0246076c8798e708273079c0bb8e8d00ae3a4c002800107520fd42468dbd01a6030c15a8aff1ce203cc38c82830061048e0738e951d260014783808d0da6048c6c38dbc8247000c0f38001030a0842001c167000502367dc8fcb07ba005c09c40039d2639d406b81771d1a015c07380051b7a06246fd8123189202340cd86dd03e21d442f58e9108e6000a0c4c0d7000a00041f2844708b23a442398c0c811b035c002803518921b5436c86e10e2602347688aaf088e1892091c019000a048c1f688ae82ef05dc73a81e70312061494641898032039c1de81771cea062472a8e93000a36f420b92a10da63f2c3a981fb1ce2288c27f8db71905062639490bb157d05de1de80e71d2a3a4c00c859b02ee395485d8dbd082e) (ReplayFast.packedGroup 6 0x2474880031c4a102400b801309fe1434411804b1ca9005e2048e8d00123a4400285990b4a3a4c03584151b79004e2078e8d00123a441fe8e8f074e11e40028e9301ae112420a8dbd2542329436986dd0d8a3ee43a987510f72109c415854d0c0a3a5c24881d3018900260098dfb005239d40018e25039600f4004401380263a3c1fe8016802700a473a804908ae3a4c06b80031c4a009c7468043000a018423a80131ce2020407681d5037e01fc3b583410de61c2c518407f8912000415a80c303e63a2c028c2bb1d11004e244804908ae3a4c23a80291cea035c22e845b002e00140008cfd19fe07b406182b50d3e169c12684ff0a1a39540eb80128093122401e8e93005239d40138e8d002e000c712804909fe14242868e8f1caa11d4614804b9e0a2c5a024c0291cea005c0018e2500923a3c770901b0a9a0ffc73887711b7901260248ca11b79012601e8e9308ea009c74683a300c200a473a80d7000638940218419000a4a8465286d31f72108c604866f009216641268e71010203b40ea81bf0f9e06a40d386bb1d8212f417585bf1e810126002803d1d26009c74692a10db21c4c23a8061005239d406b80031c4a000404580c3056a0124738855f0b0e165c220802d00460ee430b81bd19ba026a024c08103aa06fc2e3403d881e005a014c017000200a46fd803d08fe115c07b403d802e3a4c0ac8005004e3a340248dbd25421b14069805b0096005c00080511caa05f401e81e302a639c4040807f03ba3a2c2448277071a336203fc4750002400c15a80c309160802028c475002e012c00280271d1a01246de92a10d8a034c02d80010b52093413b8e71056a02040ed90028097009c746800500961b4c95080491b79012e27f80271d1a005c7dc8c090a123a3a024c415002d00a60138e8d002e000c712802909fe01240c7807f1d1e10447498009019a113c6048475038a4004738877b1b1e093a024c029010e005c6de80c70a1236f427f80271d1a005c0018e25000a3a3c29f86d31f723f2c61480a9248217a2014c003002e009c71280491ce2071400484111b7a3a3402180050052111c08a40498262005a013c0170006389409c8dfb0252009c00481cb038a39d40988e70807b03e40d040278806005a00dc3f51d19005e0018e25009639c4076803d1bf63a54002800119fa33fc00b844708ae116422d845d1d263a3400d8dbd2542034c36a86f50e2e06fc3fe8e751d1e079c80381990a2e009c0bf855701b5006e00b803d1bf6116474684571d26111c74a80031c4a33fc2008e8f0ffa1d543ac8fb90ef621ac6048c2d1caa13fc73a81f10091005e01e8dfb000202740018e25011a3a340218489009639c40768081007a37ec00280010522027c011804700a210f48ec8dbd1cfa15342ef805b0ee239d413b82b504f63a1c10b82730e5a1b1400d92a100de0e8c74980171d1d027e01e8dfb00020262046c03d025637ea025c03d1bf600040258e930912157c0f680c3056a1cd40dc801f005a03fc04c809711be21542238291103a3a5c7448477013d01b63ac877b1859012e05c803d9d2a000c7128005007a012c73a80c90396002423f806d1ce2157c2c88e8d09c21ffc72a80eb1b9a30542cc84470e72093433a8daa80db012c73a80031c4a072c0048e9501da075403686f70f7e02ac746870f0b223f047bc406d8e220232025ce9500063894002806d1b7a031c624804b1ce2071424380e70012029c746404b80da36f40028e9500fe3a3c62486d90eae1b5438b86d31f72000c712855f009616443648e8d09fe13841d18c29219614d41e4847d08d501fe03681e7000209dc2448dbd076201fc738855f25a206dc0dc801f050a376a03fc3b1000638940e2814480db104c025c0031c4a0744004401787f601b46de4009809636f400480031c4a005c0768e711d2600f400280ef0051005e0018e25007a00140258dbd002e3122025c40d0011005e06587ca80133a4c7468c050dc61bdc800800518c636f40018e25007a053c74a801709be012c08b8009180a1b8c3ac90010dbe113c03f80610746302411383c70d7619bc11a82ed1aa5012e0018e2501d603b472a8e710302143c76c862d1d1d005e60286e30dee033401e804b002e04620a7cc050dc61bdc06684e11792005c02541458006389401e8005189200a42238ee10b0e15340738e7082731164095c001087504a61d584ff07e2102c2018e8f1b7a3a4c06982290ef617a40028f011e0611d40018e250002288c95a8e711d16161c40e84471d2e0d1474440e7800638940e280ed0da61b5421186e101ce06a208ac0031c4a39c40e28dbd018e00140008e8d18c6121c7498e9508fe03de2d884b281cf000c71281c5000207747458489105e04e2065c6d51f3a0d7408b40b99bf6157c05c40ab800638940df80ed000a3a540558bc901ce36f2046c1d5000a023474440ab800638940ea87d31d26033c2438e8d0b2215343b840a78a9a1642046c0d503f9022e0018e25000a07c40f381ed1caa39d473881bf03fd01d68aa803280d74a84830828880d302142398449204101260bc801c804f3a347498599000a36f495086dd0ea2070a001c0030382023474680271d1e012472a80f100d23a4c0a7806b217636f40fd92a51bf501ae2b48d8509ea34fc39485b303e21ad47b24069804e))))) (q (q (q (ReplayFast.packedGroup 6 0x467c662859f0a0e1414164847d03be07e2025cae325160092024c047158200a4558852115c6421c3ec878122962a7c5ba88e11bea25e2023caeb22c62b8c0238ad915d616dc0148ab10fb21ea418a8a9f009214bc5ba88e080932b8c0238ad900522ac457585b70fb21ea418a8a9f0ad612b43c987810ade2b347ea84b9077a01242fd920e809300a45588ae3008e2b6457585b70f520c5454f856b0aee2be4256823b061e42cc2ff8f94808f2bac0238ae3004a458c3eb8ecb0fb21eec11d8f9519520bcc6df8d6f15f1011e57180291562167454f802515d6458c3f087a30fb21e4c3c0804717822be2023c01100522ac42958047077a440c7ea84cd1d021fac25580ff06c6473c486404780522ac429585991a560e6a014c029006608c4571916d15d5010678c823a807b2f0401240298ada19747ca8ca9101e2be401e8011005100f67d687d71d9608ec7158aea805300945714027829a03ec78b401b8c0e425a009c04f2271002e331877d0bb500260f2928c800b15ac01940038cc616d2000c00100060fcc7464003800638940058e9509c200140098dbd00123a44000803701c60fe4749400b802636f4000800b1cea0024748800507ee0fc47498e8d25421b4c3a987b90a9a1d8a009c4010003006c0098e8f001639d40048e910006389400280271d2600047798dbd006e034c7744001804e3a4c00d800b1cea004c0f18e8f00123a440008cfd19fe16640148179007a37ec066844b1dcd00f6650807908c23a7a014c0271d2600247488e8f08f200a46de4027801639d42d5801b001639d400981e300123a4474783a70006389400280011de608446de817d006e3a540478dfb1046174c5bc87650e2e3a343ab87fd09c2111c03a85348037002c73a801303c6000c00084ff00363a540138211007a3a4c36492491a6614f46c8800b1cea078c00480031c4a000486b81551ae2007c7388cb3038a02646fd403d9d1e006c74a8013001639d40138ef31b7a000c712803703c613fc0048e9108f20014069802900de147c36a8f9d007a05546b880e91ce2071c08c403d9d1e004c0058e75004e3bcc6de80091d2200140018e25006e034c03786d30daa1b843a984ff00823a3400081e3042233f40a0803d1bf62b2c713844708c6310c7859214807b002c73a801303c63a3c0048e9100063894758844b1ce2496c62140279d1e006c27f800b1cea004c0f180091d2211e467e8cff0b3216ac74980291b7a05e40a98433004d00a60058e7500123a440018e25000a00dc069806b00de3a3436e87510942111c2258acb1bf5009e00190c11d2a002c73a81e30012389400281531db245647388dc1121e22ac48181a311d5006e27f800b1cea004c0f18cff02fa0072009ce8f001639d40008e550036004c2808e95031e1b02009c0131caa00247488e8f1046000c71280091d220e9c23c800b1cea00140008cfd0ec21d943978f03084e04ec51192b50bbe0c1c7388e8b103a39b41988cb706960e5435789bc8037395474780091d22000c71280051b7a00dc00d80271045006e0148dbd0026395474784ff0a023a540058e750b52079c0018e25006e00247488e8f074e11e4002801b1d26034c03786d30dba3ee43a9875121ee310c213803d0945006e747800b1cea002474880050d92006c2a6845f188637ec052876e8053000c7128dbd006e004c72a80091d223a3c23c800b1cea0014746802909fe140474a85a900823a4c364854d188630e43b74041801639d40f380091d2211e400292a101a61b4c36e8ca50ea61d4439187b91ca200f6302854d23d23a5a00dc00b1cea16a400084830965004e0048e91088e004c749801b1d1a11346fd8ca11fba09a2014c0431852009e3b287691e061b747ac9240803739540098e931d1e006c6fd817700123a44002840301463a5200dc01316f23a4a009c44700123a440058e75089611246fd8acb1d19002e0048e91001611e42398e8f1d26004c1f78e8c8027004c0048e91001611ec74b8e950006389400d8dbd006e4c7c36a87170da6316400084e1074a0f14223844d083a106c6fd87711ce207b460c8e871d1235e48aa8e7c80370024748800b08f23a3c239803c8017006c74581d900263a540048e91010a000c712800b1b7a00dc06780510081002e00d8e8b004e002c02880468017004c74a80091d22000c712805d0016018472a8e8f00923a4c1fa8e8d09c21124014404980c20132023c01b1d1607640048e91010a0004517876b0e761c340248dfb008e025c14886ef1d1101260ec80031c4a0014111404180b63ddc98f403d87f63a4a014c0091d220e940018e25008600141e287550eb61d4c0508425023215340df91291ce1009e06a8e888037004c74a81f500123a44001800103e6006c24188291d0e009c74683a5005236f40ce805b019e010436986c50ea6207474b80830fba07540eb854d1ce239540f480f907063152014c4130035009e00d81770006389401b81f30002006c24188291d0e004c74a931f0daa1b845bc8dfb0396048a00dc0131d2a000c712800500023a4c2cd881d1d2e006c6de803718ba189c744401b80263a5474980d700123a440018e2500363a3c2068e8d089201b422487fc8037000440e8e9703e60024748848d10523a1c74486272106006a00bc7e512121cca009c3fd1d1e) (ReplayFast.packedGroup 6 0x45e19a928b05ea0bdc1798653098a1a744898835210a3c240f386bc80bb1ae442486970d2a0bd417980ff1226017408ad0c7195e140a07fc0ff05ea0bdc08a8117023600c41d88bbb0241046e07f82f505ee045c01883cd022e03fc17a82f70cae133c0184117986203fc179811500aa161208ac1150486045a08cc5f51b7217e208bc115098a0c4c07f82f30b09045607f82f705ea00c4084c3cd209503fe07f853b1a3a131433c865d02120f543e640ff8cf21a1c68985c30b8203fc262865d10fa045207fc4c5029603fc29d84f50d2e3ffc33c837d013d04562fe868705ae1e841eb8120821b0fd420588928213102433c814b021103fe0a5867901fe04261f9889281ff03fc29d812481ff13440a58679070a150417b91cf175e0de470140fd8b12186467440098a9e002443340fb98de31c434f40f983ce399a07bcb070ce62ee2077c221043e211479240ed99363adc89c84f681cf212c1a840e3862a18d410240db873a2df47c740d78056007c79e885e81ab1dd422840d386be274203ac025143d015e03a826f00ad01d603a801906be3b1203ac075004a034c2928dfc81a701d40128abb06be411a03ac0570a3a01d406983711a660cdc710864b0a9e13da03ac0d31ad60dc403a826b23163e847098f9481a743ac2928c8480eb015c08f83371ad609f42a7823880af273c02b823b06be2d5a02bc0d300ae1a1406d80d70d6a2eac32e85690e3a009403a866500660a948ce8c8480eb1a1435a8bab0b72021c76b405781aa16e402b921907c214a43328075124619fc76b84bd0c61036e06d80d501c60a5406980d70ad2197435c80fd0c0217b46b340e380ae034c01280d501ae036c0718a190a52486446640e38ad20d741af89530a3a14a433288c3119a086c33f849f0355036e06b80d304ea18047c440d581aa035e46c835f237503562dc80d30a3a15a45db867f1dae1f643eb87a91dfa0bfc05140d3922e009446b835711d60336345800e80af015c124857312a2034c90c8b6a80af147469980cd1a7e3c5407980570241034e066851d1236242c2b980d501a625042948bb281ab2e94294893281a73eb43ec87a91a7e0ef492b8032819b1474066851d1a8609242b98951122e3eb43ef91530bfe227c5b540cd9a86242a065cfbd0475032615b82171dbd0316181808080c7018c27e40b98cce472a055c10d09cd02a607f8236814f13241f340a586720cfa051c02915ed028635c8ca2813f36141f5409d80723e04222409795b22b4c56d80970049026e1b19276812f025c11d915b09ba42d204bcadb15a6026c8ad80970bfe41cc56e8d91204e05bc30182cf0d05026e569802515b5025e56d8a9717822b743308097013608ea04bcad9012e180c303902715b9026e03790b4812f16e42ef867f08a60102028cf67052245646b5837117820cd4135827904fa186c13883990a9e0e5c15986b901ba078404b821102ae241404d803315ae025433f87d9108e01f43c987bb013e014403e819f06b2027420491e0813f3a147518eab22ea371a04ec93d0aaa0c7465f823b06be277a04dc1571ece186c1488a491d0a3a8c75582bb20fe01f46e3409781ba07841088ec716d901261e88c31095a2f14024830b098e48847ba408f950a0d7c4ce408d9196289c0888a4a80d702342a1806b05fa2b6a035c543093a1a1435b8bab00d6021429d851d011e025c34286b71756021429d842d06ee0d7c4eb89b524ee3e8c20f8a06812f2bdc5618a79154212f424c879c811f1adc721837d1dee0e72035c0850a8601ac56d81f712f501ae04285430a76151c28e808f012e07dc3428a0b123e1adc5d589b5093210b4679837724ee01aa04bc1f516fa1c6a047c1f516fa150c5a3408d8b422b3a042c547010a022e04588b8810b151c0428e570101022e1af8080810b150c2a3928f0a8e1474042808b0d061f643d4808106ae42346ad806f11e1022e04282310a8e0204045835d06ae231c7b388ee8117151c29d80850d0e003c01240858a76151c28e808b21de23dc2b68547011614ec0428921010219741ae880f1181022e2a380850a3a19940448081011a25041ae808a811b151c040835f114222a42a3851d0ada0f442ff84bb1165022e32e88fb1a4a2322044c66523b5021e1188032810b198428e867d0fae3b2c29d8547010a446c48c4085810e1474330867d0fae3b2c2a38e5f2236022449c86a102360094350808481131a842a183b2810f1474330867d0fae3b2c2a3911b126102162a185470a3a1a0c3eb8ecb010e021449788ed002246bc4944085810e147434187d71d9614ec2a3808911ee23fc72f808511f50226043851d21dd021e2a1851d0d061f843d183070a76151c48e88fd101220144958945198a467c1648ea71e56167c24d8a3306821c4c8168f9106b60daa042c53b0a8e0222041c92511f2438449a408191b601d603a88dc80ff3594263887f00263a0203cc56b169d01d6471802500ea2f04472407591c644bc470406f80220092036c35f154101ae50389e3083e26d2030c84b069d01760da848080a30f2c434404d85663a6404a827d0061012e30385d48093150c6a1846c808f09e41b9835280532b8c0238ac100522ac429090870fb21e040248ad91aae009418387e10f461f5c3c38665096e21844bc890d05a6042419b804b15f2)) (q (ReplayFast.packedGroup 6 0x43e02986ba821b014c801410980a60b82081c0531ef9036e06d8d5c81ff1244358813e81fb36d40c9808a81eb19346f28af306ee187c70091e681df2b441af89e481b70c0463740d78d260e7205ad0e7026902b6166882f18f1009e0dc81b7003e009a053ca0b140e181c50740a5877a3502050c08503590176863881e80a7014c86d87d90f760174668881b00a601bc86f405d904e0d7c428405580b2003a029c83906be219201ec03d004a0d747d687d71d960a44509906f00220c3a01ec03d2331011e63d8c6d0c4e3202018c567101d00be33a86b70b022c2c674820916f9009e429831106a500262ff81148007014c1ea802f00b2002401280312422048407a80f30006340c216400380624844017805307aa048407980f500b2002401285c9004e000c1e683bd18623c542168d5f107e09ac5248363008e00942e487a720c5011e765878f0d4a47dc5fd403180b20024012805307aa0f342b28055008e00c4077842c80ab1a5c34e8059001200942e480270006014c1de8c31055a09ac02a8f6705662b2c1ce8a4906c6418c89d87a71fca2fea02ac6970d3a0acc7138acb0985011e02984f30aca15a434e802700b200240128c31008e197402c8c310a7600bc02983cd00120094013869d0d2e15a42b284f307aa01543268231077a10b402e82630aa101765f787a70f1e172403d8a4900ba09ac8fb8bfb06de2fe202ec50310a60d541b19245043a24da02ac02b008e035c02a8ef11c35011e21682810206386c6b980b521d1009e0048059004a014c1ea83cd00ba131432e8675004e1a742768031008e0c84216404780b20024012867500a60f3432e80d70859009e35b805307aa00bc32e9211025e0282004c009005e14ec01385651a662a7407680f51a063812013c02700122d6c02983d5079a00bc29d8c3100b2131470282811a9a214c32b864906ea0d5492291f0804f00241908e048013014c00486750a76131432e8059005e162c013851b07ea1adc2bb83d5211a011c050821d218e0e446c040a1824203d478b4047898a1adc33a805307aa0f3402e8c310cba0e641cf929506fe2b2c4de8e611f8e3bfc6f6921101ea00c2004c05307aa0f34017853b18620164148861b008e02849088d330a1642340198e051bfa14c442180ff00562a9c131800900023a842028e391b8a029c6f5810f2081028602984f3020a011c30d8c3107aa0f34017805d0a76016432e81210e3e03d40799231115a197c285908d006619fc11887d91c0a37f43a08355107e14c41529059072644d42028deb0145011e017853b0ad215e42ba80ed0142011c70240559fc2441c1474053a09600bc052805502421d7c02c865d00a63c5c190842d013f00947024053813e412c017853b014a015416b8231020a01646c28d3f21a630c413188670a9e00240578f0900a62f342e88cb50159027e052874704c61f8c6c2853b209600bc0528055024203c407982d70ebe08c486980591a7e30c4433854f001202bc029809f0f92174465a865f1a0619fc2e48b6716c60b1c5b440ad80da029c1af91351301029e0408097014614c46f540a5a1a61a74618904b0d2e01642628d850a7634fc02e865d014a3d9c2c2406d80da26d2052c2b308420f9405a80db0566045c1f284210cea130a017c0a521a61a74618853b2096403c01780a7023a1a5c262892d00b20efc670888b1e260fa41dd851a814f4794770807d082d00be61880a5201e029c01780ac814f029426a833b014a412c8698a2b014e0fa434b8d850a7630c462880a521a61a7402c8364815b17f42e180ac814b043408480a51862016434b85fd19c22b2c0f2850304121a3413d80fd071d0426084810d814a17f41e684c5125a19749088f0b023a00c405285fd186209fc2ec8e0a815b09fc08c40a5986202b4019842d0a7630c405680a5079a1314496883f10a621a4894827d215a08e40ca8d1e815b02941e684c5125a02b4429821f0472042634b90ec815b01741e684c5125a14ec32e80ad1dfe00c443e8143021a4a7a056c53b0236050c08e855924950296052807d079a222c19d907a814b0fcc0528377014a19d4262853b0d52146c496865d137a0ab434e921118b63c4c5e540a5986201640f980ad021233040524109879a07cc0568109079a21f413e8e3d055a1a542bf8fda82131314496805924221a741568cb7068e0b341c7827d1c2e00c2056c1f3079a13144968059081a02b47e287310b260cec660907b01ff03bc01840ad879a047444540a59eda10ec41482aa80bb0164342868b0d0e30c4344869121a6466c0568cc10c42003202cc12300b2029427440598a76016407f8679098a1974908810916e21a74348805c8247016407f8679098a19740918d1302524844084869d00b904a607f812300b21c7c68941238a7630c407f84c50d121a4427a919b015a2fdc0064117845a082a08ac56d20e901762e283b50459016608b805900ba0bdc17a82f301fe14ec82581150245045e02c82f705ea045c0da81212131048e6e7812080b3016417a82f71cdd046e1e6888a80b30bcc08b80590b09017607f82f305ea017408b853b0229045e26285ff012a0c4c02a82b2822b008c2628eb70d3a0dec26a8d1d0ebe082a02ec2f500ba14e42b484c1093d0176329805d17560bcc07f83352516045c44c81470229) (q (ReplayFast.packedGroup 6 0x324015869b0c7a1a4c32e86990c860acc5ff829f148e231452784450b6613fc1838e45253100b600a83f3005a03e460b8c2f0bae00ac61b840904d2304c1de80c90572036402e8419253632c46c98bff183600fc36382151f061b0c02d82be80bb0ce40158c3708ea30ec0648015182e0ae402f80d918660e9c06883011ef6300c800818702ea017408640d198761a6c349864309fe1404603817b1ae207c424885b307a500b600a83f3185e305c609821501924b14731872717fe1da401640c98192197406881248193307c06480d1867634c2067c65d01462e1408989f6819331b4064865d0116027c486810b0f2a191a064c1571a620324636816902b6351464783350ed903260ab814c80bb301c0eb8c0e802b00ac00a805c80e7049463d405d84ba356200ac25d04b200ac0af8901002a1d3402e8d3119be346c5a982b70db61cec410405d84b2057c0158901002a1d3466f8d310526346a00ac24704a634c466f805d053a2d4c36d873b0daa1b0c3698fb91a620b9404f80391a62190434c86271ac2005448a87f9091e35546a88f99001611ac2df823c80bb337c5a986db0e7634c412882530c821a6402e81331ffa01cc17286271ac2124448a40738c821a64148801121c50176349928880b734e411e402da53643dc619402b881e120c02e8149005633bc20283f91aee016c0168d1080b735fc49d8c1d1b1900ae0b0805d029200ac1fc8405008a016c06480df00e61a641568fb91f92033c07f865d01a232ac963815d0db6341467a873b2196294c149831909fe177c2ee85ab00ae295a067ccd30d96335a064c0e50da63ee47e480cf19b6339466980c901a24b4c16a8cf0819f033c07fcd3b19f234dc1d18158819f4b1c0ae8d050746432c1ef84ff08fa053c68a405b829201740b0802b07f21014022805b04ba037c07286d31f72331c067816b1aa2353c65290cb08fa13fc0a78d6081cb4c7c6558cc281bf0394417405b80b601ce3698cab00e5016e16884051f72032402d8d211a46432c1d184ff07be07cc23e881901fe34b2064cce519c60e8c86583df09fe11f440f814f19e1016e7dc805b042e032469d8d370746432c08784ff0a0203a46478323261500ae1fc805d0292197434c8167025609240a18019174200ac1348339004a0d7483c82b3055a037c166857c80570b4412e802b033603940f280c2805707bc12a832300563094890412b82ce052402e8405183a18f432184ff0a360c04095815304ba1a4c09c8f4682a709a43a78c7718d231d4635893b190104e602e84af070104ae09584ff060201740a48139149232043a78d6082731a640a9888905661272095c05d0292190c04f812b02721a4c19d888110963d841344167829201740b08405008a30741b18493095a12c40f988290afa0ad40b685770066059a0b6c2b50d3219042fa836300ae0e040b3c6990c8217d41568a491a9233c469682931c1e2d44533416180ba30741fc848302c2057c07c416187f210140a4805d0b92027c5e68c3f02aa057e12e8c2282bb34ec9638d06818f061c057407380e24c7c03980c71986055c0b480af18d9056610a903e82ab30ac6178c131276305a063c0d1018e314a064c0d100e21b5436186d318b20a4c10b92470191017602e80d6808b00ec61580451825017634985ab21da01720a9c6410d32138c2f9414f8d361a4c16a81f3166203fa0a6c65d0249052e18385ba8293098c611814704b200041fc8d3101a235849698d50828f1a4c2e5414583ae045a01dc03b0072338a0a1cb7b164d050660e8d60827f05e42008415030a324c6a88d5d0a02036a09cc541250104ce30d8a491ac104ae32e809f05822dfc89781ae82030404309860517d104062548be081f3305c61785d7187d03d67f7913481db19a402540b58c0e1ef43f8922480db027c5c3402d84ba3572013d1250475007e5be837724120ddc35b80270ae6083c00f86b3161603e200fc027013e15cc09c8377041e079c325864d0f6e04040db801f005a026422180b5121e04ec0a4848307b238fc03640b58ae604046cb402783ce084407280dd06ee1adc8638f09027204ac013809f011607d407a885b113215946cf85611db203b40d9851d1b0219346f2860104fa40a41ea806d013e172433b86a10d5a02d409f81331dea2ec43028140827f2c3c8198b1c81eb0ddc35b80f51959009e0018026825704e409f86750b0204aa0a0cb5d02da2ed209fc685001e33ec04f808b04b6152c1bb81e7067a1a840af821100ba049448780dd02ba38547178da51c8e077c15d90c506da1d2c36292e68277027c24e4139813e10b4190849c826301ac2a541238bae000204fc09f02462f0403a41238d6e0ddc091864f0065048e35b837724ee048c09590ed062e0e7478480f482571adc585906c825327dc1af80288247048c04fcbc1013d048e1bb86b7073a43b45e085810ae600945ce905503ea44fc6fe412186764a5208dc5810a95034e0698abc822b1a0c08a80570cfe198c332811b06ae004459e411b8cfe04543318665157904565e0811500b219fc3318fad14be00f45ef4115822a1a0c33f86631f5a2f045ea411584de3eb433f86630aee24fc34140278d6e19d479f83770b022c2c2c581b722f2009a029c115214d005e02980168233014c799411780a63ed208ac0530d7d) (ReplayFast.packedGroup 6 0x5c3438037801e15b41e8802d00fa0ce42a38dd51456047c1e784f5016e00d412883b71cd220dc7ba81631a7a10bc38380ad0be9005e2168c310d1600dc00783d10a8e403c00b4037805a0f442b680370a8e403c6ea80b7006a3dd48a0403798620332016c5ff0bf61a543478c31006e0cd404f802d007a00ec5ed8be50202225201dc03d013e186c19a81150fae3b2c02b803b02023afc2a3800e8077027c0698bdd1cbe2f7a016c09f022a1f5c7658039005a034c52e8e5f14bd00b604f8335022a1f5c765802d0c0a225474e402d9c562992005c5bd022a1f7c36683071c26181478f8b77042e002c06c802c8073296c530912f14c500de2ff849c806b0f44618807b065d00b613686ec8057159c003401d80023cea00bc0b7215a06b200ac00100f1004e0248348800f005c1af8ac9002e0d7c5678015000e004c012401793c6005c01289da802f0054003801313c500561ab9130802704543eb8ecb0fb21eec179801313b6027c03780ef13be35bc4ee4013822a1f643dd835f1592027c0378d6b01de08ec13585e10145001e4cd835f15050006000807d0cba0494000807d0026001c32e801509fe099c200825f1ac235440918522802b0004009851d04ce036a009c001082a00041338d5c800f001c1338000800f001c000863d0cba190c20084151aba004c12484ff0a36036c0788126802701f40004007828e3564698860300021a6c349865d0d32100420a840d1aa216cc72d8d5d1a9e038409f8c191a36001c0458ced18ae02bc13280fb19be0ab4149808c800f00046ae863d0cba190c04f8c3512a23abc21490bb01b50006000833b000d000600380010056004c0648015002e0074131802d199e33ac0b280c4805b240401b80710db61cec01a8cbd19720ae401640358c4e059432e808b013e02041ae86ef1d9a042a00ec017000200ac32e8125008e307406b40178056197400b8073019200ac00a80171a1a001c009865d04c633ac0a5809c802f03240008627000e00ac009801504c6005c01a801d0cba4044487846b0c8d00d648080710db61cec32e814d006a31a4808890f22da191a01ac2b9120200b614e82da800f000401580c90d260e646ac86270281000600084690002028c01580131202032400a86930cba00b415c833506760e74171813506c61cdc17486c517da2d4c0388007006e4b1489a86710e7e1d24186903d024a319a016c9011a1a1a4c19d839d007201c436d873b1ada307468a40018056004c48080c9002a000419a833b072204d40168291006a340415d82e30e6e1b140388039806e007201ac2b905c61cdc3628b5300e200dc0a68c6918e6154c184870518c900b648082e50e6e1b145a98071006e05341318c68803b19740928c6a802f00ec01b80350072102463480c71895000601580131202032400a80010572005c0ab86d6802f028c34d86930d32053407d803706ba4102009cc23067600fc32e80130146005c58c809f0086308c016851d003a005436883fd04c60552021c94502222e6200bc02d002e0644611402d80260074615802b0c82197434c8c3b082e13841808b9709fe027c02b8eb30399005e082801d185600ac61b8017089230cc0168417256e065a016c01d020a004c0158c37002a305c02f80c90572303c00b8c2b089230cc05180d90cba0ff42a08549185e093423a8c0b03aa43e4067803d0211005e009802b181e1a6c349865d002e30bc1fe8c3b032e16cc28b8ba0802f004c0158c37002a305c02f80c901b211d441580170ef6309c96c8c1d187d004e064802b186e1a4c3138c3f1bf2007461580451806010c016802b186e004c6198449074a005460b805f1846098c0c8817b182630ec603821509c203ac08c4045805a00ac00e80131866032461b8c2b002a305c15c805f01b2308c0c6818702ea30ec6078c070b36075c034402d805630dc00e8c2b002630cc22483a508e61a6434d84650192005460b82b901b2308c1318045182600b401fc14d180500b610a805f0cba0c0c5498a9901022b1c54d84e1020e027c029811715460da48964013819200ac61b8627187e007400a869b0d26197434c8cb118364b041348c13055a0a4c016846f007e004c61783fd1d6630ec27f88c5060216cc0638c02802700fc34c801d0d3600ac016846f019230dc3138c3f1962306c9608c1305260ab432e80131f6222fc6014013803a30ac1d1802b186e11d401f86990d3600b423780c90c4e30fc6588c1b2582304c1498015055a011460b82190572017c06c865d00b6300c8f7801301d203c46d3811680b7122c32e808d013e2f3406b403f803a4b04022801504d2305c064802b186e189c61f8cb11836086461582b900be036401f83fd031a06440c18c2f1806303c6038475074603ac0a2403f802a4b041348339005a03240158c370c4e30fc6588c1b18260a4c34c82ad003a1a6c349865d18763e2c2ee84ff0602300c0c385b320f2009452a402da582304c00a8269019200ac61b8627187e32c460d848b003a036432e833b075e177c22091490c3615cc08d8416803b4b0401580c9002a305c15c805f186e036434d863f0d261974134840907e630ec6178475005a00fc02d84ff0a020e2c60381e30039016e94d8c33187619741808823180640047248013018e04340788da6807f30ec00a8c13182e)))) (q (q (ReplayFast.packedGroup 6 0x20c01e8f5e802300e4014809f0016001408a8059066a00441b8804f0fc20e5c00d87a303ea2f3c68c8ba48073001450f4029800a3812005c00500720104483809f1c1a3d443eb8ecb0cc24044014800b00a618e41af8e05046227dc7b391af13e9010635c8053000a00e4020852f211901060208661000a00e48088029001618e47028231002a00ca020c0050016027c88a403980a6002c04f800506be27ec330826f224614ac34087d90fae1d047658749007227d48d781288073027c005835f005200141379123067638144fd85fd00820a047b38989046201f488e913500a20414003813d0a060e5c0c98d0f06c604b401c4053801600148a740398016027c05c80388053002c0028958803b01f42a48d168017001450f800512e62aac0298661005217f400e80410015007600e826f000e4414040400b800a29cc04b852b001500a6029823b243200a2029c09f000a2b9a028c6610a563d443eb8ecb1cee1f843d187d90f261e040028dcb190e42a487091af174d01060088e04807b00142938f2d135a12644fb40378ad600da01cc00504262c52012c32d239247d2010c0051df227d2007c0051b65002e00280a315be2214896809b150d001604f8025022a1f640078793000a00842638007098a132432a84b5001600e42fe8d4d053639040294039813e009408a87d90f52003c01982311f7a001401084c7000e196425a80cb15160d7c7ab8a088043003c0198231007a009408a87d90f52356c0378021007100f6002800b004a04543ec87a90b9e032c1de832b020a13ec27c86910a8e0152002c025007a04543ec87810f52001402880e307860c548cb862f06060102028c00500b6003c005805d022a1f5c765809f00a22ca459591af1659017600781150fb21ea400282311f7a26c2002c05b007a04543ec800f00de001400bc99506be29f2002c06f001617f434387a90b3a465c0478231000a005a02dc03d022a1f643d4800f00b6021c8cb405b801e0d5c1ad8968807b42c400781150fb21ea401982311f7a01bc88780ca8043356c7fb400f807a009408a87d90f0200240078021020a2dd402d800700ce01bc8758dcb2135016e00585ff004a04543ec803d004204141958231001e0cdc02d807d00d1016e18d813d086a016c26992928043003c04f8025001617fc02e809500ce1a1c035823100de01b42b3843500b6134c6598c9d039a0cdc7f9807d004241c2036c025001e019c035806f007a002408a87d90f02001c5ba924f06ae426c1818b3b1f6501ae033806f004a04543ec803d06560d5c004809f16722cd48978ff680cf002c0078025022a1f643d485ff066e01f403482311f7a019a034c0510449019e04f803d06be2814504912f13f901760078025022a1f64005805d0d2e019c2ff82b3175e0abc118827b014a2292033c6970016003c004803d004a04543ec87a90bfe0acc5d782af04623ef41ab832b114a268c1de82791a810176004800f16ea009404f803d00ba01bc7e1924f15ae07d41ab90eb0c22494c597405d801e009419b800b0bfe10e2007c05d0012003c0058125009231c4133872480bb002400585ff001e15ac04f8025022a1f7c36687d9121a042c16190090d0e0122007c09f007a002c2ff805d121a042c1ab9073201201bc007405d807a01741af809f2245017601e8025022a1f64195823106ae002c02e806706be01444cb4067807a009408a87d9065608c41ab87e10f461e0400585ff06be440c6e5852b077a001c6958051151641cc4d2405d804a04543ec803d065608c41ab809f00160d7c02889a8801f003c10d405b84fe0cca029c97d15222104562403d8016009408a8029013e1f643d485ff007a08ec065907304620144178403d8052027c03782f1225e00e6544835b12e9002e0058025022a1f6401c803d013e29943dd8ff123ee09ac6b58a3a807300f40058a6100de28ea005c0531f42027c01e8025022a1f643d48d5b001600e2029c05300de016c04f803d225e0d5c51f405b807a01bc0d28053813e00f4514912f1441006e26c805300b2006c5e8921917a5006e00d8beb17522d9402b8088803700d4303919f00ae2d6424c801a80a7013c004806d1712181c0368b89186a2e1a027cbe117ba0bcc5f381150fb21f5c3dd8ecb1ade027c5f440498bfe15ac00b40318f761ea42dc91a50e8500060008030808f000409740458002019a021c001215500fe000880e807700045a74037800217b2010c0011471005e0008cba8027000476e400f94fe265c08889668013003c009802500123812009c42d0013005c1e880090042150c1a48013178a098471e84cb0175008600b8c310b1a002604f80170012021404580b7014242b424e400982ae002423382748013055c00b83d10ada30c401b813109ea06b40318659099600840048150806f005c1e8856d006e01ac27e403782ae005c24e80930ebe43f201ac58f15c9005e0008c31001e00b433d801707a221fc6e98689090200d401b85ff16de222c1594037801e01d424e4035800221fc344804f1e6d00b6000856d101e04ea00bcdd307a201fa007c3d10ada30c40168037001e01f419c8547201e375408e84f5016e00d41e791410c96195432c82511eea3e2c145888b094e02b4117400f806e30c400b8057066a0a3400740378d0e30c401b40179862) (ReplayFast.packedGroup 5 0x1b34018401d803e019a00cc2e9003a1ae45ad80470032168c1ce836300aa1cfc3a2804b0e921e142bb8f4900924b2202ad13522a2019a025c73f0e8a3b2c3c280491e9e1392024c4b9040a0012022c35d06be012200ac35f0035004e35c8069002a019a006cdf104ae00348728056801b01a412b801d0d720e7c2d185ab008e003c5fb8357001a004c0228067109615d403a8005001a0d8c03b812500aa2d3443c805d00da012a022c57b100100760228105003a016a022c1050ad21ae47618b8d00fe04146cb86550ca2192c76185431f8a01cc103820d008a01bc206824a80e7365c26585431d863f142b486b90b66101c039854525d501fe082820707223b0c1ea83cd1b2e3b1c41f806680eb01640514003800601a2031c35f005101661af804e80af002c03440438002019a003c561000d00f60d88006807310dc00340378862001a017c57f000d009e2c18006804b159400340198ac6001a000c00b004a000400580250086025c00380370072009c812802f0031009e0038019006e00e400580250086025c013802f1b7601ba00cc0370072002c0128043012e016400c877f004d00de0048025803e002e05180670016009400380330bfe019c03f800f007a00dc04b4025804a015c2ff8033000a01ac031800f06ce0202031c13d00cd00962238067001700cc03580050016018c1b7400b80ae00cc002807f001e002c2dc800300b219ac3cb80071ad201ac03a87c5004a025a040c7f322350106013803d06b6003c03f8040807b020401c84b9000a16e4041803d0cda47747c987ef04d61e4c3e8886d1ede0b9c8c780408107020c020835b004d020e04080390c0e0bcc01380ab06e2456403791cf033e329c02c4081a35a002402b407f81460c84019807d9ece08c4002806b026e49da03dd2790fea351a03cc35f00a501d62638bc5077a0dba021c5ff008500d61af8010800b001401a4073800a03f2038c005014d01be002808a80db001407b406b800a1722034c0050939019e002842c80c70014563405d800a251a02dc005121d01660028ac280af00145504053800a26d2028c00513dd013e0028a0a809300144b04041800a2a3a01ec00514f100e60028ab28067001457d4029800a283a013c00512f5008600289d6803700144c84011800a271a007c005004d002e002830f15f5001601c809f00521a2c005801116b609bc2b4804924d200cc15282431ad6000c2a180211612015c031867d079a1f5c4298ecb06c600146a3800e800b027c0028e0c802300e404f800b0022000c00d800b001200cc1208003013e381c2c6401b801600240028b09173a1a043f087a31bfa)) (q (ReplayFast.packedGroup 4 0x6600780710052005400285b9046200140018011003619b400082e90d461fbc3d4874101ea1f4200ac01906ea005434b9004802b006401e80b1017e039c32c837506a60a04007826b0002456405e8007002a10640368005197e1ec41af87f3005201c43514019805e02cc13c86f1055602640118373055a09c406080610032007a017c013005e00c400fc00105e600ec7b3806310860be432c80470d2a1a7400f8037015200e2023c659055a0acc1a3834d012200dc34b8039a1da3c8201bd1d9000d00c6011802f0cb200040318047006e007c0618099007200c4155401f9ece003c32c8001000a007c74c82ab01ba0e740f58007083245fc035401f8cb209ac1a6800708323b3c65f800306be1f04027805100a6007c06a40479ece1a7434b802b1a3e0ab404c83471b3900de01786590bfe00ac01d8037000e0d34156403b805600ec2ff82fb009900c61a68006805f000402c802f1ece003c1488005004f01ac2de8669004e181c19e80b50f4a1eac0768a3d1f7a3c7c3158ff500be0ae441080d908ea1cdc0818bed06d20b12017c0630001009e3e387c50f763b2c03d401f80220f0c02940198676003200ac027005e030a009c26f001b01a4021801300f201bc0068335002601a400a8019003a0014007835f00ea00a48ee87ef0fe6) (q (ReplayFast.packedGroup 3 0x2400e806b00ea01a40058357001a0014797400d80d201d403e80078006002400e80630065000e034804300ce01141af8003005201d4009807d0001000e0908002800b023c24c80168007003401a806f003a019c034835f0006014486e8b7d0a5a3d4a001c02b007d000600782910052000400282f3004d000602880710052003c00d8003004243543f787f10f521eec00285e12452106400091ad0032014c0048010800316e40148015046217341de8241048600043da84b5096e00440128c61205203cc00340038006014200cc7990972178c00f4003801e000c008801b005200142dc80190972007e8ee80650081) (ReplayFast.packedGroup 1 0x60004016801c800301a4033800b002600141af800100e9001600980070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34572 : (runProg 6 (evenMask 217) (s34572,get4 s34572 0) p34572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h78 h84 h88 h90 h96 h100 h111 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s34572 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4010,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z782 u32 32),(R (R (R Z5049 u78 78) u115 115) u124 124),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5956,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R (R Z2821 u114 114) u120 120),(R Z6988 u88 88),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4406,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1058,(R Z5331 u90 90),Z1058,Z1058⟩,⟨(R u71 Z2010 71),Z6166,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7518 u88 88),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4859,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1296,(R Z5475 u114 114),Z1296,Z1296⟩,⟨Z2198,Z6414,Z2198,Z2198⟩,Z3428⟩,⟨⟨Z581,(R Z4955 u78 78),Z581,Z581⟩,⟨(R u96 Z1589 96),(R Z5772 u124 124),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u111 Z2439 111),Z6652,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4086 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R (R Z5203 u90 90) u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1885,(R Z5988 u88 88),Z1885,Z1885⟩,⟨(R Z2875 u120 120),Z7088,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4734 u78 78),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u30 Z1090 30),(R (R Z5371 u90 90) u124 124),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2052 u36 36),Z6236,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3211,(R (R Z7693 u28 28) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4875,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1381,(R (R Z5506 u120 120) u124 124),Z1381,Z1381⟩,⟨Z2245,Z6462,Z2245,Z2245⟩,Z3501⟩,⟨⟨Z605,(R (R Z4974 u78 78) u115 115),Z605,Z605⟩,⟨Z1659,(R Z5799 u120 120),Z1659,Z1659⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6738 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4246 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z891 84),Z5267,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1921 u69 69),Z6028,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u121 Z2951 121),Z7147,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4775,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R (R Z5387 u90 90) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2099 57),Z6304,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3320⟩,⟨⟨Z522,Z4900,Z522,Z522⟩,⟨(R u30 Z1455 30),Z5562,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u100 Z2277 100),(R Z6514 u88 88),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3564⟩,⟨⟨Z654,(R (R Z5016 u78 78) u115 115),Z654,Z654⟩,⟨Z1720,(R Z5827 u114 114),Z1720,Z1720⟩,⟨(R u121 Z2550 121),(R Z6818 u88 88),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4303 u90 90) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1010 84),(R Z5307 u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1968,Z6084,Z1968,Z1968⟩,⟨(R u57 Z3019 57),(R Z7250 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4796 u90 90) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1206 u32 32),(R (R Z5404 u90 90) u114 114),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2151,(R Z6364 u28 28),Z2151,Z2151⟩,Z3373⟩,⟨⟨Z553,(R (R Z4935 u78 78) u124 124),Z553,Z553⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5737,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2346,(R Z6566 u28 28),Z2346,Z2346⟩,Z3644⟩,⟨⟨(R u71 Z733 71),(R (R Z5033 u78 78) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1789 u36 36),(R (R Z5857 u114 114) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2735,Z6895,Z2735,Z2735⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4039 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z801 96),(R Z5053 u78 78),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5964,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2830,(R Z6997 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z267,Z4562,Z267,Z267⟩,⟨(R Z1072 u69 69),(R (R Z5335 u90 90) u115 115),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6180,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7578 u28 28) u88 88),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z447,(R Z4863 u115 115),Z447,Z447⟩,⟨Z1358,Z5480,Z1358,Z1358⟩,⟨(R u111 Z2220 111),Z6424,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3445⟩,⟨⟨Z585,(R (R Z4960 u78 78) u114 114),Z585,Z585⟩,⟨Z1594,(R Z5778 u114 114),Z1594,Z1594⟩,⟨(R u111 Z2444 111),Z6676,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4102 u78 78) u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z5207 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1895,Z5996,Z1895,Z1895⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7103,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4740 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1121,(R Z5375 u90 90),Z1121,Z1121⟩,⟨Z2058,(R Z6252 u88 88),Z2058,Z2058⟩,⟨(R u111 Z3247 111),(R Z7737 u28 28),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4885,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1388,Z5538,Z1388,Z1388⟩,⟨Z2252,Z6476,Z2252,Z2252⟩,Z3517⟩,⟨⟨Z621,(R Z4978 u78 78),Z621,Z621⟩,⟨(R u65 Z1689 65),(R Z5806 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2487 111),Z6749,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4278 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),(R Z5272 u115 115),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1925,Z6044,Z1925,Z1925⟩,⟨(R u121 Z2955 121),(R Z7192 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4780,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R (R Z5391 u90 90) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),Z6316,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3326⟩,⟨⟨Z532,(R (R Z4921 u78 78) u90 90),Z532,Z532⟩,⟨Z1485,(R Z5576 u114 114),Z1485,Z1485⟩,⟨(R u100 Z2286 100),(R Z6530 u88 88),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3572⟩,⟨⟨(R u30 Z660 30),(R Z5020 u78 78),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R Z1736 u36 36),(R Z5832 u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6852,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4314,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z5313 u90 90),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1973,Z6114,Z1973,Z1973⟩,⟨(R u57 Z3029 57),Z7261,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z387,Z4816,Z387,Z387⟩,⟨(R u57 Z1239 57),(R (R Z5408 u90 90) u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6380,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3384⟩,⟨⟨Z561,(R (R Z4941 u78 78) u90 90),Z561,Z561⟩,⟨Z1572,(R Z5752 u124 124),Z1572,Z1572⟩,⟨(R u126 Z2386 126),Z6580,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3651⟩,⟨⟨(R u71 Z742 71),(R (R Z5037 u78 78) u115 115),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1793 100),(R (R Z5861 u114 114) u120 120),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6903,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4057 u78 78) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z806 u78 78),(R Z5193 u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u100 Z1862 100),Z5972,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2834,(R Z7043 u28 28),Z2834,Z2834⟩⟩,⟨⟨Z285,(R Z4598 u114 114),Z285,Z285⟩,⟨Z1076,(R Z5339 u90 90),Z1076,Z1076⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z6192 u88 88),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u126 Z3198 126),(R Z7591 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z456,Z4867,Z456,Z456⟩,⟨Z1369,(R (R Z5494 u114 114) u115 115),Z1369,Z1369⟩,⟨(R u111 Z2226 111),Z6434,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3471⟩,⟨⟨Z591,(R (R Z4964 u78 78) u124 124),Z591,Z591⟩,⟨(R u96 Z1638 96),(R Z5782 u115 115),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u111 Z2450 111),Z6713,(R u111 Z2450 111),(R u111 Z2450 111)⟩,Z3733⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4107 u78 78),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z864,Z5224,Z864,Z864⟩,⟨Z1902,Z6004,Z1902,Z1902⟩,⟨(R u57 Z2940 57),(R Z7129 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4745 u78 78) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1127 u94 94),(R (R Z5379 u90 90) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2074 100),Z6268,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u111 Z3257 111),(R Z7744 u28 28),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z500,(R (R Z4889 u114 114) u115 115),Z500,Z500⟩,⟨Z1392,Z5544,Z1392,Z1392⟩,⟨Z2261,(R (R Z6494 u28 28) u88 88),Z2261,Z2261⟩,Z3524⟩,⟨⟨Z641,(R Z5008 u78 78),Z641,Z641⟩,⟨(R u65 Z1698 65),(R Z5812 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2498,Z6760,Z2498,Z2498⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4291 u90 90) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z945 84),Z5284,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6056,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2959 121),(R Z7205 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4785 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),(R Z5396 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),Z6348,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3341⟩,⟨⟨Z543,(R Z4927 u78 78),Z543,Z543⟩,⟨(R Z1496 u94 94),(R Z5581 u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6542 u28 28),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3613⟩,⟨⟨(R u30 Z669 30),(R (R Z5024 u78 78) u115 115),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u100 Z1749 100),(R (R Z5841 u114 114) u124 124),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2625,Z6887,Z2625,Z2625⟩,Z3835⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4350 u115 115),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1044,(R Z5320 u90 90),Z1044,Z1044⟩,⟨Z1977,(R Z6132 u28 28),Z1977,Z1977⟩,⟨(R u57 Z3033 57),(R Z7322 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4821 u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1251 57),(R (R Z5412 u90 90) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2177,Z6398,Z2177,Z2177⟩,Z3390⟩,⟨⟨Z573,(R (R Z4945 u78 78) u90 90),Z573,Z573⟩,⟨(R u96 Z1580 96),(R Z5756 u115 115),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u111 Z2429 111),Z6604,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3670⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5041 u78 78),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u100 Z1846 100),(R Z5865 u115 115),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2761,Z6909,Z2761,Z2761⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4066 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R Z5199 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z5980,Z1871,Z1871⟩,⟨Z2866,Z7078,Z2866,Z2866⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R (R Z4686 u114 114) u124 124),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R u30 Z1081 30),(R (R Z5367 u90 90) u114 114),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2044,Z6208,Z2044,Z2044⟩,⟨(R u126 Z3204 126),Z7614,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z462,(R Z4871 u115 115),Z462,Z462⟩,⟨Z1375,(R (R Z5501 u115 115) u124 124),Z1375,Z1375⟩,⟨(R u111 Z2234 111),(R Z6452 u88 88),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3491⟩,⟨⟨Z596,(R Z4970 u78 78),Z596,Z596⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),(R Z5787 u120 120),(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨Z2454,Z6731,Z2454,Z2454⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4115 u78 78) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z884,Z5231,Z884,Z884⟩,⟨Z1909,Z6012,Z1909,Z1909⟩,⟨(R u57 Z2947 57),(R Z7133 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4749 u78 78) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R Z5383 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z6294,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7755 u28 28),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z515,(R Z4894 u115 115),Z515,Z515⟩,⟨(R u84 Z1428 84),Z5550,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2269,(R Z6504 u88 88),Z2269,Z2269⟩,Z3548⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R Z5012 u78 78),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨(R u65 Z1704 65),(R Z5816 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),Z6794,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4298 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5297,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1957,(R Z6064 u28 28),Z1957,Z1957⟩,⟨(R u121 Z2963 121),Z7223,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4792 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1198,(R (R Z5400 u90 90) u120 120),Z1198,Z1198⟩,⟨Z2136,Z6356,Z2136,Z2136⟩,Z3355⟩,⟨⟨Z547,(R (R Z4931 u78 78) u114 114),Z547,Z547⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5719 u114 114),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u111 Z2325 111),(R Z6550 u28 28),(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3635⟩,⟨⟨(R u7 Z713 7),(R Z5028 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1763 u114 114),(R Z5852 u124 124),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2634 u52 52),(R Z6891 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3859⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4362 u124 124),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1051,(R (R Z5325 u90 90) u124 124),Z1051,Z1051⟩,⟨(R u7 Z1990 7),Z6144,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3060 121),Z7418,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4853 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R (R Z5416 u90 90) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2186,(R Z6406 u88 88),Z2186,Z2186⟩,Z3417⟩,⟨⟨Z577,(R (R (R Z4949 u78 78) u90 90) u120 120),Z577,Z577⟩,⟨(R u96 Z1584 96),Z5760,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u111 Z2434 111),Z6628,(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3690⟩,⟨⟨Z773,(R (R (R Z5045 u78 78) u114 114) u124 124),Z773,Z773⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z5869 u120 120) u124 124),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2770,Z6955,Z2770,Z2770⟩,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4030 u115 115),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z783 u32 32),(R (R Z5050 u78 78) u115 115),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1855 100),Z5958,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2825,(R Z6993 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4414 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1060,(R Z5332 u90 90),Z1060,Z1060⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6168,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7527 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z436,Z4860,Z436,Z436⟩,⟨(R u30 Z1305 30),(R Z5476 u115 115),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2210 u47 47),Z6416,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3437⟩,⟨⟨Z582,(R Z4956 u78 78),Z582,Z582⟩,⟨Z1590,Z5773,Z1590,Z1590⟩,⟨(R u111 Z2440 111),Z6656,(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4094 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z5204 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1888,(R Z5990 u28 28),Z1888,Z1888⟩,⟨(R (R Z2876 u115 115) u120 120),Z7091,(R (R Z2876 u115 115) u120 120),(R (R Z2876 u115 115) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4735 u78 78) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,(R Z5372 u90 90),Z1108,Z1108⟩,⟨(R Z2053 u36 36),Z6240,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z7696 u28 28) u88 88),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),Z4882,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1384,(R Z5507 u120 120),Z1384,Z1384⟩,⟨Z2246,Z6466,Z2246,Z2246⟩,Z3503⟩,⟨⟨Z609,(R Z4975 u78 78),Z609,Z609⟩,⟨(R u1 Z1663 1),(R Z5800 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2484 111),Z6739,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4254 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z902 84),Z5268,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1922 u69 69),Z6030,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u121 Z2952 121),Z7154,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4776,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5388 u90 90) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2102 57),(R Z6306 u88 88),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3321⟩,⟨⟨Z523,(R (R Z4901 u120 120) u124 124),Z523,Z523⟩,⟨Z1461,(R Z5563 u120 120),Z1461,Z1461⟩,⟨(R u100 Z2279 100),(R Z6516 u88 88),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3568⟩,⟨⟨(R u30 Z655 30),(R Z5017 u78 78),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1729,(R Z5828 u115 115),Z1729,Z1729⟩,⟨(R u121 Z2551 121),(R Z6819 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4306 u90 90) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5309,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1969,Z6100,Z1969,Z1969⟩,⟨(R u57 Z3020 57),(R Z7252 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4797 u90 90) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R (R Z5405 u90 90) u114 114) u120 120),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6370,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3375⟩,⟨⟨Z555,(R Z4936 u78 78),Z555,Z555⟩,⟨Z1553,(R (R Z5741 u114 114) u124 124),Z1553,Z1553⟩,⟨(R u126 Z2377 126),(R Z6568 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3645⟩,⟨⟨(R u71 Z736 71),(R (R Z5034 u78 78) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1790 u36 36),(R (R Z5858 u114 114) u124 124),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2738,Z6896,Z2738,Z2738⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4042 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z802,(R (R (R Z5054 u78 78) u120 120) u124 124),Z802,Z802⟩,⟨(R u100 Z1859 100),Z5966,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2831,Z7038,Z2831,Z2831⟩⟩,⟨⟨Z268,(R Z4570 u115 115),Z268,Z268⟩,⟨(R Z1073 u69 69),(R Z5336 u90 90),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2019 71),Z6184,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7588 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z452,Z4864,Z452,Z452⟩,⟨Z1361,Z5484,Z1361,Z1361⟩,⟨(R u111 Z2221 111),Z6428,(R u111 Z2221 111),(R u111 Z2221 111)⟩,Z3446⟩,⟨⟨Z587,(R (R Z4961 u78 78) u115 115),Z587,Z587⟩,⟨Z1595,(R Z5779 u115 115),Z1595,Z1595⟩,⟨(R u111 Z2446 111),Z6688,(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4103 u78 78) u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),Z5212,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,Z5998,Z1897,Z1897⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7106,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4741 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5376 u90 90) u114 114),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u100 Z2061 100),(R Z6256 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u111 Z3254 111),(R Z7740 u28 28),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4886 u120 120),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1389,(R Z5539 u120 120),Z1389,Z1389⟩,⟨Z2254,Z6480,Z2254,Z2254⟩,Z3519⟩,⟨⟨Z623,(R Z5002 u78 78),Z623,Z623⟩,⟨(R u65 Z1692 65),(R (R Z5808 u115 115) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2489 111),Z6751,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4282 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),(R Z5275 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1928,Z6046,Z1928,Z1928⟩,⟨(R u121 Z2956 121),Z7198,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4782 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R Z5393 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),Z6324,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3328⟩,⟨⟨Z535,(R Z4922 u78 78),Z535,Z535⟩,⟨Z1487,(R Z5577 u115 115),Z1487,Z1487⟩,⟨(R Z2291 u124 124),(R Z6532 u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3609⟩,⟨⟨Z663,(R Z5021 u78 78),Z663,Z663⟩,⟨(R u100 Z1739 100),Z5834,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6884,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3830⟩⟩,⟨⟨⟨Z141,Z4326,Z141,Z141⟩,⟨Z1023,(R Z5316 u90 90),Z1023,Z1023⟩,⟨Z1974,Z6118,Z1974,Z1974⟩,⟨(R u57 Z3030 57),Z7266,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4817,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R (R (R Z5409 u90 90) u115 115) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2166,Z6382,Z2166,Z2166⟩,Z3385⟩,⟨⟨Z564,(R (R Z4942 u78 78) u90 90),Z564,Z564⟩,⟨(R Z1574 u32 32),Z5753,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2388 126),Z6584,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3661⟩,⟨⟨(R u71 Z745 71),(R Z5038 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1796 100),(R (R Z5862 u114 114) u124 124),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2751,Z6905,Z2751,Z2751⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4058 u78 78) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,(R Z5194 u90 90),Z811,Z811⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5974,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2836,Z7044,Z2836,Z2836⟩⟩,⟨⟨Z289,(R Z4602 u115 115),Z289,Z289⟩,⟨Z1077,(R Z5363 u90 90),Z1077,Z1077⟩,⟨Z2030,(R Z6194 u28 28),Z2030,Z2030⟩,⟨(R u126 Z3200 126),(R Z7592 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z459,Z4868,Z459,Z459⟩,⟨Z1370,(R (R Z5496 u114 114) u120 120),Z1370,Z1370⟩,⟨(R u111 Z2228 111),Z6436,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3472⟩,⟨⟨Z593,(R Z4965 u78 78),Z593,Z593⟩,⟨(R u96 Z1639 96),(R Z5783 u120 120),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u111 Z2451 111),Z6717,(R u111 Z2451 111),(R u111 Z2451 111)⟩,Z3735⟩⟩,⟨⟨⟨Z35,(R (R Z4109 u78 78) u120 120),Z35,Z35⟩,⟨Z871,Z5225,Z871,Z871⟩,⟨Z1903,Z6006,Z1903,Z1903⟩,⟨(R u57 Z2941 57),(R Z7130 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4746 u78 78) u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5380 u90 90) u124 124),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R Z2080 u120 120),Z6272,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3259,(R Z7749 u28 28),Z3259,Z3259⟩⟩,⟨⟨Z503,(R Z4890 u114 114),Z503,Z503⟩,⟨Z1393,(R Z5546 u115 115),Z1393,Z1393⟩,⟨(R Z2264 u36 36),(R (R Z6496 u28 28) u88 88),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3545⟩,⟨⟨Z644,(R (R Z5009 u78 78) u120 120),Z644,Z644⟩,⟨(R u65 Z1700 65),Z5813,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2506,Z6764,Z2506,Z2506⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4294 u90 90) u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z948 84),Z5291,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6058 u88 88),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2960 121),Z7211,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4788 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),(R (R Z5397 u90 90) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),Z6350,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3351⟩,⟨⟨Z544,(R Z4928 u78 78),Z544,Z544⟩,⟨(R Z1497 u94 94),Z5583,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z6544 u28 28),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3620⟩,⟨⟨Z705,(R Z5025 u78 78),Z705,Z705⟩,⟨(R u100 Z1751 100),(R Z5842 u114 114),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2626,Z6888,Z2626,Z2626⟩,Z3837⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4354,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1046,(R (R Z5321 u90 90) u114 114),Z1046,Z1046⟩,⟨(R u7 Z1981 7),Z6134,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),(R Z7358 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4822,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),(R (R Z5413 u90 90) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2180,Z6400,Z2180,Z2180⟩,Z3412⟩,⟨⟨Z574,(R (R (R Z4946 u78 78) u90 90) u114 114),Z574,Z574⟩,⟨(R u96 Z1581 96),Z5757,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u111 Z2430 111),Z6608,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3672⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R (R Z5042 u78 78) u114 114) u115 115),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2766,Z6911,Z2766,Z2766⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4067 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z827 1),(R Z5200 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1873,Z5982,Z1873,Z1873⟩,⟨(R (R Z2872 u115 115) u120 120),Z7082,(R (R Z2872 u115 115) u120 120),(R (R Z2872 u115 115) u120 120)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4702 u115 115) u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1082,(R (R Z5368 u90 90) u115 115),Z1082,Z1082⟩,⟨Z2045,Z6212,Z2045,Z2045⟩,⟨(R u126 Z3205 126),(R Z7639 u88 88),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z465,Z4872,Z465,Z465⟩,⟨Z1376,(R Z5502 u115 115),Z1376,Z1376⟩,⟨Z2239,(R Z6454 u28 28),Z2239,Z2239⟩,Z3495⟩,⟨⟨Z597,(R Z4971 u78 78),Z597,Z597⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z5788 u124 124),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2472,Z6733,Z2472,Z2472⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4117 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z885 u20 20),(R Z5232 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1918,Z6014,Z1918,Z1918⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7136 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4750 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R (R Z5384 u90 90) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2093 57),Z6296,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3317,(R Z7759 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z517,(R (R Z4895 u115 115) u120 120),Z517,Z517⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5552,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u100 Z2270 100),(R Z6506 u88 88),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3550⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z5013 u78 78),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1706,(R (R Z5823 u114 114) u115 115),Z1706,Z1706⟩,⟨(R u57 Z2516 57),(R Z6795 u88 88),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4299 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5303 u115 115),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1959,Z6068,Z1959,Z1959⟩,⟨(R u121 Z2964 121),(R Z7227 u88 88),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4793 u90 90) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5401 u90 90) u124 124),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2138,(R Z6358 u88 88),Z2138,Z2138⟩,Z3357⟩,⟨⟨Z548,(R (R Z4932 u78 78) u115 115),Z548,Z548⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5722 u120 120),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u111 Z2332 111),(R Z6552 u28 28),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3637⟩,⟨⟨(R u7 Z716 7),(R (R Z5030 u78 78) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,(R (R Z5853 u114 114) u115 115),Z1765,Z1765⟩,⟨(R Z2635 u52 52),Z6892,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3860⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4390,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1053,(R Z5326 u90 90),Z1053,Z1053⟩,⟨(R u7 Z1993 7),Z6150,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3069 u115 115) u124 124),(R Z7449 u28 28),(R (R Z3069 u115 115) u124 124),(R (R Z3069 u115 115) u124 124)⟩⟩,⟨⟨(R u65 Z427 65),Z4855,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R (R Z5417 u90 90) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2187,(R Z6408 u88 88),Z2187,Z2187⟩,Z3422⟩,⟨⟨Z578,(R (R (R Z4950 u78 78) u90 90) u124 124),Z578,Z578⟩,⟨(R u96 Z1585 96),(R Z5768 u114 114),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u111 Z2435 111),Z6632,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3691⟩,⟨⟨Z776,(R (R Z5046 u78 78) u114 114),Z776,Z776⟩,⟨(R u100 Z1851 100),(R Z5871 u124 124),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u126 Z2806 126),(R Z6961 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z3986 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4037 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z790 96),(R (R Z5051 u78 78) u120 120),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5960,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2826,(R Z6995 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4546 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1064,(R Z5333 u90 90),Z1064,Z1064⟩,⟨(R u71 Z2013 71),Z6172,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7530 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z440,Z4861,Z440,Z440⟩,⟨(R (R Z1312 u28 28) u58 58),Z5477,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2212 u47 47),Z6418,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3441⟩,⟨⟨Z583,(R Z4957 u78 78),Z583,Z583⟩,⟨Z1591,(R (R Z5776 u114 114) u120 120),Z1591,Z1591⟩,⟨(R u111 Z2441 111),Z6660,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4098 u78 78) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R Z5205 u90 90) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,(R Z5992 u28 28),Z1893,Z1893⟩,⟨(R Z2877 u115 115),(R Z7097 u28 28),(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4736 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1109,(R Z5373 u90 90),Z1109,Z1109⟩,⟨(R Z2055 u36 36),Z6244,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7734 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4883 u114 114),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1386,(R Z5508 u124 124),Z1386,Z1386⟩,⟨Z2248,Z6468,Z2248,Z2248⟩,Z3505⟩,⟨⟨Z615,(R (R Z4976 u78 78) u120 120),Z615,Z615⟩,⟨(R u1 Z1666 1),(R Z5803 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 Z2485 111),Z6744,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4259 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z915 u90 90) u114 114),Z5270,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1923 u69 69),Z6032,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u121 Z2953 121),Z7158,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z334,Z4777,Z334,Z334⟩,⟨(R u7 Z1146 7),(R Z5389 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),(R Z6308 u88 88),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3322⟩,⟨⟨Z525,(R Z4902 u120 120),Z525,Z525⟩,⟨Z1464,Z5565,Z1464,Z1464⟩,⟨Z2281,(R Z6518 u88 88),Z2281,Z2281⟩,Z3569⟩,⟨⟨Z657,(R (R Z5018 u78 78) u120 120),Z657,Z657⟩,⟨(R Z1734 u36 36),(R (R Z5829 u115 115) u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2556 u114 114) u115 115),(R Z6844 u28 28),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4307 u90 90) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5311 u120 120),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1971,Z6102,Z1971,Z1971⟩,⟨(R u57 Z3021 57),(R Z7253 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4798 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R (R Z5406 u90 90) u114 114) u124 124),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6374,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3380⟩,⟨⟨Z557,(R (R Z4937 u78 78) u90 90),Z557,Z557⟩,⟨Z1566,(R Z5742 u114 114),Z1566,Z1566⟩,⟨(R u126 Z2380 126),Z6572,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3647⟩,⟨⟨(R u71 Z739 71),(R Z5035 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1791,(R Z5859 u114 114),Z1791,Z1791⟩,⟨(R (R Z2740 u54 54) u61 61),Z6897,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4046,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u96 Z803 96),(R (R Z5055 u78 78) u120 120),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5968,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2832,Z7039,Z2832,Z2832⟩⟩,⟨⟨Z269,(R Z4582 u124 124),Z269,Z269⟩,⟨(R Z1074 u69 69),(R (R Z5337 u90 90) u120 120),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6188,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u126 Z3195 126),(R Z7589 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z453,(R Z4865 u120 120),Z453,Z453⟩,⟨(R Z1364 u28 28),(R Z5488 u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u111 Z2222 111),Z6430,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3469⟩,⟨⟨Z588,(R Z4962 u78 78),Z588,Z588⟩,⟨Z1597,(R (R Z5780 u115 115) u120 120),Z1597,Z1597⟩,⟨(R u111 Z2448 111),Z6698,(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4105 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),Z5213,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,Z6000,Z1899,Z1899⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7118 u28 28) u88 88),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4742 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z5377 u90 90) u115 115),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u100 Z2067 100),Z6260,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3255,(R Z7742 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z493,(R Z4887 u124 124),Z493,Z493⟩,⟨Z1390,Z5541,Z1390,Z1390⟩,⟨Z2255,Z6490,Z2255,Z2255⟩,Z3521⟩,⟨⟨Z625,(R (R Z5006 u78 78) u114 114),Z625,Z625⟩,⟨(R u65 Z1694 65),(R (R Z5809 u115 115) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2490 111),(R Z6754 u28 28),(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4286 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z942 u20 20),Z5276,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1931,Z6048,Z1931,Z1931⟩,⟨(R u121 Z2957 121),Z7203,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4783,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),(R (R Z5394 u90 90) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2121 121),Z6328,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3335⟩,⟨⟨Z540,(R Z4923 u78 78),Z540,Z540⟩,⟨Z1490,(R (R Z5578 u115 115) u120 120),Z1490,Z1490⟩,⟨Z2295,(R Z6536 u28 28),Z2295,Z2295⟩,Z3610⟩,⟨⟨(R u30 Z664 30),(R Z5022 u78 78),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u100 Z1740 100),(R Z5836 u120 120),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6885,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3831⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4330,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1032,(R Z5317 u90 90),Z1032,Z1032⟩,⟨Z1975,(R Z6126 u88 88),Z1975,Z1975⟩,⟨(R u57 Z3031 57),Z7267,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4819,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),(R (R (R Z5410 u90 90) u115 115) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2171,Z6384,Z2171,Z2171⟩,Z3386⟩,⟨⟨(R Z569 u28 28),(R (R Z4943 u78 78) u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1577 u32 32),Z5754,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u126 Z2391 126),Z6588,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3663⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5039 u78 78) u120 120),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R Z1817 u115 115),(R (R Z5863 u115 115) u120 120),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2757,(R Z6906 u88 88),Z2757,Z2757⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4059 u78 78) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R Z5197 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5976,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2837,Z7049,Z2837,Z2837⟩⟩,⟨⟨Z292,(R Z4614 u124 124),Z292,Z292⟩,⟨(R u30 Z1078 30),(R Z5364 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2032,(R Z6196 u28 28),Z2032,Z2032⟩,⟨(R u126 Z3201 126),(R Z7593 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z460,Z4869,Z460,Z460⟩,⟨Z1372,(R Z5498 u114 114),Z1372,Z1372⟩,⟨(R u111 Z2232 111),Z6446,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3475⟩,⟨⟨Z594,(R Z4968 u78 78),Z594,Z594⟩,⟨(R u96 Z1642 96),Z5785,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u111 Z2452 111),Z6719,(R u111 Z2452 111),(R u111 Z2452 111)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4110 u78 78) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z873,Z5227,Z873,Z873⟩,⟨Z1905,Z6008,Z1905,Z1905⟩,⟨(R u57 Z2945 57),(R Z7131 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4747 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R Z5381 u90 90),Z1129,Z1129⟩,⟨Z2083,Z6276,Z2083,Z2083⟩,⟨(R u126 Z3293 126),(R Z7750 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z512,(R (R Z4891 u114 114) u120 120),Z512,Z512⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5547,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R Z2266 u36 36),(R Z6500 u88 88),(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3546⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R (R Z5010 u78 78) u124 124),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨(R u65 Z1701 65),(R (R Z5814 u120 120) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,(R Z6783 u28 28),Z2507,Z2507⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4295 u90 90) u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z969 u115 115),(R Z5292 u114 114),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1951,(R Z6060 u88 88),Z1951,Z1951⟩,⟨(R u121 Z2961 121),(R Z7217 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4789 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R (R Z5398 u90 90) u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),Z6352,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3352⟩,⟨⟨Z545,(R Z4929 u78 78),Z545,Z545⟩,⟨(R Z1498 u94 94),(R Z5585 u120 120),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6546 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3632⟩,⟨⟨(R u7 Z707 7),(R (R Z5026 u78 78) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1753 100),(R Z5846 u115 115),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2631,Z6889,Z2631,Z2631⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4355,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1047,(R (R Z5322 u90 90) u115 115),Z1047,Z1047⟩,⟨(R u7 Z1984 7),Z6138,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3056 121),(R Z7413 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4824 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z5414 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2183,Z6402,Z2183,Z2183⟩,Z3413⟩,⟨⟨Z575,(R (R (R Z4947 u78 78) u90 90) u115 115),Z575,Z575⟩,⟨(R u96 Z1582 96),(R Z5758 u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u111 Z2432 111),Z6612,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3677⟩,⟨⟨Z758,(R (R Z5043 u78 78) u114 114),Z758,Z758⟩,⟨(R u100 Z1848 100),(R (R Z5867 u115 115) u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2767,Z6912,Z2767,Z2767⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4078 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R Z5201 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1874,Z5984,Z1874,Z1874⟩,⟨(R (R Z2873 u115 115) u120 120),(R Z7084 u88 88),(R (R Z2873 u115 115) u120 120),(R (R Z2873 u115 115) u120 120)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4718,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R u30 Z1087 30),(R Z5369 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2046,Z6216,Z2046,Z2046⟩,⟨(R u126 Z3207 126),(R Z7648 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z470,(R Z4873 u120 120),Z470,Z470⟩,⟨Z1377,(R Z5504 u124 124),Z1377,Z1377⟩,⟨Z2242,(R Z6456 u28 28),Z2242,Z2242⟩,Z3498⟩,⟨⟨Z598,(R Z4972 u78 78),Z598,Z598⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),(R Z5796 u114 114),(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6734,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4119 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z887 u20 20),(R Z5233 u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1919 u69 69),Z6016,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2949 121),Z7141,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4768 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R (R Z5385 u90 90) u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),Z6298,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3318,(R Z7762 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z518,(R (R Z4896 u115 115) u124 124),Z518,Z518⟩,⟨Z1447,(R Z5554 u115 115),Z1447,Z1447⟩,⟨Z2272,(R Z6508 u88 88),Z2272,Z2272⟩,Z3551⟩,⟨⟨(R Z651 u69 69),(R Z5014 u78 78),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1712,(R Z5824 u114 114),Z1712,Z1712⟩,⟨(R u57 Z2518 57),(R Z6808 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4301 u90 90) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5304 u115 115) u120 120),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1960,Z6076,Z1960,Z1960⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7238 u28 28) u88 88),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4794 u90 90) u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5402 u90 90),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2140,(R Z6360 u88 88),Z2140,Z2140⟩,Z3359⟩,⟨⟨Z550,(R Z4933 u78 78),Z550,Z550⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5723 u124 124),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u111 Z2334 111),(R Z6554 u28 28),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3641⟩,⟨⟨(R u7 Z719 7),(R (R Z5031 u78 78) u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1787 u36 36),(R (R (R Z5854 u114 114) u115 115) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2637 u52 52),Z6893,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3861⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4398 u114 114),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1054,(R Z5329 u90 90),Z1054,Z1054⟩,⟨(R u7 Z1996 7),Z6152,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7491 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4856 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1282 u90 90),Z5423,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2188,(R Z6410 u28 28),Z2188,Z2188⟩,Z3425⟩,⟨⟨Z579,(R (R Z4951 u78 78) u90 90),Z579,Z579⟩,⟨(R u96 Z1586 96),(R Z5769 u115 115),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u111 Z2437 111),Z6636,(R u111 Z2437 111),(R u111 Z2437 111)⟩,Z3696⟩,⟨⟨(R Z779 u32 32),(R (R Z5047 u78 78) u115 115),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R Z5872 u120 120) u124 124),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u126 Z2807 126),Z6978,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4038 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z794 96),(R (R Z5052 u78 78) u124 124),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u100 Z1857 100),Z5962,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2827,(R Z6996 u28 28),Z2827,Z2827⟩⟩,⟨⟨Z247,Z4554,Z247,Z247⟩,⟨(R Z1070 u69 69),(R (R Z5334 u90 90) u114 114),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2016 71),Z6176,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7568 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z444,(R Z4862 u114 114),Z444,Z444⟩,⟨Z1341,(R Z5479 u124 124),Z1341,Z1341⟩,⟨Z2213,Z6422,Z2213,Z2213⟩,Z3443⟩,⟨⟨Z584,(R Z4959 u78 78),Z584,Z584⟩,⟨Z1592,(R (R Z5777 u114 114) u124 124),Z1592,Z1592⟩,⟨(R u111 Z2443 111),Z6672,(R u111 Z2443 111),(R u111 Z2443 111)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4099 u78 78) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R (R Z5206 u90 90) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,Z5994,Z1894,Z1894⟩,⟨Z2888,Z7100,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z314 7),(R Z4737 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1112,(R Z5374 u90 90),Z1112,Z1112⟩,⟨(R u100 Z2057 100),Z6248,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7736 u28 28),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4884 u115 115),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1387,Z5532,Z1387,Z1387⟩,⟨Z2249,Z6472,Z2249,Z2249⟩,Z3506⟩,⟨⟨Z620,(R (R Z4977 u78 78) u124 124),Z620,Z620⟩,⟨(R u1 Z1672 1),(R (R Z5805 u114 114) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u111 Z2486 111),Z6748,(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4274 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,(R Z5271 u114 114),Z917,Z917⟩,⟨Z1924,Z6036,Z1924,Z1924⟩,⟨(R u121 Z2954 121),Z7163,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4778 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5390 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),(R Z6310 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3324⟩,⟨⟨Z529,(R Z4903 u124 124),Z529,Z529⟩,⟨Z1484,(R Z5570 u124 124),Z1484,Z1484⟩,⟨(R u100 Z2283 100),(R Z6520 u88 88),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3570⟩,⟨⟨(R u30 Z658 30),(R (R Z5019 u78 78) u124 124),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1735 u36 36),(R Z5831 u115 115),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6847 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4310 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5312 u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1972,Z6110,Z1972,Z1972⟩,⟨(R u57 Z3022 57),(R Z7256 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z386 u88 88),Z4809,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1235,(R (R Z5407 u90 90) u114 114),Z1235,Z1235⟩,⟨(R (R Z2161 u46 46) u58 58),Z6376,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3382⟩,⟨⟨Z559,(R (R Z4938 u78 78) u90 90),Z559,Z559⟩,⟨Z1569,(R Z5748 u124 124),Z1569,Z1569⟩,⟨(R u126 Z2382 126),Z6576,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3649⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z5036 u78 78) u114 114),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u100 Z1792 100),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6900,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4054 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 Z804 96),(R (R Z5056 u78 78) u124 124),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5970,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2833,Z7040,Z2833,Z2833⟩⟩,⟨⟨Z270,Z4594,Z270,Z270⟩,⟨(R Z1075 u69 69),(R (R Z5338 u90 90) u124 124),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u71 Z2022 71),(R Z6190 u88 88),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3197 126),(R Z7590 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z454,(R Z4866 u124 124),Z454,Z454⟩,⟨(R Z1365 u28 28),(R Z5492 u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2224,Z6432,Z2224,Z2224⟩,Z3470⟩,⟨⟨Z590,(R (R Z4963 u78 78) u120 120),Z590,Z590⟩,⟨Z1605,(R (R Z5781 u115 115) u124 124),Z1605,Z1605⟩,⟨(R u111 Z2449 111),Z6700,(R u111 Z2449 111),(R u111 Z2449 111)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4106 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z859,Z5218,Z859,Z859⟩,⟨Z1900,Z6002,Z1900,Z1900⟩,⟨(R u57 Z2939 57),(R Z7124 u88 88),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4744 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5378 u90 90),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u100 Z2069 100),Z6264,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u111 Z3256 111),(R Z7743 u28 28),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z499,Z4888,Z499,Z499⟩,⟨Z1391,Z5542,Z1391,Z1391⟩,⟨Z2258,Z6492,Z2258,Z2258⟩,Z3522⟩,⟨⟨Z637,(R (R Z5007 u78 78) u115 115),Z637,Z637⟩,⟨(R u65 Z1695 65),(R Z5810 u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2493,Z6755,Z2493,Z2493⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4290 u90 90) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,(R Z5283 u124 124),Z943,Z943⟩,⟨Z1937,Z6052,Z1937,Z1937⟩,⟨(R u121 Z2958 121),(R Z7204 u88 88),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4784 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R (R Z5395 u90 90) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),Z6330,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3337⟩,⟨⟨Z541,(R Z4926 u78 78),Z541,Z541⟩,⟨(R Z1495 u94 94),(R Z5580 u115 115),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2313,(R Z6538 u28 28),Z2313,Z2313⟩,Z3611⟩,⟨⟨(R u30 Z666 30),(R (R Z5023 u78 78) u114 114),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1743,(R Z5839 u114 114),Z1743,Z1743⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6886,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3833⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4346 u114 114),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1038,(R Z5318 u90 90),Z1038,Z1038⟩,⟨Z1976,(R Z6130 u28 28),Z1976,Z1976⟩,⟨(R u57 Z3032 57),Z7278,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4820 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R (R Z5411 u90 90) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2175,Z6386,Z2175,Z2175⟩,Z3388⟩,⟨⟨(R Z570 u28 28),(R (R Z4944 u78 78) u90 90),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1578 u32 32),(R Z5755 u114 114),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u111 Z2428 111),Z6600,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3665⟩,⟨⟨(R u71 Z748 71),(R (R Z5040 u78 78) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1845 100),(R (R Z5864 u115 115) u124 124),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2758,(R Z6907 u28 28),Z2758,Z2758⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4065 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R Z5198 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1866 100),Z5978,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2865,(R Z7072 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R Z4666 u124 124),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨Z1079,(R Z5366 u90 90),Z1079,Z1079⟩,⟨Z2038,Z6200,Z2038,Z2038⟩,⟨(R u126 Z3202 126),(R Z7596 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z461,(R Z4870 u114 114),Z461,Z461⟩,⟨Z1373,(R Z5499 u115 115),Z1373,Z1373⟩,⟨(R u111 Z2233 111),Z6448,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3489⟩,⟨⟨Z595,(R Z4969 u78 78),Z595,Z595⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),(R (R Z5786 u120 120) u124 124),(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,⟨(R u111 Z2453 111),(R Z6720 u88 88),(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4114 u78 78) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,(R Z5230 u115 115),Z882,Z882⟩,⟨Z1908,Z6010,Z1908,Z1908⟩,⟨(R u57 Z2946 57),(R Z7132 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4748 u78 78) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R Z5382 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),Z6292,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u96 Z3294 96) 126),(R Z7754 u28 28),(R u126 (R u96 Z3294 96) 126),(R u126 (R u96 Z3294 96) 126)⟩⟩,⟨⟨Z514,(R (R Z4892 u114 114) u124 124),Z514,Z514⟩,⟨(R u96 Z1426 96),(R Z5548 u120 120),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2267 u36 36),(R Z6502 u88 88),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3547⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z5011 u78 78),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R u65 Z1703 65),(R Z5815 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z6789,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4297 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z998 84),(R Z5296 u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1954,(R Z6062 u28 28),Z1954,Z1954⟩,⟨(R u121 Z2962 121),Z7220,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4790 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1177 u88 88),(R Z5399 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2131,Z6354,Z2131,Z2131⟩,Z3353⟩,⟨⟨Z546,(R Z4930 u78 78),Z546,Z546⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5714 u120 120),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u111 Z2323 111),(R Z6548 u28 28),(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3633⟩,⟨⟨(R u7 Z710 7),(R (R Z5027 u78 78) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1756,(R (R Z5850 u120 120) u124 124),Z1756,Z1756⟩,⟨Z2632,(R Z6890 u88 88),Z2632,Z2632⟩,Z3858⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4358 u120 120),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1049,(R (R Z5324 u90 90) u120 120),Z1049,Z1049⟩,⟨(R u7 Z1987 7),Z6142,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3057 121),Z7416,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4850,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5415 u90 90) u120 120) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2185,Z6404,Z2185,Z2185⟩,Z3415⟩,⟨⟨Z576,(R (R Z4948 u78 78) u90 90),Z576,Z576⟩,⟨(R u96 Z1583 96),(R Z5759 u124 124),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u111 Z2433 111),Z6614,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3689⟩,⟨⟨Z771,(R (R (R Z5044 u78 78) u114 114) u120 120),Z771,Z771⟩,⟨(R u100 Z1849 100),(R (R Z5868 u115 115) u124 124),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2769,Z6913,Z2769,Z2769⟩,(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4082 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R (R Z5202 u90 90) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,(R Z5986 u88 88),Z1879,Z1879⟩,⟨(R (R Z2874 u115 115) u120 120),(R Z7085 u28 28),(R (R Z2874 u115 115) u120 120),(R (R Z2874 u115 115) u120 120)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z4722 u120 120) u124 124),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1088,(R (R Z5370 u90 90) u120 120),Z1088,Z1088⟩,⟨Z2050,Z6232,Z2050,Z2050⟩,⟨(R u126 (R Z3210 u94 94) 126),(R (R Z7692 u28 28) u88 88),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z481,(R Z4874 u124 124),Z481,Z481⟩,⟨Z1379,Z5505,Z1379,Z1379⟩,⟨Z2243,Z6460,Z2243,Z2243⟩,Z3500⟩,⟨⟨Z599,(R (R Z4973 u78 78) u114 114),Z599,Z599⟩,⟨(R u96 (R (R Z1658 u88 88) u94 94) 96),Z5798,(R u96 (R (R Z1658 u88 88) u94 94) 96),(R u96 (R (R Z1658 u88 88) u94 94) 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6735,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4194,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z888 u20 20),Z5234,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1920 u69 69),Z6026,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u121 Z2950 121),Z7146,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4774,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R Z5386 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2097 57),Z6300,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3319,(R Z7765 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z519,(R Z4897 u115 115),Z519,Z519⟩,⟨(R u30 Z1449 30),(R Z5561 u115 115),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u100 Z2273 100),(R Z6512 u88 88),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3563⟩,⟨⟨Z653,(R (R Z5015 u78 78) u114 114),Z653,Z653⟩,⟨Z1718,(R (R Z5826 u114 114) u124 124),Z1718,Z1718⟩,⟨(R u57 Z2522 57),Z6811,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4302 u90 90) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5306 u115 115),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1963,Z6080,Z1963,Z1963⟩,⟨Z3018,(R Z7244 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z364 71),(R Z4795 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1205 u20 20),(R (R (R Z5403 u90 90) u114 114) u115 115),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2145,(R Z6362 u28 28),Z2145,Z2145⟩,Z3372⟩,⟨⟨Z551,(R (R Z4934 u78 78) u120 120),Z551,Z551⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5724,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u111 Z2336 111),(R Z6556 u28 28),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3642⟩,⟨⟨(R u7 Z722 7),(R Z5032 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1788 u36 36),(R (R Z5856 u114 114) u115 115),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2719,Z6894,Z2719,Z2719⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4402 u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,(R Z5330 u90 90),Z1056,Z1056⟩,⟨(R u71 Z2007 71),Z6154,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7508,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4858,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1293 30),Z5427,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2189,(R Z6412 u28 28),Z2189,Z2189⟩,Z3427⟩,⟨⟨Z580,(R Z4952 u78 78),Z580,Z580⟩,⟨(R u96 Z1588 96),(R Z5771 u120 120),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u111 Z2438 111),Z6638,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3707⟩,⟨⟨Z780,(R (R (R Z5048 u78 78) u115 115) u120 120),Z780,Z780⟩,⟨(R u100 Z1853 100),Z5954,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u126 Z2818 126),(R (R Z6982 u28 28) u88 88),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3994⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34572 ok34572)
