import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s24642 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981894679258415176) (lf 90117) (lf 90117)) (node (lf 1035927981531652230) (lf 139646433361972) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 6125039685380314759180) (lf 7449731143) (lf 7449731143)) (lf 140204310388927)) (node (node (lf 900799099506311300) (lf 109955995041820) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3959857203) (lf 8486511190180933402696) (lf 3959857203) (lf 3959857203)) (node (lf 14967005335) (lf 7674728321559367811092) (lf 14967005335) (lf 14967005335)) (lf 3195179)) (node (node (lf 7674638256168252833928) (lf 109955995090984) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 17114325175) (lf 9150639026026098540640) (lf 17114325175) (lf 17114325175)) (node (lf 15504023779) (lf 6789167522324991524902) (lf 15504023779) (lf 15504023779)) (lf 3490139)) (node (node (lf 6375612447) (lf 1008922871206674476) (lf 6375612447) (lf 6375612447)) (node (lf 1646665) (lf 6125057697579801018376) (lf 1646665) (lf 1646665)) (lf 1957999) (lf 139647037456412))) (node (node (node (lf 1335431) (lf 1144030862041055243) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 8634085132875273601078) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192777) (lf 7231979437793722482700) (lf 62128917192777) (lf 62128917192777)) (lf 3318163)) (node (node (lf 80999653353768227677749252) (lf 1008916274136809500) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 65424633159703) (lf 9372062992111659581512) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 6493992586751244533782) (lf 1794139) (lf 1794139)) (lf 3506485)) (node (node (lf 3557007381) (lf 1008918473160097832) (lf 3557007381) (lf 3557007381)) (node (lf 4765294659) (lf 1144050653250650224) (lf 4765294659) (lf 4765294659)) (node (lf 15369543845) (lf 8781505956480817807402) (lf 15369543845) (lf 15369543845)) (lf 3424615)) (node (node (lf 14966841503) (lf 139646433361964) (lf 14966841503) (lf 14966841503)) (node (lf 1646789) (lf 7231916385199915925512) (lf 1646789) (lf 1646789)) (lf 140203773485263) (lf 126453166161960))) (node (node (node (lf 4630618117) (lf 1117019160485757030) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 981901273039798330) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 7010456383720266088468) (lf 1728595) (lf 1728595)) (lf 3293455)) (node (node (lf 1695889) (lf 1053965465221333020) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651925158) (lf 1008922872280514644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701915) (lf 6789122479731647971354) (lf 69825498701915) (lf 69825498701915)) (lf 3195205)) (node (node (lf 819742003734659206) (lf 1053965465221333032) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 46734412161093) (lf 7010429355525432049672) (lf 46734412161093) (lf 46734412161093)) (lf 131407143526567) (lf 3391859)) (node (node (lf 12013854883) (lf 1008916274136809524) (lf 12013854883) (lf 12013854883)) (node (lf 129207314768067) (lf 7674755336560062316552) (lf 129207314768067) (lf 129207314768067)) (lf 811059) (lf 136348770959404))) (node (node (node (lf 73735) (lf 119852807553052) (lf 73735) (lf 73735)) (node (lf 12819226795) (lf 139646433361978) (lf 12819226795) (lf 12819226795)) (node (lf 1531270608053633044) (lf 6789140490831622602772) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3490077)) (node (node (lf 2214731785) (lf 128649974349864) (lf 2214731785) (lf 2214731785)) (node (lf 16711622839) (lf 1026940569324912730) (lf 16711622839) (lf 16711622839)) (node (lf 17114587343) (lf 7674737335355692335136) (lf 17114587343) (lf 17114587343)) (lf 3457357)) (node (node (lf 85232590957989897410068490) (lf 139646432870444) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377182341) (lf 7453160220494521352200) (lf 125908377182341) (lf 125908377182341)) (lf 1925227) (lf 2684583947)) (node (node (lf 125355399856260) (lf 1144034160575987764) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713566560397) (lf 8191020978444014092300) (lf 112713566560397) (lf 112713566560397)) (lf 16712130791) (lf 1053942377691824182)))) (node (node (node (node (lf 286731) (lf 109958679560203) (lf 286731) (lf 286731)) (node (lf 22542605918217) (lf 1116992771199549494) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966989007) (lf 7231844329804901122060) (lf 14966989007) (lf 14966989007)) (lf 140204243140798)) (node (node (lf 106507) (lf 126450682724380) (lf 106507) (lf 106507)) (node (lf 100067571941522) (lf 9371954905720602493000) (lf 100067571941522) (lf 100067571941522)) (node (lf 16577519767) (lf 8191291198819703324692) (lf 16577519767) (lf 16577519767)) (lf 3440941)) (node (node (lf 1812127763) (lf 136347495383080) (lf 1812127763) (lf 1812127763)) (node (lf 1564857) (lf 9372063005305799114848) (lf 1564857) (lf 1564857)) (node (lf 15772475619) (lf 8781442903887011250214) (lf 15772475619) (lf 15772475619)) (lf 3277151)) (node (node (lf 4228112407) (lf 119854284357676) (lf 4228112407) (lf 4228112407)) (node (lf 44535120437257) (lf 7674584199774221926408) (lf 44535120437257) (lf 44535120437257)) (lf 62129856897071) (lf 3489988619))) (node (node (node (lf 1597579) (lf 1117012562409111563) (lf 1597579) (lf 1597579)) (node (lf 95668988559498) (lf 1035927977370370102) (lf 95668988559498) (lf 95668988559498)) (node (lf 101553901350691461298487312) (lf 6051207677487115059220) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3227913)) (node (node (lf 918813498284261508) (lf 1008918473160097820) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101717107957911) (lf 1008918474234003532) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224275482) (lf 6494019608349008805910) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3359035)) (node (node (lf 10000416900) (lf 1008922871206674472) (lf 10000416900) (lf 10000416900)) (node (lf 6644359235) (lf 5903588682303826657288) (lf 6644359235) (lf 6644359235)) (node (lf 13208400242012121219110) (lf 7453313364872084783152) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3441003)) (node (node (lf 6509830161) (lf 1008906378532012084) (lf 6509830161) (lf 6509830161)) (node (lf 14027399305) (lf 8191147077034557440008) (lf 14027399305) (lf 14027399305)) (lf 1144045712696983758) (lf 136348502523944))) (node (node (node (lf 9463472261) (lf 1117021359777448042) (lf 9463472261) (lf 9463472261)) (node (lf 7449485359) (lf 119854284357690) (lf 7449485359) (lf 7449485359)) (node (lf 1745107) (lf 6125039689778361270292) (lf 1745107) (lf 1745107)) (lf 3227927)) (node (node (lf 1302663) (lf 1117018059967332380) (lf 1302663) (lf 1302663)) (node (lf 9076653868811560468630) (lf 9150611997831264501844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913288357932668928030) (lf 7674566195271317061658) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3211591)) (node (node (lf 2214780937) (lf 125351842578472) (lf 2214780937) (lf 2214780937)) (node (lf 97926090784102505085681668) (lf 7674512142180183867400) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 131407143297191) (lf 3424633)) (node (node (lf 8338730055520019054755) (lf 112157702848564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058123378647646346) (lf 5682263784414951669772) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2023635) (lf 119852807651339))) (node (node (node (lf 1122439) (lf 7516520476) (lf 1122439) (lf 1122439)) (node (lf 16040583343) (lf 8043735289215570313288) (lf 16040583343) (lf 16040583343)) (node (lf 14295802005) (lf 6494001592850987663380) (lf 14295802005) (lf 14295802005)) (lf 3195173)) (node (node (lf 5436088337) (lf 100059182432296) (lf 5436088337) (lf 5436088337)) (node (lf 1414164371814629402) (lf 1117012562409291866) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510338129) (lf 7674593222366639472676) (lf 6510338129) (lf 6510338129)) (lf 3260753)) (node (node (lf 981871590588432522) (lf 109955995090988) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670170696942895236) (lf 6789095448238279049224) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1630363545428901930) (lf 100059182235659)) (node (node (lf 56628540153895) (lf 123152819290164) (lf 56628540153895) (lf 56628540153895)) (node (lf 114362968260748) (lf 6051207673089068548108) (lf 114362968260748) (lf 114362968260748)) (lf 2089207) (lf 1116992772475125814)))) (node (node (node (node (lf 548899) (lf 112159515082828) (lf 548899) (lf 548899)) (node (lf 31339370061861) (lf 918834387058524214) (lf 31339370061861) (lf 31339370061861)) (node (lf 16040714443) (lf 6789149493632830849036) (lf 16040714443) (lf 16040714443)) (lf 1040481)) (node (node (lf 1155211) (lf 954863182198259740) (lf 1155211) (lf 1155211)) (node (lf 1387137825643986964) (lf 8634112164368642523208) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 2040021) (lf 6125039690877872898070) (lf 2040021) (lf 2040021)) (lf 3211569)) (node (node (lf 14161191059) (lf 981894675969933352) (lf 14161191059) (lf 14161191059)) (node (lf 12819308705) (lf 1144039658134306916) (lf 12819308705) (lf 12819308705)) (node (lf 1876069) (lf 7453313359374526644262) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 10805829783) (lf 1035951066443415596) (lf 10805829783) (lf 10805829783)) (node (lf 110514274869385) (lf 7231871349203642138632) (lf 110514274869385) (lf 110514274869385)) (lf 69826438291503) (lf 9328607272))) (node (node (node (lf 7158066364012550996100) (lf 123154362925152) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 1144014369366868022) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085556881) (lf 7231799298206673846292) (lf 123709085556881) (lf 123709085556881)) (lf 3195149)) (node (node (lf 647185) (lf 1035944469373550620) (lf 647185) (lf 647185)) (node (lf 135802102669479) (lf 1144026463994773580) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 7305766419586253045782) (lf 122610245001371) (lf 122610245001371)) (lf 3506491)) (node (node (lf 116558232961156) (lf 1144030862041055272) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235326147) (lf 6789032397843495747592) (lf 15235326147) (lf 15235326147)) (node (lf 15504007335) (lf 7674737344151785357360) (lf 15504007335) (lf 15504007335)) (lf 3162479)) (node (node (lf 2617548835) (lf 109955995090996) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 7305739390291907379208) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1144045712428351662) (lf 100064886702124))) (node (node (node (lf 10000375941) (lf 139647037456496) (lf 10000375941) (lf 10000375941)) (node (lf 4228243495) (lf 1117015860944044090) (lf 4228243495) (lf 4228243495)) (node (lf 1794259) (lf 7010483405318030360596) (lf 1794259) (lf 1794259)) (lf 3408153)) (node (node (lf 1695903) (lf 136347495825436) (lf 1695903) (lf 1695903)) (node (lf 66524279136309) (lf 9150639019429028773972) (lf 66524279136309) (lf 66524279136309)) (node (lf 140202833862875) (lf 6789149501329412243482) (lf 140202833862875) (lf 140202833862875)) (lf 3342663)) (node (node (lf 3825475605) (lf 136347495825448) (lf 3825475605) (lf 3825475605)) (node (lf 125907840311491) (lf 5903633718300100444168) (lf 125907840311491) (lf 125907840311491)) (lf 15504023753) (lf 3187075)) (node (node (lf 55528894308389) (lf 1026937269984591924) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921869) (lf 6272559594774731063308) (lf 44535388921869) (lf 44535388921869)) (lf 1728691) (lf 136347495333899))) (node (node (node (lf 1122313) (lf 112155286667292) (lf 1122313) (lf 1122313)) (node (lf 62125695672361) (lf 8265123239698251857992) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728663) (lf 6789167512429386874900) (lf 1728663) (lf 1728663)) (lf 3227943)) (node (node (lf 11879456909) (lf 7516618792) (lf 11879456909) (lf 11879456909)) (node (lf 34638576148511) (lf 1026943867859796064) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321377) (lf 6789194542823244169252) (lf 15101321377) (lf 15101321377)) (lf 3391829)) (node (node (lf 18143888187405) (lf 136347495383084) (lf 18143888187405) (lf 18143888187405)) (node (lf 56629748359235) (lf 6493974564656153624584) (lf 56629748359235) (lf 56629748359235)) (lf 131407411962027) (lf 119852807454731)) (node (node (lf 88859811120685952419553286) (lf 1117018059967332404) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465227) (lf 6051225687487578062860) (lf 5436465227) (lf 5436465227)) (lf 2023607) (lf 119852807700491)))) (node (node (node (node (lf 1204357) (lf 981901276328181844) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218145828) (lf 9371900852629469298742) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1712209) (lf 7231952416195958210572) (lf 1712209) (lf 1712209)) (lf 3162371)) (node (node (lf 1155085) (lf 136347495383068) (lf 1155085) (lf 1155085)) (node (lf 34638441930775) (lf 9150639012831959007304) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101239497) (lf 7305631311597431685142) (lf 15101239497) (lf 15101239497)) (lf 3375413)) (node (node (lf 12013756563) (lf 109958679560232) (lf 12013756563) (lf 12013756563)) (node (lf 1450145) (lf 9372063008604333998182) (lf 1450145) (lf 1450145)) (node (lf 1603336999258325028) (lf 7305793449980110340134) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457381)) (node (node (lf 12819095707) (lf 1144037459110920236) (lf 12819095707) (lf 12819095707)) (node (lf 13490512009) (lf 8781397851398063046664) (lf 13490512009) (lf 13490512009)) (lf 110621361574202983892762670) (lf 123154362794024))) (node (node (node (lf 2483101701) (lf 1117015860944044043) (lf 2483101701) (lf 2483101701)) (node (lf 1351106279510458404) (lf 109958679560250) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 941365585509941392) (lf 6051225691885624573972) (lf 941365585509941392) (lf 941365585509941392)) (lf 3162383)) (node (node (lf 1187979) (lf 1144030862041055260) (lf 1187979) (lf 1187979)) (node (lf 135802505322663) (lf 9150566961834990714964) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060489179290) (lf 8191246163922941165590) (lf 122060489179290) (lf 122060489179290)) (lf 3277119)) (node (node (lf 3691241495) (lf 1117012562409111592) (lf 3691241495) (lf 3691241495)) (node (lf 14161633475) (lf 6051198663690790535176) (lf 14161633475) (lf 14161633475)) (node (lf 16577781959) (lf 8781532985775163473976) (lf 16577781959) (lf 16577781959)) (lf 3309935)) (node (node (lf 11476967587) (lf 139646432919604) (lf 11476967587) (lf 11476967587)) (node (lf 120410416455883) (lf 8781478916191355863048) (lf 120410416455883) (lf 120410416455883)) (lf 974947) (lf 125353386082348))) (node (node (node (lf 13221666949) (lf 1144050654123114616) (lf 13221666949) (lf 13221666949)) (node (lf 11879702695) (lf 126451354222650) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 8191075026037589147668) (lf 14698569875) (lf 14698569875)) (lf 3293467)) (node (node (lf 1140957193) (lf 116553870049320) (lf 1140957193) (lf 1140957193)) (node (lf 3825639465) (lf 8412724223781565628506) (lf 3825639465) (lf 3825639465)) (node (lf 14967070927) (lf 8191120068630932701216) (lf 14967070927) (lf 14967070927)) (lf 3195211)) (node (node (lf 1269787) (lf 119852807651372) (lf 1269787) (lf 1269787)) (node (lf 125907571875973) (lf 6493929528659879837704) (lf 125907571875973) (lf 125907571875973)) (lf 16644882660) (lf 9059926027)) (node (node (lf 11074289796) (lf 1144030862041055284) (lf 11074289796) (lf 11074289796)) (node (lf 1495239061920104460) (lf 7231790286609372577804) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 8121147495) (lf 954863182198259723))) (node (node (node (lf 4899282953) (lf 7516553244) (lf 4899282953) (lf 4899282953)) (node (lf 11216124826914660876304) (lf 981894677446475848) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 2023623) (lf 7305739396888977145876) (lf 2023623) (lf 2023623)) (lf 3408169)) (node (node (lf 14026940553) (lf 1008906378532012072) (lf 14026940553) (lf 14026940553)) (node (lf 11732696719070564040734) (lf 1035951067114553440) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1859683) (lf 7231952429390097743908) (lf 1859683) (lf 1859683)) (lf 3539285)) (node (node (lf 1302559) (lf 954875276826345516) (lf 1302559) (lf 1302559)) (node (lf 12027736542807803314182) (lf 7305631303900850290696) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 130857656139946) (lf 9329049628)) (node (node (lf 127005875298467) (lf 1144040757645852724) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 7010456379322219577356) (lf 5302214727) (lf 5302214727)) (lf 2089087) (lf 9329049658))))) (node (node (node (node (node (lf 286725) (lf 1008916276754251848) (lf 286725) (lf 286725)) (node (lf 8486322024707295297670) (lf 1144050653250650164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 6272613637970259607564) (lf 7449862223) (lf 7449862223)) (lf 140203773386943)) (node (node (lf 109960357789828) (lf 119852807651356) (lf 109960357789828) (lf 109960357789828)) (node (lf 3959873587) (lf 8634085142770878251080) (lf 3959873587) (lf 3959873587)) (node (lf 14161600663) (lf 7674737328758622568468) (lf 14161600663) (lf 14161600663)) (lf 3244331)) (node (node (lf 1204243) (lf 123151745237032) (lf 1204243) (lf 1204243)) (node (lf 17114325167) (lf 9371999954911015813216) (lf 17114325167) (lf 17114325167)) (node (lf 15772459235) (lf 6789194543922755797030) (lf 15772459235) (lf 15772459235)) (lf 3539291)) (node (node (lf 2080595991) (lf 1026937269984591916) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453701) (lf 6272631650169745866760) (lf 44535120453701) (lf 44535120453701)) (lf 62129856929895) (lf 139646432673803))) (node (node (node (lf 1597575) (lf 1008926169741606923) (lf 1597575) (lf 1597575)) (node (lf 58827831861283) (lf 1008906379606097974) (lf 58827831861283) (lf 58827831861283)) (node (lf 62127843385361) (lf 7674737324360576057356) (lf 62127843385361) (lf 62127843385361)) (lf 3350935)) (node (node (lf 81000833945388945089052676) (lf 1026930672914726940) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93696104730989123407855654) (lf 954875278705459276) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232909905947) (lf 7305649325995941199894) (lf 52232909905947) (lf 52232909905947)) (lf 3522869)) (node (node (lf 5704491029) (lf 1026932871938015272) (lf 5704491029) (lf 5704491029)) (node (lf 5033730115) (lf 5460866824533992112136) (lf 5033730115) (lf 5033730115)) (node (lf 125909249589412) (lf 8781587021274110623786) (lf 125909249589412) (lf 125909249589412)) (lf 3457383)) (node (node (lf 1318945) (lf 1144050653250650156) (lf 1318945) (lf 1318945)) (node (lf 13490495625) (lf 7305703361494888349704) (lf 13490495625) (lf 13490495625)) (lf 140203773485231) (lf 128652189450280))) (node (node (node (lf 2483200005) (lf 1117019160754192486) (lf 2483200005) (lf 2483200005)) (node (lf 3288719403) (lf 1008922871206674490) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 7231817312605183361044) (lf 6107603027) (lf 6107603027)) (lf 3326223)) (node (node (lf 1302667) (lf 123152819290140) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651925142) (lf 9150593983432754987092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701855) (lf 7010483408616565243930) (lf 69825498701855) (lf 69825498701855)) (lf 3227973)) (node (node (lf 2214780949) (lf 123152819290152) (lf 2214780949) (lf 2214780949)) (node (lf 55530505183301) (lf 7231790284410349322248) (lf 55530505183301) (lf 55530505183301)) (lf 127008828350631) (lf 3252619)) (node (node (lf 15235080355) (lf 1026930672914726964) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 8191291192222633558024) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 679987) (lf 100064618266676))) (node (node (node (lf 188423) (lf 123151745089564) (lf 188423) (lf 188423)) (node (lf 16040452267) (lf 1144050653250650170) (lf 16040452267) (lf 16040452267)) (node (lf 186922681532436) (lf 7231862348601457147924) (lf 186922681532436) (lf 186922681532436)) (lf 3522845)) (node (node (lf 3288473609) (lf 7516553256) (lf 3288473609) (lf 3288473609)) (node (lf 16644513974) (lf 9150612001129799385178) (lf 16644513974) (lf 16644513974)) (node (lf 17114587295) (lf 6494001601647080685604) (lf 17114587295) (lf 17114587295)) (lf 3178833)) (node (node (lf 86871821664394) (lf 1008906378532012076) (lf 86871821664394) (lf 86871821664394)) (node (lf 8412670172896167502018) (lf 7674521149379438624776) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 61030076604459) (lf 2953019403)) (node (node (lf 15302172804) (lf 1026943867054456884) (lf 15302172804) (lf 15302172804)) (node (lf 114912724033677) (lf 8781316788803793485836) (lf 114912724033677) (lf 114912724033677)) (lf 2040055) (lf 100064618741814)))) (node (node (node (node (lf 548875) (lf 109960491827272) (lf 548875) (lf 548875)) (node (lf 31339370061863) (lf 8265042165009354391606) (lf 31339370061863) (lf 31339370061863)) (node (lf 16040730831) (lf 7305631306099873546252) (lf 16040730831) (lf 16040730831)) (lf 140203706269886)) (node (node (lf 221195) (lf 7516618780) (lf 221195) (lf 221195)) (node (lf 1387139475112869924) (lf 1026930673720262728) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1108007568218308758) (lf 5903651740395191353366) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3457325)) (node (node (lf 10134659219) (lf 139646432919592) (lf 10134659219) (lf 10134659219)) (node (lf 1564849) (lf 9150621013826612281444) (lf 1564849) (lf 1564849)) (node (lf 15504007331) (lf 7010591501604692099110) (lf 15504007331) (lf 15504007331)) (lf 3318163)) (node (node (lf 6375596055) (lf 1117012562409111596) (lf 6375596055) (lf 6375596055)) (node (lf 1477224663142137864) (lf 6272640657369000624136) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 69826572574767) (lf 9328558120))) (node (node (node (lf 1335443) (lf 1117012563684425818) (lf 1335443) (lf 1335443)) (node (lf 1053937981793255562) (lf 9150620988537844842550) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 101553901350691461298454544) (lf 6124994653782087483412) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3293449)) (node (node (lf 112159850864778) (lf 1117004865827602460) (lf 112159850864778) (lf 112159850864778)) (node (lf 105015777091751) (lf 9150593979034708475980) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224209946) (lf 7305703369191469744150) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3391803)) (node (node (lf 116558232961156) (lf 1026937269984591912) (lf 116558232961156) (lf 116558232961156)) (node (lf 13356277955) (lf 6051162634893771505672) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012120989734) (lf 7674674293757002055728) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3457387)) (node (node (lf 10625756950164884652048) (lf 1026920777309929524) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1646729) (lf 8781442887394336833544) (lf 1646729) (lf 1646729)) (lf 1144045712696983726) (lf 136347495235595))) (node (node (node (lf 10000343173) (lf 136348502524016) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 1117012562409111610) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 6272613642368306118676) (lf 14698586323) (lf 14698586323)) (lf 3277079)) (node (node (lf 1433735) (lf 1144039658134208540) (lf 1433735) (lf 1433735)) (node (lf 1515577) (lf 9371972926716181774420) (lf 1515577) (lf 1515577)) (node (lf 12913288357382577569822) (lf 8191075029336124031002) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3227975)) (node (node (lf 3825475607) (lf 1144039658134208552) (lf 3825475607) (lf 3825475607)) (node (lf 97926681079912863791333380) (lf 8191020976244990836744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 135805189808295) (lf 3449251)) (node (node (lf 1351717) (lf 1117004865827602484) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 5903624713299868942348) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023603) (lf 125353654517812))) (node (node (node (lf 1237127) (lf 136347495235612) (lf 1237127) (lf 1237127)) (node (lf 1450033) (lf 8265096218100487585864) (lf 1450033) (lf 1450033)) (node (lf 117112082825364) (lf 6789149498030877360148) (lf 117112082825364) (lf 117112082825364)) (lf 3227941)) (node (node (lf 5436219409) (lf 109955995041832) (lf 5436219409) (lf 5436219409)) (node (lf 1414162721943142426) (lf 1144034160576168026) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332689952801) (lf 6789167521225479897124) (lf 53332689952801) (lf 53332689952801)) (lf 3293521)) (node (node (lf 18143888236565) (lf 112155286781996) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670172895966150788) (lf 7674539163777948139528) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1630361895557480490) (lf 100064886702108)) (node (node (lf 56628540137507) (lf 1117015860944044084) (lf 56628540137507) (lf 56628540137507)) (node (lf 112713499443340) (lf 6272568601973985820684) (lf 112713499443340) (lf 112713499443340)) (lf 17114783927) (lf 1144014369970962486)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117004865827602443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 8043735279319965663286) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 7453232280287582666764) (lf 14966972615) (lf 14966972615)) (lf 991345)) (node (node (lf 1269899) (lf 100063074762780) (lf 1269899) (lf 1269899)) (node (lf 1387139475112755220) (lf 1035937872975020104) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1843401) (lf 6493974572352735019030) (lf 1843401) (lf 1843401)) (lf 3244337)) (node (node (lf 10403111059) (lf 1008916274136809512) (lf 10403111059) (lf 10403111059)) (node (lf 12819243169) (lf 9372063007504822370404) (lf 12819243169) (lf 12819243169)) (node (lf 195719848542276) (lf 7674674288259443916838) (lf 195719848542276) (lf 195719848542276)) (lf 3375461)) (node (node (lf 12819112095) (lf 1053965465221333036) (lf 12819112095) (lf 12819112095)) (node (lf 14027399367) (lf 7305658325498614562824) (lf 14027399367) (lf 14027399367)) (lf 110620845065368920025317422) (lf 109955994943499))) (node (node (node (lf 1089541) (lf 123152819290123) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 981894675969933370) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085524113) (lf 7305586274501646270484) (lf 123709085524113) (lf 123709085524113)) (lf 3244301)) (node (node (lf 385035) (lf 1053958868151468060) (lf 385035) (lf 385035)) (node (lf 105015642841239) (lf 8412697198885266473044) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 7305793441184017317910) (lf 120410684874907) (lf 120410684874907)) (lf 3522875)) (node (node (lf 14228299908) (lf 1008926169741606952) (lf 14228299908) (lf 14228299908)) (node (lf 13624729795) (lf 5534689829625983565832) (lf 13624729795) (lf 13624729795)) (node (lf 16577847527) (lf 7305793459875714990136) (lf 16577847527) (lf 16577847527)) (lf 3244399)) (node (node (lf 2885984291) (lf 123151745237044) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 7453313342881852227592) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 9372022478413690945710) (lf 3892674571))) (node (node (node (lf 11074117765) (lf 139646433361931) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 1144037459110920250) (lf 7449468967) (lf 7449468967)) (node (lf 1728707) (lf 7231844334202947633172) (lf 1728707) (lf 1728707)) (lf 3424537)) (node (node (lf 1695919) (lf 139646433361948) (lf 1695919) (lf 1695919)) (node (lf 3825655849) (lf 1117009263874408532) (lf 3825655849) (lf 3825655849)) (node (lf 17114603743) (lf 6789167515727921758234) (lf 17114603743) (lf 17114603743)) (lf 3408201)) (node (node (lf 3825377289) (lf 139646433361960) (lf 3825377289) (lf 3825377289)) (node (lf 125908377182403) (lf 6051207670890045292552) (lf 125908377182403) (lf 125908377182403)) (lf 16711999689) (lf 3219847)) (node (node (lf 55528894341157) (lf 1035944469373550644) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 6493920523659648335884) (lf 42336231399437) (lf 42336231399437)) (lf 135255098540210) (lf 136348770959412))) (node (node (node (lf 4899020805) (lf 116553870049308) (lf 4899020805) (lf 4899020805)) (node (lf 11215841098488869093392) (lf 8412697192288196706376) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1827015) (lf 6789194534027151147028) (lf 1827015) (lf 1827015)) (lf 3260711)) (node (node (lf 14026940557) (lf 136347495333928) (lf 14026940557) (lf 14026940557)) (node (lf 69823216705591) (lf 9150612004428334268512) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025113761) (lf 7231916400593078714404) (lf 123710025113761) (lf 123710025113761)) (lf 3424597)) (node (node (lf 1279039888305635348) (lf 981894675969933356) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 56630151028807) (lf 6789122469836043321352) (lf 56630151028807) (lf 56630151028807)) (lf 131407411765419) (lf 123154362794012)) (node (node (lf 88859811120685952352403462) (lf 1144039658134208564) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 6125012663782550487052) (lf 5436465223) (lf 5436465223)) (lf 2039929) (lf 123154631229498)))) (node (node (node (node (lf 1335429) (lf 1053958868151468043) (lf 1335429) (lf 1335429)) (node (lf 10920724719606218129416) (lf 8265123229802647207990) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 53331750395977) (lf 7305739392490930634764) (lf 53331750395977) (lf 53331750395977)) (lf 3187075)) (node (node (lf 42333143965709) (lf 139646432919580) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772698647) (lf 9371999941716876279880) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711950549) (lf 7674566193072293806102) (lf 16711950549) (lf 16711950549)) (lf 3391797)) (node (node (lf 14161240211) (lf 1117002666804314152) (lf 14161240211) (lf 14161240211)) (node (lf 12416589985) (lf 1117021358502314090) (lf 12416589985) (lf 12416589985)) (node (lf 195719848296484) (lf 7674728331454972461094) (lf 195719848296484) (lf 195719848296484)) (lf 3506533)) (node (node (lf 14966579355) (lf 125351842578476) (lf 14966579355) (lf 14966579355)) (node (lf 13490512009) (lf 6494019600652427411464) (lf 13490512009) (lf 13490512009)) (lf 140203773485287) (lf 123151745089547))) (node (node (node (lf 4630585349) (lf 1117015862219309152) (lf 4630585349) (lf 4630585349)) (node (lf 1351106279510458380) (lf 1117002666804314170) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1008921229322190992) (lf 6125012668180596998164) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3211535)) (node (node (lf 1187975) (lf 1008926169741606940) (lf 1187975) (lf 1187975)) (node (lf 135802505322647) (lf 8412724220483030745172) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410617757850) (lf 6051252716781923729434) (lf 120410617757850) (lf 120410617757850)) (lf 3309887)) (node (node (lf 10256632915856606773254) (lf 1144034160575987752) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235375299) (lf 6124985639985762959368) (lf 15235375299) (lf 15235375299)) (node (lf 16577781927) (lf 7674737348549831868472) (lf 16577781927) (lf 16577781927)) (lf 3342703)) (node (node (lf 12013838499) (lf 918844280247222324) (lf 12013838499) (lf 12013838499)) (node (lf 129206375243971) (lf 7674728314962298044424) (lf 129206375243971) (lf 129206375243971)) (lf 974931) (lf 9329049644))) (node (node (node (lf 13221798021) (lf 2953117724) (lf 13221798021) (lf 13221798021)) (node (lf 12819243183) (lf 1117019159478976570) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 6125057704176870785044) (lf 1744981) (lf 1744981)) (lf 3375389)) (node (node (lf 2214731789) (lf 119852807585832) (lf 2214731789) (lf 2214731789)) (node (lf 66524279119913) (lf 8486511200076538052698) (lf 66524279119913) (lf 66524279119913)) (node (lf 17114587355) (lf 7674674284960909033504) (lf 17114587355) (lf 17114587355)) (lf 3244363)) (node (node (lf 50031738724379) (lf 123151745187884) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377247941) (lf 6789077433839769534472) (lf 125908377247941) (lf 125908377247941)) (lf 15436906696) (lf 9060024331)) (node (node (lf 15302172834) (lf 1008926169741606964) (lf 15302172834) (lf 15302172834)) (node (lf 1495237412451287052) (lf 7305577262904345001996) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 8121147447) (lf 954863185889493046))) (node (node (node (lf 79791760605864921497911300) (lf 136347495268380) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879694480) (lf 9150566955237920948296) (lf 11879694480) (lf 11879694480)) (node (lf 1630359) (lf 7674674278363839266836) (lf 1630359) (lf 1630359)) (lf 3457321)) (node (node (lf 11879587985) (lf 1026920777309929512) (lf 11879587985) (lf 11879587985)) (node (lf 96114251522628260181950494) (lf 9150621011627589025888) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913040483) (lf 7305739405685070168100) (lf 6913040483) (lf 6913040483)) (lf 3359067)) (node (node (lf 2214846491) (lf 981896874993221676) (lf 2214846491) (lf 2214846491)) (node (lf 12027736546106405347334) (lf 7453205256490795139080) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 130857655943338) (lf 136348502523932)) (node (node (lf 819750800901554310) (lf 128650377510964) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989323) (lf 7231817308207136849932) (lf 6375989323) (lf 6375989323)) (lf 8523604031) (lf 136347495383051))))) (node (node (node (node (node (lf 548869) (lf 109958679560199) (lf 548869) (lf 548869)) (node (lf 26940786663461) (lf 1008906378532044854) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448523) (lf 6789122472035066576908) (lf 14027448523) (lf 14027448523)) (lf 140204243271902)) (node (node (lf 109960827576454) (lf 123151745187868) (lf 109960827576454) (lf 109960827576454)) (node (lf 12282388643) (lf 1008916275210747976) (lf 12282388643) (lf 12282388643)) (node (lf 14966907031) (lf 8191246162823429537812) (lf 14966907031) (lf 14966907031)) (lf 3309867)) (node (node (lf 1543675923) (lf 128649974464552) (lf 1543675923) (lf 1543675923)) (node (lf 17114325151) (lf 1117015860944175200) (lf 17114325151) (lf 17114325151)) (node (lf 15369789635) (lf 7305703377987562766374) (lf 15369789635) (lf 15369789635)) (lf 3162463)) (node (node (lf 4228112411) (lf 116555749425196) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 6493992579054663139336) (lf 40136939708425) (lf 40136939708425)) (lf 69826572574827) (lf 9328492584))) (node (node (node (lf 1204363) (lf 1008926172627337306) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 9150593966940080570422) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553310987325458780586000) (lf 5682272796012252938260) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3178761)) (node (node (lf 81000834017446539126980612) (lf 109958679560220) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93696104730989123407855638) (lf 9150566957436944203852) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232909840411) (lf 6789149499130388987926) (lf 52232909840411) (lf 52232909840411)) (lf 3359031)) (node (node (lf 5704687637) (lf 1117004865827602472) (lf 5704687637) (lf 5704687637)) (node (lf 5033746499) (lf 5534653800828964536328) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 7231952435987167510576) (lf 1892455) (lf 1892455)) (lf 3359083)) (node (node (lf 6509830173) (lf 900819985864507444) (lf 6509830173) (lf 6509830173)) (node (lf 13490495625) (lf 7453277314084833198088) (lf 13490495625) (lf 13490495625)) (lf 140203773452495) (lf 9060614184))) (node (node (node (lf 4630683653) (lf 128652189499498) (lf 4630683653) (lf 4630683653)) (node (lf 3288719399) (lf 116555749425210) (lf 3288719399) (lf 3288719399)) (node (lf 6107586627) (lf 7305604288900155785236) (lf 6107586627) (lf 6107586627)) (lf 3162391)) (node (node (lf 1433739) (lf 1117015860944044060) (lf 1433739) (lf 1433739)) (node (lf 9076626847213796245654) (lf 9371954912317672259668) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12913153249393756454942) (lf 7231844337501482516506) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342661)) (node (node (lf 1543675913) (lf 1117015860944044072) (lf 1543675913) (lf 1543675913)) (node (lf 55531042054213) (lf 7305577260705321746440) (lf 55531042054213) (lf 55531042054213)) (lf 135805726941383) (lf 3375481)) (node (node (lf 12013887651) (lf 109958679560244) (lf 12013887651) (lf 12013887651)) (node (lf 8634004080183119200394) (lf 8781587002582412951560) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1666396739890462770) (lf 100059182432267))) (node (node (node (lf 319495) (lf 125351036780572) (lf 319495) (lf 319495)) (node (lf 12819226791) (lf 918844282663174216) (lf 12819226791) (lf 12819226791)) (node (lf 14295916741) (lf 7305649324896429572116) (lf 14295916741) (lf 14295916741)) (lf 3277089)) (node (node (lf 5435957257) (lf 136347495268392) (lf 5435957257) (lf 5435957257)) (node (lf 34638576050203) (lf 9150621008329054142554) (lf 34638576050203) (lf 34638576050203)) (node (lf 9371954918371161129118) (lf 6789149506826970382372) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211601)) (node (node (lf 119857371897994) (lf 100063074762796) (lf 119857371897994) (lf 119857371897994)) (node (lf 7822338331541218279556) (lf 8191029983444245594120) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1630363545429098570) (lf 9060122652)) (node (node (lf 1368103) (lf 1035951066443415604) (lf 1368103) (lf 1368103)) (node (lf 114362968260804) (lf 5682272791614206427148) (lf 114362968260804) (lf 114362968260804)) (lf 16712130743) (lf 100064887177270)))) (node (node (node (node (lf 286739) (lf 1117002667811340360) (lf 286739) (lf 286739)) (node (lf 26940786663433) (lf 8412616117599299239990) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893198023) (lf 7231862344203410636812) (lf 13893198023) (lf 13893198023)) (lf 1040505)) (node (node (lf 352267) (lf 136347495333916) (lf 352267) (lf 352267)) (node (lf 1387139475112869908) (lf 9150611991234194735176) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1843413) (lf 6272586621870053474326) (lf 1843413) (lf 1843413)) (lf 3522861)) (node (node (lf 10403094675) (lf 918844280247222312) (lf 10403094675) (lf 10403094675)) (node (lf 1564833) (lf 9150639028225121796196) (lf 1564833) (lf 1564833)) (node (lf 15772442819) (lf 7231952430489609371686) (lf 15772442819) (lf 15772442819)) (lf 3342687)) (node (node (lf 6375858207) (lf 1144034160575987756) (lf 6375858207) (lf 6375858207)) (node (lf 13490512069) (lf 6494001586253917896712) (lf 13490512069) (lf 13490512069)) (lf 69826438324327) (lf 100064618266664))) (node (node (node (lf 1597587) (lf 1144034161448697946) (lf 1597587) (lf 1597587)) (node (lf 128654538793098) (lf 1053942375879884854) (lf 128654538793098) (lf 128654538793098)) (node (lf 123709085573325) (lf 6493929535256949604372) (lf 123709085573325) (lf 123709085573325)) (lf 3326217)) (node (node (lf 112159649513604) (lf 981901273039798300) (lf 112159649513604) (lf 112159649513604)) (node (lf 105015777091735) (lf 9150621000632472748108) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558295504352788506) (lf 7305739397988488773654) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440955)) (node (node (lf 14228299922) (lf 116555749425192) (lf 14228299922) (lf 14228299922)) (node (lf 13624713411) (lf 6272523563778688778248) (lf 13624713411) (lf 13624713411)) (node (lf 16040911075) (lf 8781478938181588418608) (lf 16040911075) (lf 16040911075)) (lf 3506539)) (node (node (lf 15100813457) (lf 100063074762804) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 7010591485112017682440) (lf 1663051) (lf 1663051)) (lf 1076488969238724782) (lf 136348770959400))) (node (node (node (lf 11074084997) (lf 136347495825419) (lf 11074084997) (lf 11074084997)) (node (lf 4228243499) (lf 1144034160575987770) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 6493974571253223391252) (lf 14295916739) (lf 14295916739)) (lf 3293463)) (node (node (lf 1695879) (lf 1117019159478976540) (lf 1695879) (lf 1695879)) (node (lf 31339772813353) (lf 9150621005030519259220) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101321435) (lf 6789140494130157486106) (lf 15101321435) (lf 15101321435)) (lf 3260743)) (node (node (lf 3825393673) (lf 1117019159478976552) (lf 3825393673) (lf 3825393673)) (node (lf 125907571876035) (lf 8781316786604770230280) (lf 125907571876035) (lf 125907571876035)) (lf 9076870067985174806694) (lf 3473785)) (node (node (lf 29140078370853) (lf 981901273039798324) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 6051198665889813790732) (lf 1679437) (lf 1679437)) (lf 1859795) (lf 7516618763))) (node (node (node (lf 1368199) (lf 139646432772124) (lf 1368199) (lf 1368199)) (node (lf 26941189365801) (lf 954873079682203720) (lf 26941189365801) (lf 26941189365801)) (node (lf 1827027) (lf 7674593213570546450452) (lf 1827027) (lf 1827027)) (lf 3162407)) (node (node (lf 9731940489) (lf 119852807651368) (lf 9731940489) (lf 9731940489)) (node (lf 1564735) (lf 9372063002007264231514) (lf 1564735) (lf 1564735)) (node (lf 1585320401457250336) (lf 7231889378995314442276) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342673)) (node (node (lf 18143888236557) (lf 123151745237036) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670172896167501956) (lf 6051252706886319079432) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 13355938164155175485482) (lf 3892543499)) (node (node (lf 88858040197222780681601030) (lf 1144037459110920244) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114362968211596) (lf 6493929530858903093260) (lf 114362968211596) (lf 114362968211596)) (lf 2023655) (lf 112159514787898)))) (node (node (node (node (lf 1106053) (lf 1117004867103031372) (lf 1106053) (lf 1106053)) (node (lf 31338833158153) (lf 8265096208204882935862) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040714439) (lf 6789167508031340363788) (lf 16040714439) (lf 16040714439)) (lf 991329)) (node (node (lf 1400971) (lf 1116992771199516700) (lf 1400971) (lf 1400971)) (node (lf 1499191) (lf 9371981927318366765128) (lf 1499191) (lf 1499191)) (node (lf 2040033) (lf 6789122477532624715798) (lf 2040033) (lf 2040033)) (lf 3309873)) (node (node (lf 12013723795) (lf 1026930672914726952) (lf 12013723795) (lf 12013723795)) (node (lf 1515697) (lf 9150639029324633423974) (lf 1515697) (lf 1515697)) (node (lf 195719848542244) (lf 8191183122324250886182) (lf 195719848542244) (lf 195719848542244)) (lf 3391845)) (node (node (lf 14966595743) (lf 123152819290156) (lf 14966595743) (lf 14966595743)) (node (lf 14027399367) (lf 7453232278088559411208) (lf 14027399367) (lf 14027399367)) (lf 110621361578709332567638062) (lf 109960491499560))) (node (node (node (lf 872488965) (lf 123154631360608) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 1008916274136809530) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322191048) (lf 7674521155976508391444) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3260685)) (node (node (lf 647179) (lf 116555749425180) (lf 647179) (lf 647179)) (node (lf 100617327796375) (lf 8486484175180238897236) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060489244874) (lf 7674728322658879438870) (lf 122060489244874) (lf 122060489244874)) (lf 3162431)) (node (node (lf 1237015) (lf 1053962166686400552) (lf 1237015) (lf 1237015)) (node (lf 14161600707) (lf 5682263782215928414216) (lf 14161600707) (lf 14161600707)) (node (lf 16040911047) (lf 7453367412465659838520) (lf 16040911047) (lf 16040911047)) (lf 3260783)) (node (node (lf 2886000675) (lf 7516667956) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 7674674271766769500168) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7584210993) (lf 116557292929068))) (node (node (node (lf 13221601413) (lf 1144050653854679160) (lf 13221601413) (lf 13221601413)) (node (lf 7449600047) (lf 125351842578490) (lf 7449600047) (lf 7449600047)) (node (lf 1728659) (lf 7305631310497920057364) (lf 1728659) (lf 1728659)) (lf 3195163)) (node (node (lf 7600842271574581133446) (lf 3892674600) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 66524279136297) (lf 1144030862041284692) (lf 66524279136297) (lf 66524279136297)) (node (lf 140202833862863) (lf 6789149504627947126816) (lf 140202833862863) (lf 140202833862863)) (lf 3457353)) (node (node (lf 3825475593) (lf 1144050653250650152) (lf 3825475593) (lf 3825475593)) (node (lf 125907840344261) (lf 6124994647185017716744) (lf 125907840344261) (lf 125907840344261)) (lf 16711983305) (lf 3416479)) (node (node (lf 88253503491431971867082756) (lf 116555749425204) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 6789068428839538032652) (lf 44535388872717) (lf 44535388872717)) (lf 2023543) (lf 139646432870411))) (node (node (node (lf 2751602697) (lf 123151745122332) (lf 2751602697) (lf 2751602697)) (node (lf 91882494582086001678942224) (lf 8486484168583169130568) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 2023647) (lf 7674638249566820237332) (lf 2023647) (lf 2023647)) (lf 3309863)) (node (node (lf 10805715081) (lf 139646432870440) (lf 10805715081) (lf 10805715081)) (node (lf 11732412989545260630046) (lf 9371972933313251541088) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101206689) (lf 7305703376888051138596) (lf 15101206689) (lf 15101206689)) (lf 3473749)) (node (node (lf 1279038238836817932) (lf 1008916274136809516) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12027628456416746422278) (lf 7010483398720960593928) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 129207851638955) (lf 123151744991243)) (node (node (lf 100617059360931) (lf 126451354222644) (lf 100617059360931) (lf 100617059360931)) (node (lf 6376005711) (lf 6272586616372495335436) (lf 6376005711) (lf 6376005711)) (lf 206716307161144) (lf 128652189450298)))) (node (node (node (node (lf 1597573) (lf 1117009263874179083) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 981884781841825846) (lf 1400875) (lf 1400875)) (node (lf 62127843418185) (lf 7453313345080875483148) (lf 62127843418185) (lf 62127843418185)) (lf 3195139)) (node (node (lf 42333143932933) (lf 918844280247222300) (lf 42333143932933) (lf 42333143932933)) (node (lf 30239992635415) (lf 1117002666804641864) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711950537) (lf 8191075027137100775446) (lf 16711950537) (lf 16711950537)) (lf 3424565)) (node (node (lf 7748434236364146507923) (lf 1144024264971190312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104465954111648) (lf 1144042956669190250) (lf 104465954111648) (lf 104465954111648)) (node (lf 15369789637) (lf 7674737338654227218470) (lf 15369789637) (lf 15369789637)) (lf 3539301)) (node (node (lf 12819095703) (lf 1117019159478976556) (lf 12819095703) (lf 12819095703)) (node (lf 14027399365) (lf 6789167505832317108232) (lf 14027399365) (lf 14027399365)) (lf 131407411994831) (lf 123154631229480))) (node (node (node (lf 1409392645) (lf 1117018059967332363) (lf 1409392645) (lf 1409392645)) (node (lf 1351104630041640972) (lf 112157702848570) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1008921229322158224) (lf 6272586620770541846548) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3244303)) (node (node (lf 1302673) (lf 119854284357660) (lf 1302673) (lf 1302673)) (node (lf 135801968320663) (lf 8486511196778003169364) (lf 135801968320663) (lf 135801968320663)) (node (lf 999919527894007962) (lf 6125039693076896153626) (lf 999919527894007962) (lf 999919527894007962)) (lf 3350935)) (node (node (lf 12282159251) (lf 1026943867054456872) (lf 12282159251) (lf 12282159251)) (node (lf 8338874188302428700867) (lf 6493920521460625080328) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15503777959) (lf 8781587028970692018232) (lf 15503777959) (lf 15503777959)) (lf 3482023)) (node (node (lf 15235063971) (lf 954873077803057204) (lf 15235063971) (lf 15235063971)) (node (lf 129207314784459) (lf 8781532959386884407304) (lf 129207314784459) (lf 129207314784459)) (lf 974899) (lf 136347495268359))) (node (node (node (lf 7231862348606289805445) (lf 3489988636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040468655) (lf 1117021358502264890) (lf 16040468655) (lf 16040468655)) (node (lf 186922681647172) (lf 6272631656766815633428) (lf 186922681647172) (lf 186922681647172)) (lf 3440925)) (node (node (lf 3288473613) (lf 123151745122344) (lf 3288473613) (lf 3288473613)) (node (lf 8120639541) (lf 1008926170815397978) (lf 8120639541) (lf 8120639541)) (node (lf 14967070879) (lf 8191210140623480274976) (lf 14967070879) (lf 14967070879)) (lf 3260747)) (node (node (lf 50031738740763) (lf 7516618796) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747289221) (lf 7231799291609604079624) (lf 117111747289221) (lf 117111747289221)) (lf 16644882632) (lf 123154362793995)) (node (node (lf 125355399856260) (lf 119854284357684) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495239061920055308) (lf 7453151215494289850380) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 7986798647) (lf 981884783653765174))) (node (node (node (lf 79174032212100) (lf 139646432804892) (lf 79174032212100) (lf 79174032212100)) (node (lf 1466419) (lf 9371927884122838220872) (lf 1466419) (lf 1466419)) (node (lf 2023575) (lf 8191183112428646236180) (lf 2023575) (lf 2023575)) (lf 3522857)) (node (node (lf 14027071633) (lf 100063074762792) (lf 14027071633) (lf 14027071633)) (node (lf 12819292335) (lf 9371981940512506298464) (lf 12819292335) (lf 12819292335)) (node (lf 7181475939) (lf 7674674287159932289060) (lf 7181475939) (lf 7181475939)) (lf 3391835)) (node (node (lf 2214846487) (lf 1117004865827602476) (lf 2214846487) (lf 2214846487)) (node (lf 12027736546106338197510) (lf 7674566185375712411656) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 129207784521898) (lf 136347495137291)) (node (node (lf 1035923583015338118) (lf 1117021358502264884) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 7305604284502109274124) (lf 7449731147) (lf 7449731147)) (lf 69826438225983) (lf 136348770959418))))) (node (node (node (node (node (lf 155659) (lf 109960223391816) (lf 155659) (lf 155659)) (node (lf 31338833174565) (lf 100063074795574) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027448519) (lf 7010483400919983849484) (lf 14027448519) (lf 14027448519)) (lf 140204243271870)) (node (node (lf 109960827576452) (lf 125351036878876) (lf 109960827576452) (lf 109960827576452)) (node (lf 12282388627) (lf 9150593976835685220424) (lf 12282388627) (lf 12282388627)) (node (lf 16577716375) (lf 7674755343157132083220) (lf 16577716375) (lf 16577716375)) (lf 3375405)) (node (node (lf 1812111379) (lf 7516667944) (lf 1812111379) (lf 1812111379)) (node (lf 1144019320927797406) (lf 1144037459111051360) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15369789603) (lf 7453277330577507614758) (lf 15369789603) (lf 15369789603)) (lf 3244383)) (node (node (lf 6375596059) (lf 1117009263874179116) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 6789140484234552836104) (lf 44535120453641) (lf 44535120453641)) (lf 69826572574823) (lf 9060122664))) (node (node (node (lf 1335435) (lf 119856096477274) (lf 1335435) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 1026920778115612726) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901283135817486237712) (lf 5903633724897170210836) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3211529)) (node (node (lf 79174300680324) (lf 1117002666804314140) (lf 79174300680324) (lf 79174300680324)) (node (lf 101717107957927) (lf 8412724216084984234060) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224275530) (lf 7305658333195195957270) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3408183)) (node (node (lf 46732801187861) (lf 981901273039798312) (lf 46732801187861) (lf 46732801187861)) (node (lf 5570617411) (lf 5682227753418909384712) (lf 5570617411) (lf 5570617411)) (node (lf 61029808136231) (lf 7305739412282139934768) (lf 61029808136231) (lf 61029808136231)) (lf 3391851)) (node (node (lf 53328528777233) (lf 954863182198259764) (lf 53328528777233) (lf 53328528777233)) (node (lf 1712329) (lf 7674638242969750470664) (lf 1712329) (lf 1712329)) (lf 140203773452463) (lf 9329049640))) (node (node (node (lf 4630814725) (lf 1117021358502264843) (lf 4630814725) (lf 4630814725)) (node (lf 4228259887) (lf 1144030862041055290) (lf 4228259887) (lf 4228259887)) (node (lf 6107586579) (lf 6051252713483388846100) (lf 6107586579) (lf 6107586579)) (lf 3211543)) (node (node (lf 1695883) (lf 125351842578460) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651826838) (lf 1026937270790029396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105785658228184424664121374) (lf 7305631313796454940698) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162439)) (node (node (lf 3825393685) (lf 1144037459110920232) (lf 3825393685) (lf 3825393685)) (node (lf 55531042086981) (lf 7453151213295266594824) (lf 55531042086981) (lf 55531042086981)) (lf 135805726941351) (lf 3408249)) (node (node (lf 15235113123) (lf 1117002666804314164) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478226456714) (lf 5534689831825006821388) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2023651) (lf 116557292929076))) (node (node (node (lf 581639) (lf 128649974317084) (lf 581639) (lf 581639)) (node (lf 16040452263) (lf 9150503904843137646664) (lf 16040452263) (lf 16040452263)) (node (lf 14295916693) (lf 7674584206371291693076) (lf 14295916693) (lf 14295916693)) (lf 3178789)) (node (node (lf 3288604689) (lf 139646432804904) (lf 3288604689) (lf 3288604689)) (node (lf 1414164371814629418) (lf 9150639022727563657306) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1843297) (lf 7305658340891777351716) (lf 1843297) (lf 1843297)) (lf 3244369)) (node (node (lf 119857170497674) (lf 1116992771199516716) (lf 119857170497674) (lf 119857170497674)) (node (lf 8412634141899923931268) (lf 5903651732698609958920) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1630363545429098538) (lf 3489890315)) (node (node (lf 30239724216359) (lf 1053965465221333044) (lf 30239724216359) (lf 30239724216359)) (node (lf 936861435992506508) (lf 5903633720499123699724) (lf 936861435992506508) (lf 936861435992506508)) (lf 17114783975) (lf 1116992772206690358)))) (node (node (node (node (lf 548883) (lf 1117002668079775816) (lf 548883) (lf 548883)) (node (lf 31338833174537) (lf 900819988549009462) (lf 31338833174537) (lf 31338833174537)) (node (lf 14966972619) (lf 7674584201973245181964) (lf 14966972619) (lf 14966972619)) (lf 1040497)) (node (node (lf 614411) (lf 139646432870428) (lf 614411) (lf 614411)) (node (lf 11363446580124630417428) (lf 9371972920119112007752) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1745097) (lf 6051252714582900473878) (lf 1745097) (lf 1745097)) (lf 3178801)) (node (node (lf 12013707411) (lf 954873077803057192) (lf 12013707411) (lf 12013707411)) (node (lf 12819308721) (lf 1117018059967430756) (lf 12819308721) (lf 12819308721)) (node (lf 15772442787) (lf 7305739406784581795878) (lf 15772442787) (lf 15772442787)) (lf 3440993)) (node (node (lf 10805829787) (lf 1026943867054456876) (lf 10805829787) (lf 10805829787)) (node (lf 13490512069) (lf 6789149491433807593480) (lf 13490512069) (lf 13490512069)) (lf 61030076833839) (lf 100059182333963))) (node (node (node (lf 1597603) (lf 1035951068658057312) (lf 1597603) (lf 1597603)) (node (lf 128654337392778) (lf 1116992771199991862) (lf 128654337392778) (lf 128654337392778)) (node (lf 123709085556937) (lf 6789077440436839301140) (lf 123709085556937) (lf 123709085556937)) (lf 3178765)) (node (node (lf 253969) (lf 1026937269984591900) (lf 253969) (lf 253969)) (node (lf 101717107859607) (lf 1117004865827897420) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 7674674279463350894614) (lf 122610245066955) (lf 122610245066955)) (lf 3473723)) (node (node (lf 116558232961156) (lf 1117009263874179112) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161584323) (lf 6493884492663606050824) (lf 14161584323) (lf 14161584323)) (node (lf 15504007367) (lf 7674728336952530599984) (lf 15504007367) (lf 15504007367)) (lf 3539307)) (node (node (lf 123156108132496) (lf 1116992771199516724) (lf 123156108132496) (lf 123156108132496)) (node (lf 58829979623499) (lf 7231952413996934955016) (lf 58829979623499) (lf 58829979623499)) (lf 1144045712696787118) (lf 139647305891880))) (node (node (node (lf 13221568645) (lf 136348770959472) (lf 13221568645) (lf 13221568645)) (node (lf 7449468971) (lf 123152819290170) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 6789122476433113088020) (lf 14295916691) (lf 14295916691)) (lf 3326231)) (node (node (lf 1433759) (lf 1117021358502264860) (lf 1433759) (lf 1433759)) (node (lf 3825655861) (lf 1053958868554301524) (lf 3825655861) (lf 3825655861)) (node (lf 123710025195727) (lf 6272640667264605274138) (lf 123710025195727) (lf 123710025195727)) (lf 3293511)) (node (node (lf 2214764553) (lf 1117021358502264872) (lf 2214764553) (lf 2214764553)) (node (lf 117111747289283) (lf 5682272789415183171592) (lf 117111747289283) (lf 117111747289283)) (lf 16711999717) (lf 3539321)) (node (node (lf 55528357437477) (lf 1008922871206674484) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921925) (lf 6124985642184786214924) (lf 44535388921925) (lf 44535388921925)) (lf 1859763) (lf 9329049652))) (node (node (node (lf 1630343) (lf 3490021404) (lf 1630343) (lf 1630343)) (node (lf 62125695688745) (lf 9150539933640156676168) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728711) (lf 6494019607249497178132) (lf 1728711) (lf 1728711)) (lf 3211559)) (node (node (lf 10805715085) (lf 123151745187880) (lf 10805715085) (lf 10805715085)) (node (lf 34638576148527) (lf 8634103170363527299168) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321425) (lf 7674611236765148987428) (lf 15101321425) (lf 15101321425)) (lf 3375445)) (node (node (lf 15944730714125) (lf 7516667948) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 6125039683181291503624) (lf 1630279) (lf 1630279)) (lf 131407411962059) (lf 116557292929052)) (node (node (lf 88859811084653856798556166) (lf 125351842578484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 7305586270103599759372) (lf 1695823) (lf 1695823)) (lf 16577781943) (lf 116553870163979)))) (node (node (node (node (lf 1138821) (lf 1144026464867303500) (lf 1138821) (lf 1138821)) (node (lf 31339370061833) (lf 954863184077553718) (lf 31339370061833) (lf 31339370061833)) (node (lf 16040845519) (lf 7010528436916257636364) (lf 16040845519) (lf 16040845519)) (lf 925793)) (node (node (lf 1663115) (lf 7516667932) (lf 1663115) (lf 1663115)) (node (lf 34638441930791) (lf 1053952271484534856) (lf 34638441930791) (lf 34638441930791)) (node (lf 2040009) (lf 7231844335302459260950) (lf 2040009) (lf 2040009)) (lf 3326257)) (node (node (lf 14161207443) (lf 1053952271081603112) (lf 14161207443) (lf 14161207443)) (node (lf 1515681) (lf 1117019159479058534) (lf 1515681) (lf 1515681)) (node (lf 1603336999258325028) (lf 8781478932684030279718) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424613)) (node (node (lf 10671579287) (lf 1117015860944044076) (lf 10671579287) (lf 10671579287)) (node (lf 1646791) (lf 7674593206973476683784) (lf 1646791) (lf 1646791)) (lf 110621361578709332299202606) (lf 116557292929064))) (node (node (node (lf 1409359877) (lf 1117015861950873696) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 1026930672914726970) (lf 26941055082509) (lf 26941055082509)) (node (lf 8265082710607389065360) (lf 8191029990041315360788) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3326221)) (node (node (lf 81605370723245044590002182) (lf 1117009263874179100) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642742935) (lf 981901274516242516) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489244826) (lf 7674737329858134196246) (lf 122060489244826) (lf 122060489244826)) (lf 3244351)) (node (node (lf 3691175955) (lf 119854284357672) (lf 3691175955) (lf 3691175955)) (node (lf 15235342531) (lf 5903624711100845686792) (lf 15235342531) (lf 15235342531)) (node (lf 16040911015) (lf 7674728341350577111096) (lf 16040911015) (lf 16040911015)) (lf 3285391)) (node (node (lf 11208532131) (lf 136347495383092) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 8191183105831576469512) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 62129856716849) (lf 123151745122315))) (node (node (node (lf 11074183301) (lf 1144050653250650123) (lf 11074183301) (lf 11074183301)) (node (lf 11879702699) (lf 1117018059967332410) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 7674566191972782178324) (lf 14698569923) (lf 14698569923)) (lf 3277083)) (node (node (lf 1187857) (lf 109955994976296) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 9372062998708729348180) (lf 8120639543) (lf 8120639543)) (node (lf 140202833862815) (lf 8191102054232423186464) (lf 140202833862815) (lf 140202833862815)) (lf 3162443)) (node (node (lf 1261038684136964104) (lf 116553870114860) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 125908377215173) (lf 6272568599774962565128) (lf 125908377215173) (lf 125908377215173)) (lf 136354878750920) (lf 3383707)) (node (node (lf 88255274378863047984037892) (lf 1117009263874179124) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1495239061920104516) (lf 7010429357724455305228) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 8523817079) (lf 100059450884107))) (node (node (node (lf 4899086345) (lf 125351036813340) (lf 4899086345) (lf 4899086345)) (node (lf 11216124826914795094032) (lf 8634058121173113978952) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1826967) (lf 7231952420594004721684) (lf 1826967) (lf 1826967)) (lf 3326247)) (node (node (lf 11879456905) (lf 900819985864507432) (lf 11879456905) (lf 11879456905)) (node (lf 11732696719070832476190) (lf 8634112177562782056544) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123709957996704) (lf 7674638258362913259556) (lf 123709957996704) (lf 123709957996704)) (lf 3490133)) (node (node (lf 1279039888305586188) (lf 109958679560236) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 98531217785703672605851654) (lf 7231844327605877866504) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 130857656139978) (lf 123154631229468)) (node (node (lf 127005338427555) (lf 1117019159478976564) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449747535) (lf 6789095450437302304780) (lf 7449747535) (lf 7449747535)) (lf 2039993) (lf 7516667915)))) (node (node (node (node (lf 1204359) (lf 1117009265149542484) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 9150566945342316298294) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192781) (lf 7674674273965792755724) (lf 62128917192781) (lf 62128917192781)) (lf 3252619)) (node (node (lf 42334217805837) (lf 954873077803057180) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638307581975) (lf 1144024264971518024) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354475966664) (lf 6272631657866327261206) (lf 136354475966664) (lf 136354475966664)) (lf 3473717)) (node (node (lf 1220629) (lf 954875276826345512) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 9372063010803357253738) (lf 1597507) (lf 1597507)) (node (lf 15369789605) (lf 6789194546121779052586) (lf 15369789605) (lf 15369789605)) (lf 3359079)) (node (node (lf 14966579351) (lf 136347495825452) (lf 14966579351) (lf 14966579351)) (node (lf 114912455598217) (lf 6789194527430081380360) (lf 114912455598217) (lf 114912455598217)) (lf 131407411994799) (lf 125353654517800))) (node (node (node (lf 2483134469) (lf 1117018061242564708) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510409228) (lf 1117004865827602490) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1008921229187940496) (lf 6789095454835348815892) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3260687)) (node (node (lf 1433745) (lf 1026943867054456860) (lf 1433745) (lf 1433745)) (node (lf 7010591510958326464662) (lf 8634085149367948017748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 6272613645666841002010) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 12282224791) (lf 1035951066443415592) (lf 12282224791) (lf 12282224791)) (node (lf 1613893) (lf 6789068426640514777096) (lf 1613893) (lf 1613893)) (lf 131407143526599) (lf 3359091)) (node (node (lf 11476983971) (lf 981894675969933364) (lf 11476983971) (lf 11476983971)) (node (lf 129207314800843) (lf 7674737322161552801800) (lf 129207314800843) (lf 129207314800843)) (lf 811091) (lf 136347495268363))) (node (node (node (lf 1105927) (lf 109955994943516) (lf 1105927) (lf 1105927)) (node (lf 11745452199) (lf 136347495825466) (lf 11745452199) (lf 11745452199)) (node (lf 186922681647124) (lf 6493992585651732906004) (lf 186922681647124) (lf 186922681647124)) (lf 3473693)) (node (node (lf 5435957261) (lf 125351036813352) (lf 5435957261) (lf 5435957261)) (node (lf 8120639529) (lf 9150593986731289870426) (lf 8120639529) (lf 8120639529)) (node (lf 140202699612367) (lf 7674728328156437577760) (lf 140202699612367) (lf 140202699612367)) (lf 3342667)) (node (node (lf 85232590831888008332066826) (lf 136347495333932) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907840311429) (lf 7305586267904576503816) (lf 125907840311429) (lf 125907840311429)) (lf 16644866248) (lf 126452897726475)) (node (node (lf 125355399856260) (lf 1117012562409111604) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724082885) (lf 7674512144379207122956) (lf 114912724082885) (lf 114912724082885)) (lf 17114800375) (lf 1008906381418037302))) (node (node (node (lf 900799099506311300) (lf 100059182432284) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3691421747) (lf 8412724213885960978504) (lf 3691421747) (lf 3691421747)) (node (lf 14967005383) (lf 7305793440084505690132) (lf 14967005383) (lf 14967005383)) (lf 3162411)) (node (node (lf 14027202705) (lf 1116992771199516712) (lf 14027202705) (lf 14027202705)) (node (lf 12819292319) (lf 1053965465624068192) (lf 12819292319) (lf 12819292319)) (node (lf 7181492323) (lf 6494019617145101828134) (lf 7181492323) (lf 7181492323)) (lf 3440987)) (node (node (lf 4228128799) (lf 981901273039798316) (lf 4228128799) (lf 4228128799)) (node (lf 8486430125394151096454) (lf 8191075019440519381000) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1071985919098699946) (lf 136348770959388)) (node (node (lf 1035927981061849222) (lf 136347495825460) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 6051252709085342334988) (lf 6375989319) (lf 6375989319)) (lf 140204310388959) (lf 918844284475113544))))))
set_option maxRecDepth 524288 in
private def p24642 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c622e2c7570b891c7e3ab87248e1b1d5c38f46bd8d7a1cea385c6bd0e191bb635e86ec8d8b1af436247098e161ce2360c7370e11199639b866480271d4c00946698ea61b0230ec7530cd1171639f85c48027187400946198c32004a17ac2e5030a093417a4e3180ca38c26fac06d1be9361604a8d849b0f02546c34d7780ae35da6bfc0951afd13ce07e84f28787025c1e140ad812202b20fdc06d03f50f1604b83c48793025c1e4420380da080a0ffc06d03fd07f603681fc840301b41004229812a08a2115c095045508b604a822c9a8702546a1422f812a08ba1bfc06f06fd05060358140810b01a404240a9812202a2055c09101550206034808082c7024c0b141678126059a6abc04d1aad356e07c8d5a9abb013c6ae4e5d84d237a26d9c06b1b65396e28680309cb308f472bc69f0d171cf43454e5581de029e04880a69ca701ac0c881408cff19fc112407d80d6064403e4e05832a13c40d74da989ca2e9622884ba8d771c2c35d467184a201940c28e050ce236a235bc20b174919c633887430d6d2e961078ba49ca3172430446df8d7a1b7a71ec06d1c79393e0db81dc8d031a041134d45812a3512726c2630b6518fe034804d010102de31f80b69c97184c5754e4981fe391e20480d49c8b19d40524e438736020203ec141003201f2043c04f010d39061c38e3f8b6e109a71ec53703f938ee0468dc09c731b1c3124e3780c2023c3118e149c6b0f3421c4e33864a381a6dfcdbf016d38c61258da89c5f0e0421e4e2d8d921b663a986d89c57025412b80d4878f025c1e3463980c202dc31c87510c4a01ec00187549c5303ec0d74e2789d2131a1e5c09707953896036825901a9388e1c484249c3b06140458e1c9c43030470fc0d304f538760848e1b853e3702708ce110795386601a80a49c2b0fc403083251c29385e0308e15870e0dda31ec63d016d384e37184269c23008c06a4db19b6202da31ec63d0c5201ea707c4f50879190e32180b69c1b11a424f4e0b817a3826067827a9c0f158c1db4d4f89d6353a30fc0610c3d36ae31c80b68eab36ac0f747418eaa1d042e24e0585ca0bd2701c6290d253806275842a9b7f36fc0f846b98e6e1ae26dac013016e36d430e46858e161a12361c7430d8537fe1d083648da31af43684dfd9b2e37b233ac675016d18ee31d80b69a9f02dc2158d4f0c7136ee0db8dba9bf718345884df98c5218ca355c7550d5537de37686bd0c6d374e04880f11ba5188631086ec9167048409288b29beb09640fd467b8d3e1cf433d4df38bee0b8a37ec7550df937be6f78b1e8e931d2c3a446418c8202da378c7550de137c6140828c9ae30a04174467f8cfe35c41394def8c262c726f6c281051537ae0cc83069b4703bc6d14de9881603526f3c41709c919b6076866c9bcb056c6eb4de3818216ba6d6c06b033a36b26ebc2811bad1a0605b8db50d0137863a8867e9bbf01346bc4ddd80d203e41d480849bb706d429381f29bb31d0c33846298e8618a26e0c063016e370409d4dd78516364c17446a98eae1aa2348c6810d2209d2318c7530c6137566d282749ba7014c0534dd18ea61a026dfcdbf0ce137260328dc89b7b05ec0b680b7014619d631c87510c5d19b60488049014d188e3688621816e188c321461b8cda19d430d86210c4a1b3c6de46cb8c7a02da30fc0b70c7218f430d861f0c4a1b2c6decdbd00f5373e19080b706ee18f46e6c7430d95372e33a870b0d9d37260da81ee9b8f0c941be4d5b809a356a6e2c0a104e618c4348c7530d21370e04b840501a919263a186489b8319246dfc7430c791a5631086949b7b00141bb4da38122368a322c7510c8936ee132806d055607ea32bc7370cad36e63a8866c8cab1d4c32a46c78ea21b1a6dbc0b70caa36d63a9863a9b6336c43204165812605926d9c10b0281192e32587370ce5078e04a81e29ac7025c6b14db183da36be31086748e4f1d543934dad855a05026d5c675016e188432041e384c208b20edc1db0036078a1d1c3a3010505a604981689b5306d40f64169822605a26d3c2731b4b02dc34787510c71368e02880a6810701a40414da1803a367e01781d8873f013c1cf407d81ea01f26cec09302d1268630686131341364e6c986a89b3707040e185d29b33056c0b94d978e8e1a6e3aa869a9b2b359401846a58eae1a926c9c7570d313646221845e8cbb1974379c74b0de5363e2ef86068df71d5c37d4d8d82420a326c5c28d1b13197434ec74b0d39361e13082289b0b097c1154d8386b60f9221fc3bd07c910d621a80c1087d360600c802d06c935fe0dc82289afb121423f811c9af701a407b807c9af301a41d580829aef043c0944d4b8666352a6bac097081a0ccc1e54d738cda35c63a8868e8d6b1d4435a4d6f818203440d7407f80d203d403f4d6d8d9a35ae39b864a9ad30dfc6b3c52f0a72174a6b2c1bb037a174a6b1c40f079535862fb849e9abf01a403e4d5d81ea3552382c7510e09356e03483a9010113ce2798d59881210f26abc06901ee02026aac069074a02026a9c4251aa31b1c6a7c7510dc5353612e85b09a97025c20683c29a8f025c1968d469a930654279840909c90e7e03480f9073e01fa6a3c3df080a0f0a6a2c2630459350e0df82289a830ebc2b447158eaa1c5269fc3af0959113e226844f00612aae20e84211555) (q (ReplayFast.packedGroup 6 0x25c0488017012a024c6698bf7043e08d43f081bd199920466f98f4d10223cfc796882d0c26205c04b8091002e025404988270f9e21140ad82d1037a2fdc11a8ccc902f184c04a8093102d20b630980950126087c40bc7cf05a2334c0ad882690233d3479f88351be63a3c04b8ea90c1a3d54408882d102e056c7a94f558c2602540498f4b104e21140ad821f19a60b543d348118c26031404b8091012a009c0498811104e027c0ad8bf51e9e087c10188450b3615ea7a9c0c50122009c049809f03f63d3a7a5c097012a39d40488029002e3d2a690c2f31a413d462c0860a9e9f2fdc5f2829b17e530fe6278c3f02da2f527a6c6130f753d2e1f583e9085e0da27a4c5151e8f1c6434f4d8d84fe36327a2c27f05193d0e2cb87090c813d06623816d1799312e0b88c8a987b025c04984d10971300e04a8c3d180605b40b78c4a980730f4048809517a205ac6014f3f8c261de279ec4fd043e159a3efc7df0c2e1f92796c09701263cb279dc39506fd3ce622f8f37851a3cd635186f89e5b112c25d4e8f81863a3a746c4bf0c11330e29685d2997f02440498cbd187605c45f9483b9d1a20ea61ec091012a024c5fa8cbf02e230f2628c4fd0a29310606280b904f5301e6038c40906b18543098834980f3cb4628816f180d31066208cc29e6702440498cc117ee05c461f4f31812e024c5d24f2f8c261fe2620cc4102e22fe2796c16b02da2f5a795c62306e93ca612f81bf03f93c9e12c8f20923f24ac48f8343121d3c960e281c70ba53c8e04682430c813c860db81fc9e3f0fe4192837d1c5a0eda30cc06503621862749c32b1d253c761fe83250a4e0df278dc52706f53c6609983ca9e2f023c1fd87109e2b09440c686ca9e2703740738b289e2308240d881d49e1f06640b14f0d83260352785c0fb1e13065406a4f07880e10e2782c6130c1a2a7a781c3d1079e2f62780c4150c093bfe07e80ef17bd38e61f983871c720dea77ec4a5076118d632b863501453bee04a826101a93be608281091791089602d80308367090c0d9823104493bde06980c103fa006c0404ef58b6e09da777c40d1ddd348610f85851a413bce27d85148267114425b412d826600640964ef184c635fa777c33306fd0db628987170e510d8e1b1801d06d93bb607980a89dd71a8c1454ee9877a3aa2773c6f10e2a144c2df845c9dcb112c2354ee386b611aa770c5f109153b7e2f882c29dbb0d6c2914edb9b2637c276cc5030aed3b5e1de84b49dab13042554ed38116023c76284430dfe1bcc22f45078a0e14140184ed1824e05d2767c11902c5196e354865a9d9b0a041754ecb837208aa764c08f011a3b1e27e856a9d8b110c2564deb84c237aa761c0650d9e37346d786cb001207ba760c08f07fa1c4275fc09101de035275ec01903b10bee17282fa9d7718c43644eb986ee38e671c807a9adb065407e8e468e77018c39d8d6d02753ade28485769d6b044c7294eb3832e044c0b14eb18bd2181a757c0f71aab013c6aa4ead832e0502755c52107420d9a754c451099a12d2753c18f02c53a9606f804107aa0292751c16302ca046c25a4691846206cc3484e9981ee3a626d8c08b00ca09440c28db09cb70e9c70345458a1e396a29fc53f0a8a174a750c29f05e90cd619b83350ba53a7e36883748d03023412682e50d013a7619783649d37101c1bf4e998752021274bc443094d3a566ec81ec9d270e3c1bf4e9187ea1c42747c02502813a3630b884e9d1701ac0ce80d49d1300ac0944e878bd2134c3044e859b5a3a0e00c8d5e9d03097413d4e7f852e19c273ec25b0342392273dc32106e939e635e86769cbb06740358e5c9cc3105c7304e7785760acc2e94e758a0615f2730c6031cc139ce28f85d29ce30a041734e6f87aa028a736c02f03bd39ae2908e698bee157a733c5250ab9399601783669cc71c4432186250da201ec00283749c271c447094e6184d216c22cac7090b29397e314807a9c8b1054195837e9c870c841bb4e418bd21812348c2430d2208920dec1d9037a15f271bc6e3084919fe29083688663023411881b30cfd0cbe198832f0ba538ce0c387109c4717a426986049b8b037401f82371b8938761cd863e9ad719cc6b5813a9c3337647184e1781e6029a703c5f70ab90b1e0298e54857f0afc2e582c69c03372c1bb467f848619fa6e2c0891b89376e0448e448eab01943aa4dbf80ca36fa6dec0db1b7935a60378d689b8f03ac7204dab87f238da30dc0670c351d5e0728e228ea70fd47004751848e09da3a5c08f1c0d1d0e0478e328e7f094470e473d80ce376a39dc3fb1b8d1ce60378e428e6f0fcc70b473181123862395c05703b101ee030807a83db01940f640a581120292112c08d0449057e045815e82c3022c0b0437980ce0de21bbc06706ed028604480a08767023c1d9437580ce0dd21bec06706f90dee033837a83e701940f941ef80ca07ba0f8c06503e104ee031813a8763023c1d843b5811e0ed2051c0890145089e0468226876f023c1db47218e961c82329c74b0ca51c5e3a587168cd71d0c33547118ea236aa30cc7510c311b5e3a887308d7f1d4436b46b38d7e1aca351c6bf0d451a3635f868c8cfb1afc33e46638d7e198a380c7110e011bde38886f68cc31c4433047258e7a1caa391c73d0e451b8639e86e08dab1cf436a47198e7a) (ReplayFast.packedGroup 6 0x315a007c00f092a3d32007c0691696011c034806d167601ac5998b3f08da11d400784cd09e213bc59b8b4901d20fcc7b48b350e7e0c245a0400f80d22cfc1c08837016a2d241f983290b8a399c3ae800f105d171603484ed81d203ac59b831b16790ca60358069166606240be8b4106222cda007c069167e0c9c0368b3b00d62ccc02f829d001e2d3413e8cc2864f01a40368b3b04a20914150cb41061e2cf2007c6cb1b9a0df40078329064e370415084ec853b149c12986cb1b9a0df40078329064e3704150829d09db17d42e28744808f01a42738f6d1816011c5a480b58702333a023c4e718163db4023806900de139c1c08ccf177d011e0238c0b1eda0e0406680bb00d2008421e872b1711011e6058f6d008e13b4387865302ad011e1c080cd0176302c21e80691eda2f0c5da83811e9a38345dd8321008e1d6405a8315174d2dae2af855d0a02148a05ac06b00d22d8c0be806d172e06c410280e7016a04223acc1a50eb10426122805f0c8236bc09b81ec816b01b40348b97048a01ac5b180c900be007c05a837307f207bc5e0866f002604245b58cdf89623672605cf6d07023d340358c0b1c1a33841c28cdf199e052465a4cdf9e9a383406680c9017610f40d78cde99c3033406480bb00de3dc421e81af19c13dc606680bb00de01ac21e8149196d331e010872a98173db41c080cd017601bc605843d1905302e7b68381070a333c6408c0b198e334c6334cc780da31b41048cc6981701b46368f4d0a42319c1048c0a9edf0e1469b467f8046005433f4cc79e9a302e30a87a897fb2ff4663816f18152ff60b8816b17f93266037806b1932051462a4ee388923b8a7b6c4211ecb3d347b24f6b864a0ec27b4c0c9003e36725b3cb27166e2c8c0b68b34964f2c9c594816f16cd2c9e0b8816b164d3d9e0e9851a9ecb18544254f639ebe2ec27b0c01100063ae2659c38919653d7e1c383891a653d767968f389eb701ac0348baf028e2d727acc06f1eb20e1c1c48c7e9eb301bc0348b4507062d0a79cc06b00d23ce2401c8030c2e201a09bc139026e36d27abc6250d8e0dd27aac6f7024a118a682c06f00da01a45c98ce7042634127a9c1d105330a647794e039c0609d27a6c06b00d2124479685f71e663ce664a8f391e9a2cfc7a7c14b16653d36035806902a23cfe0a18b5a9e7301ac64a806916a22cdc0a38b729e67007c00a812a992b32540aa8149029e30ba64acc95189e05346134c95828a054c64a4d6b9ad607ca797c153028a32ba796c0c91dd702ec0d74c59828a052462c4b7f80d601a45b28b7f02862d2a754c149029e30d272fcf351be13486106820919e13426008837c8f8732fc3c6c78d059e0b4c3c3478d8f1a0b643e14cd3802a00840ef4ccf819a02ec21e4cbf80da01ac18082be991b0eac0424c4b848a1d5230dc61b03dd30960d88c2184a607ba3f2c4251cbe1b9a024c0490fc90e8e02783a2982f1b0c36d4bf9882a0dfa5fac5090afd2f9629e8f20945b0cb41e14a298bd6181a508cd9b03f525962528160915f060c084813a90b3018c0c58640907f0cec2e9483b849607ca416c18902751f9607680808e5b0d8402b8522886306b42184701882215bc19d83c48bb31c7c34c45d58bb2176c2de85d50b7616e430a86130fca1cbc39686b30e0220b47438e2305da134c3f98a29140e166c1738a2d043e2592416ca230fe612fc26d8add0952230c0ad8a4e8fcb1f9457c8a230602181c2c0859b15fe159c4ca882b843e293a3f2ce871c46134c2c0826910561fcc1828a290fca1f8c2d2859b01aa28b40d68565075e2844218c43109ed20ae74383011c4616045148a1d0b363aa451683ad0ac91f1e351874f0be91dbe3b78121024a22ba3b7c887024627423b2c7c70eca04943b747c7824604843e3482780da07f401380d4904b179c302481f889220662f885d2902f012c041428f868a118c37a86f90e321a8c28c85c1051d20561a2881189fa144a400c5bb0b7a3ce23f9c5eb060218223f4c451096a3bbc24547e1877a0faa1b6c4fd06da15923efc4c1094d1f7602a80ac8eff2e3c68683851a1d1dde6808d110ac6345a1b5c4fd0a2a0a66775871c837b06f414c8f2f0ff90bce2b18d08853306f424a87f30c2e1fe20dec777092a06f2048c09701220fa20dec777037a1f846f98e8f018e031406180950f821dfc14c884f05e620ac7968c3d1e960c1c42c85af1a422122179c7c10efe031404a80270126056c1798849043e334c646829b03f6333a179c0970122025473a83e90afa10bc284855685333a3c06280c3012e024404a80270126205404f87dd043e212473a82f31056056c7a78bf717ca080c14c850917f215fc2cd830685e720fc40a80c50186024401480171e5a30f440f836b060e21641a382f318411f7674780c50186024404a8093182a2fd45f5815b053220ac60b8c3d060d1dde3f0877710751ec617686068eef12443d887770c2e1de23d8cdf30f6206f474780c7018602e401280171e62125c0d7812b0fba056c4128819100206940918827087a108462b47dd812602447a78cbf1e660a6c6258c248fb7125c2ad47b1818a1dae01381fa837b1f7c3f087e91be63a3c3ee849b0fb61dac0ad87b10172009400b8093037a1274095808102462cd40a68c248fbb025c75487dc8fc3204430987e4837b))) (q (ReplayFast.packedGroup 6 0x2db45b881b1048a081411b81d70cce36e430c837103dd1c3e1f18317001e01dc1f187650936008c066870f078601dc1c38069001e026420c84f709621344593877b0c1a1e02387c38700d201b45b7876501be00f402f83cd06b60c545b88cd316da19ae0d88245040a0c9c5a0863302723a52233c089011a032c0348021169608a459644238112023c60943e3801e047c79c806900ee0e0403583e316b60e1c6708f2e87c7003c0a283e300d2003c08f8f3900ee0e047ad838319c22ed21f1c3e300d2003c0a28381023e3ce46708bb50ca62e1c03b83f300da2e3c2788bb71696062c5988319173e081421143e3801e047c7ae429d802a0f8c7764077853a003c035806f00ee0514656407787021cac007829d0e1e0c6c037806b19c239ac233814500ee32dc6558ca3062232c43358b4b17dd19ae035806f00da051465380370176017c04482370ebe04847028f11197219ac1fa8f148ebf09146e240a1846e0282395c29d001e1c3c395814500de01ac6598cb68e570e04670470f801e1c3c08f8c9905391c3e007814f053917167b6877288cf2f040378d05041233d2150c17101b6028a14ec06900de003c0358b5f1762050c18b8b7883d7173423541a9893e01ce224846a801f033415080bb070210f40f5807300de01a40078bb1175e0e0c5da400f80e607ac150800f00de01a42fb85c50e8a06a45df84eb0e1d06a603981eb0e5617dc1c0800f097e01bc03582a1093e119c24585ed0bd21ed42e28745021201b403483ff0eba06a41c184eb17222ef4293882e835301b4034805f172e2f14293882f10821d7c0d4829c8f6b033406585b08e8b01bc0348b7716fa0e0c5bc45c581920a8477544238112017c12280dd1062369a150c1eb00e6003c15085c500d2108c3a28b42884701a43da84f508461ee618a8b70884701a43da84f5166e12fc6638b4b1062108a3dac7450e55171615081eb00e601bc0348bb1175e2dcc1c184f517690a8615084e703d601cc007838100de01a40c085c517622ebc1ff838306422ed43da87b916962cc23dcc637019a02ec034805f003e022406d80410c86094421c8bad079a028c0b68f0f16d11ed6034806f17620ffc06680cb0da21c2c1be84c90a4a149c2fc85b11771171603985c48ebb01ac0348b5d07062d8a395c0691eb22d222e2c5c50cff005401081d88b8b0e042fb8b6a8847372424685230f6a0d143dc42a183d601b4034801f002a04a459d41eb83d60a8421184f50b8a01bc0358745029230ca2e2c06f003e00540948c54884703342e282a185420e240f5806f0e8a320a194c5ed09150c9e11b80a4854307ac039806f0e8a31fa0f5c1eb070e0e1403982a10eba3202150c1eb070a01cc03584f50e8a30c40a48c5283d70e1c1c2807307021d146678c8080e700541c0802300e630bc2fb836508ca003c25f806f00d6122c2f882e280e71cac039410980d601a40c0818b16a101ce0078329185e0c9c08484e707fe0cfc1c080690bee01cc5a48b4707160f8c27a86d516462cdc3a680db190a212c150848d0cfe2ce2039cc2f001e0ca4193810903d6062c1ff806d062a108c5a683e307c231b463a8c87011e0c940394b4d97be13d4599c1491795108e1e681eb031617dc18a842309ea036401a818b070201b402f855f0a422ccc03c814918922d046234b3382923132211cb4d18e907ae1e6806b186a0f8c27a8bc7184e06040f58315185907ae03580691666036401a806d1856017c00a8021041a2d042768c2882130c9c007832907fe30bc1c0806d00d6108c6678c3518da062c6b08bdf07c2321c192831518ea023c039c245041a038c02f86cb00e63734084837d001a07ac6e04d618702333c1e68b4d062a31d25a6c0d9006a01b4636805f002a00841068b4118ce13b629081dc884701a46678b48864f003c19483ff185e0e041c38e0d06b60c9c2738d60864f01a45a3852116720c9c0358b3303160f3402f842309da188631084288847108c1504b478112023c59183e1168d0a86034806d167606c4193806b1666062c02f86cb0c86376438584c9169a1d540f98205053e0a825a6c5f9019a032c03485250b0e16c45a64e0d985e376e2fb8b458702157a194cc2f0e5601bc0348b4500d630cc18b83289b9301bc03585cd0b8e122a644c6a3052530be6448c2f1e6532266448381019a02ec21e84f51e7130be644838108d230bc6278ce189ea333a617c06b185e01a40a48b3e991301bc0348c8908d22cfc63c838718f53226644872b18f532266448069070e3ccc59f4c8980de1cac63c4c858bea183430985d510a1316606580bb04f5315e0da8754986f074c1498c0b9e8e146a5e1c24b1b912f06135820d1a092eee11b8dd4968309140d8823716812d2e05d8015014d2d066ed80a506e618cc6ec81ee966b08146254831819601a4010822910622cac1188b2c906308cc11b8b828f33166c303475d891a3cca3acc5730455003e0078745803e0054094472b88d23cca387c047106d171605d8e2e808f184c418400f8b8a003c0378069168a011c38745c5801e01bc0348b45190a01ac61984f10653052462a400f801e011c1c08329199e0e141c385c519011c3e03c87988b8b171463386538a42334a2e2c06d18da08243cc4329801e0e1c0358329191230dc27a8c58865301ac27784f11d52) (q (ReplayFast.packedGroup 6 0x10f264bc32d0789324e20d8976992302a469e4c8f839a0a2a645cd6503b132160d281729867027c6194b7f83a62dfa641c5c1052131fe016801d025131d62f7850b0ba531b603c815698b317342e48c5891f70b4416d88fa91b7074c46d4c5983f21532619c27f02420b3c6c58174986317b42e94c2f8896016c02b846a925707344954c2d824a117a615c2cd051530a602d8368984f0d1c7734811868e204437a845c98433cdc2314c1396f21c6a5f7c1d111cd2f9e2f282e10581144e1a38512978b09fc1454bc18bde0b125dfc5df0c09204638c8810977b014c056483f867220fa5bfc1d111b90f6e04f83da96fb1a8c1484b7b8e361c7435186f70522170c2304b798dee118a59ac69b16692dde20283c496eb196c3c34b718bd2174a2f0c5e10a992dbe1e5840507d92db6086812895872db430b861315852db6560861515a52b5e56b860f0c1a2b4a56bcad50c262b5a562cac50c1e18445604ac595aa185c5624b0996da2c24307860d16092c265b68b070c262c225b6c6110c2e18545904b038c1e2c0a58ec6110c2e2c724f6cb6d13d2183c4f64b6d8c22185c5004b6981f202025b2c02d003a04ba5b0c01d03bd2d7e19d83ca96bb364c7384169832e05a25acc1cb0a452d5e3a38b558d361bc41468b4f8b86117a5a6c0fd08792d2e27e8764968f16142c689f48fbf110c3ef4b4581d6384a5a1c69d0dfd2d067668d931bd92cee1aa8522966b0b447a24b2991a2049c56948559bde183c3068b1a90a32144307861310a92146428860d10952c9e306861314012a6e54d860f0c26280a57acaf50c1e2bc2592cc7b189e13ac63e4a9b940218344ff4a958bbe1822548c617159d1f9607287e49453016c7554681830a1a020eac41103a9028607380a092cb03d4042490d81d63bd2443c0e51c711cee0c5873a85f7093417d487787ee371a193c0e51b5500fe01f832690cb083c69047c385961f0a42ec18712c921062008f1a9077037c737483181fe3c1a3a9c0e90ea51d4607387508e970ff43a5474387f21d0a39ec24f0e791c3e0e0870e905f016c1d8429d87e20a72066c19b01991f360cd8cde854300f415047b982263ab23dac0f71d091cc606c873080ef14c403b47a984be350a3cbc5270c351e1e045808d1d991e0605f80c1045600bc1e2477b83a608f23b9c1b703f51d960e885148ad3023c04685b50ad11d7e30b87cc8ebb0c04514474584b20802395c02b0032077a387c2a703fd1b560db81fe8cff1c44335c00b06e9199e071861a8ca71744162461d8822098c2b985ac8c373d8430d4619882e068430184e48b8b06d441d45ab89b604ca098c057026116a62d48a950b062a6a2d4c5870b0a2a42233c347068a24321f1c87110ee0d1c43943b18a4206e40ee4371889612da14ec323079e0ec20ebc53517f107562b98f18826f06fc6c2410981ea3232066c40f09621392065c1131b59032628683bb0aed02d605a80c910de074443b40c9839a073c44340b590b621940e9885c815316a406985aa80ef171c2e68d9b00bf09640fe403780aa029a011c0f7191900862938c20801f00dc01180770702033405d800f067e0e1421e875c801f00dc796806b00d2008c03b800f0702033406580bb00da017c01080a916aa2d440eb8b5d016a2d8c21b829d079a0f7c5928b61007a0fe419282a10c5e1afc1d883b3094215847b48b4f1b7a092c1158b56816b01a4011806b016a2d2c59240b5801e05c42e240a99e5a01ac08f8387016a04da050c171014100de0118077001e02a408484ef09ea00dc0a7806b0192007c64e818702c6322a01bc385006e13bc27a806b00da017c0a78c971922327414e8c5907fe2f9c649808901b20834122863b0c6218743298c8f036208dc050812103a90426035806900462d2c2338b2500d601a401180a900ee13d42778b6502120ffc5a8800f007a036c0b8806900d601b45aa805f18b22d64122863b0c62028433f8b5283af032c0358069004202341148b568153008c0eb806b00d201dc05483710ca62d4a1b8c06b004601a40eb83e3001e0c545ac806d16aa08142468797024a1e1a0ebc077004601ac1f1800f023e0e1c18b81379d52326a054c06b0eba0e141c38cb48047003c0a28023001e0f8c1c085f7015204dc2778dc90abe19fc2914137801e0f8c0118143062e1d12054c11f070217dc0d440238046050c007402387c6008c03b800f0152003c0a2838107c639ac67085f700460cfc036806907162e5c5c486d50e9a0c6c6428ba7040a1ea2082c44308b902a61c08105023e033405d8069028a2df414e8c5916522dc4789843d00d201b45b78245011213bc5bf818b07fe370414f830916e9008e00781430045010e0d88b348047008c03b83e3001e0c5c1c380bb00d2005459480a9070e01a409b80430ca62db209bc069070e2ca41f08b7b064a023c0368b6f070217dc18a8b71048a03ac1f9810500be157c2908b6d0362081400981370cde07b2011c077070e10641c0800f020a0f8c034803d01be1d941b881d709360c5c5bd83d10046360c2af402380d201b45b7838100be008c00a83670a422db433587b883af0e0401180150bee075c20c8d8316890dc600783e30eca0dc41ad8dda86e30e043878023001e01dc1f1803d020a00540ebc3670a2202241c3806d00d23cb45b78521062a) (ReplayFast.packedGroup 6 0x2f7a458c3d5079e2f72447c3cf111e158c37286d90765223e1e78f92911322c409288888bb30494091888e82a332542ec8151166e051c5a84cbb81ee021a629c0f70109300e00d802f06d11eee221812308bd1de63bc87bb1805311e3d18feb0f3d30ee217883483bf005c01381de980312fc3f94bff846a08cc62f4bf5812e02545fa46878472087c754868687bb027c1ee4bfd9e8230e25cccbff197605bc6234b8b9e36395c11c4b8382de3002597cbfd18752cb65968b2b97062cac1188b2e970708cc11a8b84908b2e2c2b18b988ff311a41b447918da2314a3c2c7a30f0a087c3c847bb8f76211410f87f8965b2cb45c1823717353fb6017802d051107ae1ad81eb1db93fae04a80971ce93fa626d8e409fcf3ca403b8578944718543098a229fcb18345004fe38c260b7c4784fe191de278c0e7895a9fbf016c736ce6d06d12dfe5bf898f039a24f27eec5c105153f6e00881ee9fb329b43098a6e9faf185c54348b7916e04944464fd5824e218a6d2c0eb1b493f4e2f782c89fa30a047e7c21f05d53f36284857899a717746694fcb8cf60862386c70d0d313f262848fc78b3615e27e2c1d1059a09fc1b54fc3897a3acc24547b18b021ec2732c01b1cc93f062cd875c9eeb105c7ba4fbf83d20a0c1514eab89d606aa660c5ed142311c45084c1786460ecc60b834a97ef3aac5fb816f198104460868111096d3aae0b88bf697e705c40b58bf2998b1724755479788021e5a62ac0d900f5314e0bf80e90c85312605485ad082e1822604cf730c112fee5fd816f02d630225fdcbfb02e2331261dcc3b17b530166028bce988b00740404c43988605b46294c3b98aa05b46224c05987605b46244bf7980a05ac5fb49498c2625227dec04d19151dae3b580d49f7723d40944fb9840207f41588d9a9f6f3c941144fb583323a8a7d9c40f14593ec60df8e3c83c314840f04faf9e4a361a7d6c5310ba53eae05e80d108713ea62028c969e9f066c0b1415182a2068c64a8f4f0bb1308e1fb8401184536961248da512190cc65e98bcd06622f420a5c14302962f526d3c08d048608c46d34fa7848609da362c6c50c6d3e960df825f03f53e367c68201022e033c0a04fa3801600443aa4fa180ee3c9c2914f9f865a328a7cec4030b313e6e1de84ba9f33134425b4f9784ce08027cac1271e89380e0718e0300f53e4e1f8842683c3016c0f04f9185fe0c727c7c05b0e81199e12286669c7f03ac71f463d80c218f27c6cd9b03fd3e2e29e8e929c8f03e403481a11c8d3e2604a825f01a93e1e1fc832506e91f3608987cc9f0b062c09d4f838a0615e2746c2ed1d193e06071807a9097185c4254f4d8ae60f126e5c5cf0b8e0b1241bcb8f0a4e2ec2023c0471e9a20da2a4c5491dd9028601e80a0921b092448642fb830a0bea01fc0dd007d20c61ca883083e3149c78e8dcb03e13dfe3e38df09efb36040954f7b8bce169c3034f79824e37c26f4c0fd1bd13dde6cc8d891be11976221812308be19746cc4f7584ba3c2a7b9c305060603527b8c4d109ed378e05f8de28a9b15e43d4854c9edb3bbc74d83e49ed317242e5811c9ec3151c2e94f3f80b204ba65bc45306791f7e2f88cb68de71bcc3ef4239843e08e25b9c4cd0265176664a8b731e7e2cfa2b3c5d90acd3d761ad83ec9eb70d4c226846a982b347c675823718291d0604b87409eb33c1c40c4f3784ae08b240cc45110313cce12b82289e5f087c1734ebd809e020a41dc0411075128e30684a29a630b4c16c89ae91eb00ac75e4741865a00c2251c2dd05be23d219cc33907850ba6355874109460ba2697c2690b652e9e5d38d2f070a34c2796c5ef1e0e174a754c71f0acd21967548b8710ca339210cc1cd04313c6e0e68dec9e2b0b1408b85d288eb11b423a8d649e0f0a147834f138552174a788c47d1dd711c42e94ea99dd63aa2783c28700613bb613381fc9dd7084c1028b8e9d5b17c422a82870ba53aae2e882c09d53340c4328b9e9d2b04fc7704e85821e04442e94e71850209fc5024681836a1a02737c9c908362712733c4570789302e605828a9c7317542fa4e2f8bae176c5184e138be6157a708c61313f5201e30988069c1b26740e989f69bdf12642af480d801e20326edc7470be926ae1a389aa9b93074446c44299bee10a26e3c99f03a627fa550caa10c1e2a724d5c34514cd23ee47d82d71355371630b8b0e9b7b0b644a2434f869e11aa6d5c05b1cda0d9a6c9cdf70849362e35f862e962313843024af595ea184430b8b10996b32d434c4bef83a62fba6c2c347068a29926b0c0790435350e05b86c109890a3e092828e9a7b025c7084ab184fe0b3c55848db83a2236a5f7cbef12c1348627e85669a0b08f472b829299eb074c1b549a585a62692670c69b0ca1337e27f85dd0b06334e0f48528999f363c20b8a94978b104441f83ca963b074c5e24ab1824a0a321ebcab115d62c741eb8a9e998f179c3034cb988a62dc2403c00f100d32de22985d2996b1bec2544c93883e324a379c6ff0de60412615c27f039a30aa659c1250525328e20783c4993b328c4f5445d8c2a32721ebc443075e0d0420d845d07ae1b8437a4cb1803600bc1b24cad8902174a655c271047126ee20f84211375329e2078411177d328e30b89fe993b184c4f44c9b89fe160c2b34b6f96de0faa64cc3eb01e6)))) (q (q (ReplayFast.packedGroup 6 0xfcc3658dcd1cd6149c8228be29cd7186c1bb8209041e0c845e68bd51cd62f62822d03f178e06740cf80d1019e14942d88a950ab9410e01d8bd8a0830e0c73d503fa07e2f2c0a48548a07f06ac5ef83f30a8e2f3c084818f03262c8c5e48bd701ca1cfa1d4c3ff207e2f6a0d5c1ab16460ea405e8084835706ac81dd03b17ad40fe20183fb17c62f7419981d6835740fc5e38191179603840cb8bc90116067c5f08547179e0944032817901a202f40aa83a717aa10f4273847b17b60ffc05b87110cca1ae4360868f062a2f4c10687510356183c17b815b098d40fe06880bd02920e9c81ece0f179540ee0c9819d1df22f2a81ccf25045540be07380e314232f2c0848b228a8f151c2a4d0351645151e2a481911796033c660815517c62f5415782010a8e28422a4d0350a9140ae29e81fc8a9315245f18fdb99822c8a2a4d02f017a006c6af854916463be60a48bc68a9306dc0df8bd10a922f2c0c7819317922f5c172902b11ab2f445e68bd3046223522a4c549178e02f40678ef91646357c00d804d03f62f341578bd504223e4a77cc549178e06445e580cf198205545f18bd51fb60abc3b94549819e40e414a9035164633040a4807917c62f2c7ed818f032a06dc7908ef917c215242928bdb1f0a0ffc32786d106f540e605e80cf03f6006c0db8d5f164633047ed8be2a06f066c3045035817a3232817c0cf1c793f6e5e6821320562f4a660ccc1205e2f2a660c0cf029205545e38bd51fb62f3c1578cc104013f6e81a8149178e11ec5ed80e102f201840ce8bd704aa065c5e4808b0d9637646e690371fb53d061d08f4106ed3f6e420837d00f23f6a81bc527206711ec5ed502fa06a06440c78193178e2f245eb814d205e2f545e790330e7d40d6200840320362f6a817c149179605345ea8063205e40ce071903186362f4a817c19317ae09540ca8be10bfa100c0c78bc9011605e406780b70c861ae435e902f0b2e14941008f29052a0bee17d8bd0a05f034405e831b17a616dc5ef902d874e383a815c0bd1d0140a60058bd106fa149479450279f4a02345e85025852a07ea811c0e50c79408677f8b32a03f357c59144ed806600e401d8bcd17b206dc276501d87e20c8c1d94f2397c616dc1fb80eb0a4a090423d8bc700c6062480c8bcf04be2f4479187090b2e17f480dc47317c140660c48063053e35ac3658dc11bb200340f94d6b800e00246b54d738b6e03ac120826504c22f3c5e88e531cf22f345e18d730e65312e04681b50086312c5e6820d0c7e2c8a457c24104b2096c5e78bd7036a0a7c0f9864b115d2d162db8b44a02f08c410988d6a02b2f1c15b8bd6a02703dc808cb23201f03ec599500d8292402e0a08bc69d6b062c0c38181178e2f2475a8bcaa0132f1c0a68bd4a00f12145f04d4f87ea353a802c39517bd400e0a48b22a00315841154ef7873614f477b837e9fff01a407b80d49ffb0aac15b8ffb82962f1a7fcc38709de2f7a7fbc17f048e1c427fac16317910936046824d0d950cbe10b807717a5089619782249fe7391c074806707e2023c0118bd31f623fc4365818102fa2f8423b8bc69fe337347c34fb18482090c122824917a22f3c7d88be29c8f0e0c5ec804f1c8d3fbe12283f300ce03ac060841708222f845ee808f02122f2c0c084eb0e221b8c7f783831aaa2f627f7c3f3084a35547814fa99aba2f4c0758213007201ec31286c71f522f3c7008fee9f5335745e980eb042600e403d862b0d2a18943638fa90a4a09d47f7cbe308223e1c5ee427597a6084c07582490b6e3ca413a823117a13ea670a8bdd08223aa45f14fa781ea3bfc5918d5d042600e476d4ca187fe32845f04f9380462f4a7a0c32117b13b6e072807a9abb0e1c1c18b231aba2f62399c231040a09d234bce53179e06dc07586bd0d2e1ccc6e687090802019c75485251e523c845e882651e462f5c0c48bc71db607fc1578bd49db7085c7d34ea9870e0e46200837a810f0c941918bdb17b20e440434c57811a315a73cc205041a2f345918e579ca6356c5ef4e539c02377c5914e478702020a700c0eb04a60834661c3870f2d328e1ef8fa899430fe41f98bdd17be025c7234c9587be2f62643c593079a15841e24c23831a06145f084b117911b5e0be817b178e1f345e4469187e6308c39986d71b9a1b8c1bb8e3f063e004419083cd0d222f62611c179049216dc07583f30b26165c2b085f918460ddc6e686e71c7e10ac1e684e7194603340168bc9030a060c5eb8bc7056e0502611c31f1ac612c45e4818502f62f5c1868bca8d23103c04b82490b6e0fcc7d98ca3096215845e48a29030a05ec0c18bcd17ae2f2c5e38691179e149c10285931cf207ba348c06b02f216dc0758265056e03543c880f517aa2c8c10b86911f4a2f423c8c7911796394c0898bc9030a1ed61888bd68f2305ec3dc8bc880fb314c1c08eaf17b20e6c1d48bdb1846149c1908e011d5e2f6407b808d04a60194293873d08020c8414a807d17960b4c5ea87b517ae02141c083a906ee1e445ef4c6f8a4e0c84200837c987f3b6c6b84bf78a66330a5f6c38f03ad2fa65fb8c3e96a311e423785d2846b2d4411a823117d92d465f4823319412cae5958c6f17a208dc62e4b2b97fe2cac5e980e3066121ce24485d290df2d44439812510dd2d46090812312ad22c64588c8707a6) (q (ReplayFast.packedGroup 6 0x24d2244c54317be0af45e780e3034e2f441f780b117ae01940898bc901161b34059848917c6105c2088be117ba061c25280b70c821b046d78e31052a0c1c2fc8e26891306d41f7811317921b3400c80210a4e19dc62b86d1030e12245f08325081e2f722a1c0e3034e2f441f780c101622f5c15e8bcf02262f243668025080e39742048bdb17c62f84293818718ad038e0588bd70a862c8c07180e117a60c4c5e54543988a2f7c0848bcb01ce3a645e941a787de02c45eb82bd179e044c5e486cd034e061c0bd8be11796105c209840902122f8c5ed8bdf1646149c6ae861b041e2f541568790834f0fbc0588bd7057a2f3c03281131792022c36680190c821b2c3218daf1b9a1b7c0d38be30a8610342028bdb17be149c2448011064200845ec8e7917a63abc2a48b2289130fbc06083770e6e12222a1c1131792022c36683ef057a2f3c03286430dbe069c015838f04551226591838101010e3e5ee8be307de022c36680650c861b7c3658dcd0c821c242b08ed9071e12945f0841308122f6c5ef8527064a164c1bb841d07650e3e1f7802d00320edc1da832506460f345ed8bd9071e0d9a0d3c3ef0056105420b841117b62f845ee84a5064a3eb2058c2bd179e01940898bc901161b34081802b030a02c42a085430cae12241f78415082e10443218bdb17c22f7436f84a510ba0c9417281a7076d12260588117022a2fdc01680b1091215040898bc90d9a061415e8bcf022a045c33985430d7200ac2b8822b0b662f442fc82e505ed15c60328561090e174c2b88680891302c42a081131792022c3668185057a2f3c032802d022a045c33986430dbe150c32b810300562f8439a8bdd094a21741728bd1045615c42b085d3076e0c942448bda8e6b2f2439a8755896e0f2a39ac0650ac215cc340c68117a119ce3398be107fe0fec5ed8bdd0dbb40ec4394673890a2f6c39a83f917b9150e058854102262f240c282bd179e01940458117022a1b3401680b70dba2f842a183f3090a2f6a2a1c02d022a045c05881131792061404586cd057a2f3c0328541016e009400f80b307de035436e8be10ce600ac5ef8e4901f22f4c591820d0a862f6c1fc8bdd0e6a14945e1875917a11cd62d685b10ade17fc2e946dd87ea0ffc5ed85438a7e40145fc4541803e009405980d7188a03542058bde8163044c5e48185057a2f3c3668103003e009401580b317c6150406b8c4501aa2f7c2038409080a2f6c5f08bdd0a4e17f425280b10e6a1b747ce8743034f15841158bd0816331145ef840917c210145ee84a50162195c360815f098e139c0d38d6f179515065f181131792061415e8bcf00ca022c366832f0d96373423d8bdb0a4e31bc420837d17b20e0400887551d7a01e4591432f822a044c201840117c235f45ed42bd82262f240458117022a1b345088295057a0adc15785d317ae2f540c2854317b6019c7b085410a122f8c09b840117a20b9419782f58c821aec17a432f826e2f4400c801f004a02cc06b8c4501aa357c5ef840516462f7419785631209150e5088115022e0af42e9802b0a8607f22a5c5430a96174a7d6d001076d17b62f68fac9ec300ac0fe4e3d964604240a58bca942300ac0fd46cd8d9a090401581fb0d9a38f45f1825517ae0adc1558bc717aa3ff40a68a109c8f0e1c7238b229c7b1b34120802b1c7915062a08f608d9b2f3c1288bd704962f440158d8683ab18142e38576819709041fa84bf0166032c1568bc908f62f6c1c381d517ba12947c386cd0d82132c822c5f9060d07566d6802d0196075481fc30f17a540ee208856f1e310756124824317c607545e841c3831a1e441568bd6838307040e18b509a9f06046a74c59850a316463a5035979e14dc794503187ee09543654fdb97ae05fc7c0c31b17953d061068f809cd305345e34dcf988a10645ee88b107e21092262c4a10989356e29283ab1c0d33061028d5b179918fe1c18dce8a930c4c1878bcb02aa2f522a3c25904f50e660358bc7029a2f5418d8b32835703e4042419d9b5e1712059c549016606ac5ef819d17b603441c48bd91d2614d46608be2816706ac5ef80b307ea2f840ce82fb88e62f6a059c1ab17be311417d8e69164602cc0d58bdf188a06745ed8547179e05e405e83990c7e314c5e6804317a502ce0d58bdf188a151c5e7808b01662f240cb8199178e40645eb4e699cd22f2c7a0808b1792065c77c4f418a8e2f3c7a0819d17b633045f1853503562f7c62282fb0a8e2f3c0bc8639041e2f541cb8e069cd306ac5ef8c4505f6151c5e78179021206440c7819316462f1c5e48bd70116094431c814d041a40c45ea4c4581ca03a450842fb8a4a06745ed82fb16460e6c0ce8bdb01a202f4622837e85f714940ce8bdb03562f7c2a38bcf00ca05e40688fdb05f60dfc777831f06562f745ec808f1e0600ec365863d0d86083c1a58bd50a2239a27edc547179e3d06128903a9cd73a4c5ec42fb833a067e1cb8bda833b06ac5ef8547179e01940bc80d1019e0fcc81f8bc7033a065c0cf819117ae2f245f08bcb04a2022c27580e90d9602dc3888dcd0d721b8c81a8b23070e10947358fdb17c63d0429285b10bf20e845ec803b116218f430e81e905f53f6e81a8fda9cd7151c5e7903f178e06745eb825102f2065c5e4808b03562f7c0c88bcb01d2019481a8b23070e) (ReplayFast.packedGroup 6 0x1b3404581031b8107760108bc70116060c366806305e902de0408bdb17c610040108bc70306022c03186cd020600b40158295016e2f4c81781fb1f4a18ec32180d317a2195436882e502c212842bc83cb17ba0c941be408181022f3c0108bc703ba0a6c5ea829f17ae0e3c17b448786222cca1dbc25b04c22f4c5e8902f041a315a040c53d01010e3e1cd801901050dce5eb8efb17a10cbe0108bc7003e00940598e7d01fe2f5c712829f179d02060168081072e0dfa040c1dd052a00845e380190056034c0608203179e0a7c14d8bd717aa0e5c04082f78622038a0eec021178e1b3408181dd07de104c206840717c22f745ef818b011e31146e041dd80320e5c0ee8bdf05ee2da459142f783ba2f7c1cb8021178e05245e58eff1c1d077680d8c45005a0e5c1bf852508aa00845e386cd0206062c1fa8dc1011635ac5e48bcf0232152a001c00300f5069e1068f410007000c0f6413d8c96171208bc0d51ffe4042071cb33164502de12c802b2049021e6e0807d852a07fa021c6590d763a82010c6cd020600b40898115022e2f24045808701c600845f1825d04d2098c1338bd317ae2f445e7902f05ca01940218bdb090a2f8436e8bdd10ba0fec6db4043810e00845f18267179e098c5e886cd003202fc12e8bd300fa01940898bc904d22f5c172902f022a038c0458117020600ac46a804302c2195c05b83ff17c207742438e728087006404380bf00422f8c1338bcf04ba2f4c03e826317a2010c0da86cd03de357c5918065205e038c0898bc90116128409e86270c760fe41f9837317ba2f7c7a08d47208504f6250808700422f8c12e82690226098c5e48bd717a20b9400c80bf17a6099c5e7807d11aa06d43668d5f1646034c016802b1ba219a4113856103ba0f2c288852117ba2f6419283af070a00ec1a5407d841a407a021c08700422f8c1338bcf00ca044c5e4826917ae098c5e882e5036a09745e9902f01c6034c04586cd020600b43378dd91ba21954365822702c20fe42b0813c8043038c04381131792022c08b81150d9a010c5e9825b04ae09645eb8bd1179e069c33780210a4a2f0c2e2807d052e2c8c5ea82f71ace2f6a17bcbcf00ca100431d807581c23e02010c1a70cde021c0218bd304b22f3c03281131792095c5e881b501c6022c366832f0c760bdc5ed802100fa01d459142f7810e010c5e98259179e019407181131792022c36681a7065e18ec6228bdf01a600b479d41a782262f24043804317a6096c5eb825717a20b9412c8bcf036a038c06986cd020600b46e88655044e05842b08563027b12841e58bdc8087045c08a802b00862f3c0d38bdb0a9604f40ff41a78206044c5e4808700862f3c1328bd704be2f4417280e3205e022c36681a71646018420080b70cae058425086b90056045408b83b704d60e3c17b8da50bf217f45ef831d1a922f821c7c115022e00ac1c743b7842e2f541c7c2af0bda07fa0d3c087017e3a0a021c087017e0064021820d1cf22c8c39c8bda808740bc071808701a6044c5e4808b005a11dc5f08403034e2c8c15e8bdb008614941cd837e80870af45ed902f017e010c70e8bcc857b40bc29380431cae2f320d3c0e300ca044c5e4808b0d9a1b2c6e686411b5e069c5ed85270577342401041a781c6044c5e4808b0d9a021c0698117022a00b40d383811ad1069e31c863d0a4a00ec73540e3822602c65e481870979021e81982bb17ba069c5f180e3004a007c059808701aa035c0588bd7057a2f3c03281131792022c08b86cd005a149c20083b7179605ec32084771b7e1c243aa82950ac241142cc42bb834e2f8c0718025003e02cc04380d501ae0af45e7806502262f2404586cd00560ff415d85f9071e2f6c29383b7179605ec3208c570e122f448008598876f035c0848eff1aba1e5c591438f857617e40d38be307fa009400f80b3010e035406b82bd179e01940898bc9011604543668d7d17c2061c1c742bb816602c45eb813d060d069e15d80870b6202cc08a811701622f5c26581a717ba0aec292853f076e2f6a0d3c56f034e174a265c2bb010e02c45eb8117022a2fdc69743b781c6009400f80b3010e035406b80b117ae0af45e7811317921b341fc83b7097b11dc5f043b78116061c6df8295060d0aee012801f0166021c06a80d701622f5c15e8bcf00ca044c5e4808b022e0454366802d0bf2180430185d317c2061c15d8bdd07f60e3e25280b70d82132a071c087022e045401680e317b60e5c6b440e3804a02cc04380b117ae0af45e780e317c639e45e98fff0979038e0168113022a045c0438025003e02cc06a82bd179e2fdc33980d701622f5c0328bc901161b340d385d30b62180c5f081870c861b7c0718bdd057715bc3aa41a78c020aec18340e3864a12941db85610b59021e0588bd7057a2f3c03281131792022c366802501820fbc07181a7071e021c5ed854317c6397420b841117be2f845ee8187094a391c78b80b70dc61b04274842b0a93183c263454397a239e45e9807d097b2c8c1078489861e2f52043c38f057a2f3c07181a717a20fbc06080b117ae01940898bc901161b34209840d082a2f845ee8be3030e129432186df0e96021c591820f041a40fc5ea438f857a2f3c07181a717a2044c5e4811709122f6c209840d082a2f8425e8bdd17c6061c2528563071e))) (q (q (ReplayFast.packedGroup 6 0x13bc27a8be11796010c0c081dd179e0194105813d0a4a0ae4043826904c62f5c5e882971c320932043c5ad010e035215cc06900d639a459141dd816606761338537104d04f681780b3189605545e88b23012a098c03480d48277102c07f8e9916460e9c21e831517aa13d4057c1551795021e7f58f4b0936155a040c6c71f0d01f66ce8bc880eb060478b404387fe2f6c1ca83a8804300b40108bc701022f6c0218bc90232046c03a83ef08020ffc1fc83f317c62f845ee8bdf09620f2c1e1856f0ba617fc6a480cd179610bc0d5900280eb00845e3801f004a02cc03a8be1015e04ec5f1841701aa058403e813d179501f60408bdb010e2f3c6ae8025003e04ec5f1807517c23dd45e9819d02122c8c333852500422f1c3668063015e01f415d8e63031239845eb419d82762f8c0438bcf00ea2f8400f8025027a2f2c0848f75164608345e9413d80422f1c00c814903b904ee0108bc7003204ec5e9813d179605246bd8b22827b02bc03a8be102762f4c0108bc7010e2f3c03e86cd01022f6c2939019057904ee0408bdb010e2f3c293807517c202bc03e8021178e1b3400f80251cf2017c0be8bcb021235b45918e0117bd02be0438bcf01022f6c0108bc70d9a04f405782b917c6149c80c8bd704b609845e98bd11cf235cc5e18bdf0cee1b4478e8c6f17ba351c5ec40af81a6021c5e7807517c202045ed8021178e040c0578c45205e2f7c5e9832f04ba095c09d8be317a21934293819c8573021c5e78021178e1b34081826904c62f5c5e88189053e38ea09ec087179e01d45f08043179200845e386cd020612c45ee808f027a0ae45f1826917ae062470d42b9827a010c5e4807517c212c45ee84a1010e2f3c0408bdb00422f1c366852720323c7c5eb856304c22f4209ec0d300ea2f840108bc7020602bc622902f17be2f4c197825d04ae04ec5f18bd10c8e1b6415c4087810e010c5e4811b023217b2043c13d04be2f4404686cd04b22f4c8178021178e09945eb8189020600ac04342b980862f240408bdb094212c43a18bdc827b010c5e4811b005a006400f8025005607ec0fe85311e5901f600f80250166035c62280d508122f7a03ac02b00fa2f3c09e8265204a01d20f9c8251bd501d603e8bcf027a09940108bc7031602045ed80431792046c08c86cd020600ac7c2864f0da201d46e0808d011e002c5e88bdd06fa149409b82030aea0ae42e94075805601d209ec07d179e00ac09e81f3205e2f4c12c807580ea14940fe41f397ae07cc0408bdb020600845e3813d1f0a193c368864900fa2f3c0c580431792046403186cd00563704126800b17a20df412f85251dbe080a0f9c08117b6040c0108bc7027a3e1432786d10c9201f45e7818b00c61b340f98dc1049a40a20f9c0431792046c8178bd304b23ee42928074827b01f45e782950042020425f80431792046c015832903fd01f60108bc700fa0a7c17b8bd680fb01f45e9808117b607cc5f18527027a00845e3818b0d9a040c03a8d6b1b810bde03e8bd300422f1c14d8488827b00845e3810304ae096c5e88bd7053e04f47c241f380fa2f4c0108bc703161b34081825d0a820aec6e081f3053e0bd65e582bd86262f5a15dc02b011a023c5e8875917b907ce03e8bd304ba15040108bc703161b340818dc103e6052a03ec01900fa07766bc8b22822f149c73c805e80fb40bc0108bc7031602045ed86cd0056083402f852717c601f4046808f17a22f74131875880fb00845e386cd031605345ea81031b82052414f87b51795017e7618fa306f9010e021807d17c600845e3801f004a02cc12e8541022e01f45f18021178e060c045808117b6018c36683ef0822102c3218bdd17be1b441928e4706e9010e0108bc70086017c5e7829f17ae0a6c1848bd480872f4c021808117b600845e3801f004a02cc0ee8bd705760fbc1f98ca101c6035215dcbd3205e008417a8bc6855739845f041dd808640bc02f8bcf00422f1c39f808117b600845e3801f004a02cc1f783f301aa05865ef80f901c73bfc0714043a05e01f45f1805f179e00845e3818301022f6c081802d0166034c134826317ae2f4414f82e5008607740b083ff07f20fcc2508be117ba2f7c1e585a309de379a03ec05f179e00845e38183011602045ed86cd0a4e100415582bb17a640bc15e807d16460a7c1db8bd685770aac0408bdb00be2f3c2938021178e095c4578bd0855702045ed805f179e149c0108bc7057640bc03a82ab17a50aee0408bdb0802017c5e7852700422f1c0c1808b00c61b3432086431b5e1b4417b8bd31cf20aea17bc021178e017c5e7807d05570a6c5ea81f3853e0c3c5eb407d81022f6c2008021178e060c366808b00c6190c36886411b5e017c5e785271b7e07cc73c801103622f4c1bb8bcd070201e46ab8b2280eb02045ed8021178e040c00f80250166035c62280d517be10242028be10e762f7202fc02b00ea01f4817805f17a501f603a82ab00560bdc12f826517a22f5c03e81dc85ef01d47b042ab81022f6c0108bc7003e009405983ef08020fcc5f18bdf04ce37a406a80f901c501d6015807504ca07ec1558bd500422f1c0a68e3c816f0c4c0a84075804205647b4802b016e31148178bdf17a637d474c8287058601d459140b780422f1c2928bd70a6e2f8c29880b701022f6c20082f58306) (ReplayFast.packedGroup 6 0x1b403b814b164602cc0e18be108123e2406a8bd100862f8c2b181f3070204ec5e68f2117ea1e8a0f9c40902962c8c21e8ff90f29070e05b8bdf00ee008405981f30702010c5f181c304920c941fc808f205e052c59180610d9637341be8249205e023c0a58b2300c2190c36f8ec10d1e008405982bb0497092427a82770b0610d41e683b283e70fe404780b717be01dc817814b1646010c5f18249065e187c31e852500720aa20e1c3290316402a05bc07702962c8c059830917b60fcc05b85250a6e14ec2988be3049216dc0e181f30426085c5e68bd50d2e36ec3b982af0b2e164c5eb82a7178e15842fe85d303122f841938bdd081e12bc69e41f382962c8c27683fc8387052c59186250d8e3aa205bc30917b601dc135814b164602cc7908bcd0072084c1fe862b0d2a09d40fe83a9104d01de5e98077016e2f3c12c8308816f02dc5ef8bd300ee01bc059824f03860fdc1f88be317ba097404b80d48387096c1298bd1049602340a58b230386083c5ea80b717be31145e981f300c21b2c6ec85c5052a37ca187cbd705eb0a7c805425b82962c8c0e1820f17aa2f4c1878fda849f387c5e941c384a6093c5ea80b717be31145e9807700de07cc0a58b2300c202cc5e8808d04962f0c6ec8daf04b60bd406a83ef082619045f081c310b22f1a17acbd1012e1e8417a8bdc84b72f440468c4502962c8c030825d04b62f8c5eb8fdb20610bd629785350afe2f8c2b187a284a713145e9424f97a601dc0a58b23029a0e6a05bcbd3016601dc20380b704b214f4413407780ee02de5e7827b04ae2f4412d8bd702962c8c01080b3062a2f540b1820f1cfe2f2203bc07700862f8c70f814b016601b412c88270ed638947158bf50126025c5e88bc917ba158c3fa82e517ae0c3c15b80b6849b0e741ef843880ef387c5ed81f301662f7c1298bdd00ee2f4404a8e2b1c4a2f3c0358bc702962c8c126832704a22f5c18783131e7109360be818905e901de5ed81f302962c8c5ef825317ba38543678daf00ee2f3c12585c5178609341938295041e2f1c0cec79117a901de10e8bdb03e6052c5918bdf04a62f7470a86c90db2387c0598077033a38942bf8be30126093c2b1874317920c9c0ae87f484a72f7c70f80b3012e38945e78bdb02962c8c1298be304ba0e6406a424d87e6052c5918387188a0184125861b041e2f541878bd71fb60a7c1268dd90b89094e1f9814b1646311403080210166094c244820f17aa0c6c1878bcb17ae05fc2628bd1049a376439e82952019131612b827a8913052c5918c4519850ff61c38eda873711ec5e34205a01a2f2a0ffc56308320ff401d83891162305c288855a83e7151c5e785251d0209ec5f180d304b6095c2938bd117b63a4c5ec83970aba156c1bf8eef1b1e39d418f8bdd03e62f7c1f5883083e70ff40a58b23188a0e242d4888e8383366c0fe414b83822f8c0a58bdb0736075c00e8082829707045f1802317a63ec46ee8bdf188a04245e5852d178e05f403183f30756052c75e8ddf17b22f341c181f30d9637346ad84ee83e702343c98bd1040a40d20e0c02317a607045ed8ddd17be12245e78e79099507066ee8bdf07ee16040118bd31f6231140848bcb0a5a2f1c0be839b0a7e07045e781ff011a023c0458bd117ba2f2477785251ad640645eb8473052a07ca0ffd01b1bba2f7c62283f70a5a2f1c031802317a63ec40848bcb02fa190c385839b0b6e13ac31083cd03fe2f742628d4a83ff37745ef8ebd1e05070629e8ef70e1e070419b87df03fd14fe0848bcb1ff614b62968ddd17bd14b60848bcb0a5a06045f0848517b63fcc36b8bdc8a5b3e4c819852d07462f62296c3f31f6231141c1832100ce008405983751b9a1b2c0458ff4809b013404144ef87e60e0c7214489875604245e58ff317ba0fcc01180850746020c2448bd3017e03045ec801b003a1b3c6e682490b6e0e0c0fe87090dce38fc2928c8689972f6c2db824902122f2c1f98c4509962f3c7298527179a309433b8dd90d7a1a4c2c987510e6615845eb81e317a1132e1d5890d0d263734244c3f3010a0e8c04180bf17b2006c1c1832103fa14941bb400397b603045e78003179a12245f18e01191a2c8a001c24500ce31141f78e5317c6104420b8bdd17c2023c1928e471e560084059818103162f2c5e3810916463e1c36786d11b5e18b40ee800289130914135841117ba105c5f08e47011e31141f78fef164600e47d4863d076f06045e543a997c610445ee841717c2391c192808f00ce31141f781bf17a2090c1978f2a871f37341ba432f9d6a0ca60c5818d20290c260e0902a85ef3114132825f04ce2f5c5e88be30312023481842bd804202cc07d82bb9796403415cc15517aa0abc77c42a99e422f320eec295028104f62818522827700e4124902f0f2e01ec5e7862500da3784059824903661e5c5e88f89179d01960a0847108fa3c4a021c04301f22c8c03280af17960084059813b0a5a14cc0a4900d178e0aa4775413b9cb60192021c40b016604f409d8bd3048a077403280af179640bc20583a70bee10f42ae84ef0a4a14d45f08bdb0086060402f41dd881602cc0ce8bcf041a3304591413d833a2f3a057c0fd081640b2032c3a7027610640328eff01f22f540578b2280cb01945ea408786562fb2032c40b087a10e45e9902f0166)) (q (ReplayFast.packedGroup 6 0x23c0048db917ba07b420682951df60c3a040c0b717a202540218bdf0066000c5ed806f00ee00a45e7824502962c8c817806101660cac04086cb011e2f742068efb01aa2f5c1318f2300062f6c0478bdd081a3a4a040c0b717a202540218bdf00062f6c03780770166020409c837f1df603545eb82631e4504e60a58b2300c201dc8178029179e09140018bdb081a2f74106841317c23c5c347804317be105477a8be2816f010c5ef803300062f6c03b8029179e09140a58b23041a40bc030808d18ae1b2c292862900fa2f64195808117f236945f1408182962c8c03b8029179e08340218bdf0c5201f45ec8003071a2f6a03ec03b07123b6a021c04300062f6c203806f02962c8c03b8029179e083405980b702fa04ec77d8bd100fa1b6c6ec81391c6101f605b800317b6101c03e852506fe0c7c0408bdd17c602cc037817d02763bec5e88563006638d41d9407d81022f745f1800317b6101c059806f016e05f409d8efb17a2158c0148bcf036a00cc03b824502962c8c1068021178619bc6e886d9044e10e41e683b50942057403e417d81022f74047800317b6101c019806f00ee00a45e7824502962c8c106902f0166067462b817d06e5067603b8029179e0914817808117ba023c0a58b2300c200cc32186df17c63b04347800317b6101c10680b70a4a0dfc18f847b178e05241258bca82fb00cc03b8029179e09140a58b23041a40bc01080b31b7e0a5417a413b97ae06340bf8be109e62f2a05bc003038502060018bdb0102149405b8bd700062f6c0198077205e00a45e7824520320e6a05bc00317b6101c019806f00ee00a45e7902f01663bec5e883951dde1494625847b016311cc5e3818b17c102061ca8eee806700cc5e383ef00062f6c0a58b2301022f841fa8bdf0726052481e408180060bea019c00317b612145f083f5080602c45ef4003816e00840598003052a402c040800300662f5c0148bcf02fa0a6c5e5831117a904e614a8021016604e4805400380062f7c0a58b2300ee40bc0148bcf048a083408b804317c6186c1c28bd903e22f74202824c822f149c05840b787f20ffc5ee8be100062f7c204814b164602dc1c083851ff2325421b40b780062f7c03b8029179e09140a58b23041a40bc3cb80b08103000c5ef80810163010c5f1408180ee00a45e78245205e100408b400386de01dc0148bcf048a052c591820d205e02cc7008003070e0fcc5f1861b0a4a02045e8809504c603540358bc701621d6c05b40b1831206745eb408180522f3c0a58b2300ee083412283f3205e0e1c30d85251c022f8c1b7800301022f5c134813b033a2f1c7458093016106760c582aa827700a45e7808d07e6052c591838700ee0914106902f016f0184731408180522f3c0da808d07e6052c591838700ee0914106902f00c2398c1f9814b16460e1c03b8029179e0914106803303da19dc6dc86251e82001474f403383122f1c0148bcf052a0a5c0ce402980ee40bc0a58b2300c200a4120826704be09945f18bd117ae02340408bdf07ee16dc0cf8bdb070e04ec5e681b70d2e00cc29285970b2617f42b18be117ba0784348863f17b100ce0a58b2300ee40bc014824104ce2f8c12f8bd101022f7c0cf8bdb070e04ec5e68033016e2f6401d81a9042e381c5ea41a9829607cc591419f806602045ef802904be2f441338be301a6052c5918f8b0a7a2f6477781ff17b900ce014826717c601dc0408bdf04be2f4412080c5205e052c591838102762f340d4819f02962c8c01981f387fa18ac34a890c806706dc036814b16460084019803b00622f641a68e4e835301dc1cb8bdb03522f640a58b2300ee085c5ea902f005209041338be304be2f441c0813b179a02045ef83f700c20c840f986d5055e2f1c1c782f683e7052c5918061004202cc29285310e6e01946e682f7178d02061d3808083870e545ed413b8072084c118807b0c561a5413940818052097c5e8826717c601dc0a58b2301022f6c29e8e9b1dde0cdc5ee857f0ac604ec36a87df0e1e0ad4804413b97a2052c5918bcd042604ea040c02904be2f44046826517ae099c5f1824100ee40bc0a58b2300c2100404081c317ba328c19683df1a8e15847c183671846016c3208bcd0d0a06ca0e1c02904be2f441338be30ac6020403b902f04d606a405b83308353052c5918213179a02de0db81e0810302dc03b902f02962c8c5ec803b070a06a45ee80810c4a01ec10b8e5b17a906a60a58b2317b20e1405b802904be2f4403b81a90daa405c5e641a982962c8c5ec8385007600a41338be30802097c5e8808d04ca2f5c120807705722f2c0e1821717aa17dc27a81a8838740bc0a58b230c7a0ca46118be10eba352205bc02904ce2f8c200825f17a202341328bd70482034c03b902f02962c8c292853103ee070c5ee824d17b200ec1908385016e3ae20e1cbe317a202340a58b23075a158c192857f016e245c1c28bd903c22f3409dc23111c102de2928401205e052c5918061004202cc1098217179a2f540f08bd9070a0ddc6e680650d9606245e3402980da01dc817814b1646018405980b717be370c5ee808f00522f6c09d83f9064a084c10b8043179a2f545f18f211b761dcc15782490a4a2f5c5e381890d9637341be4029816e2f7c03680b3080e0354014853d072a3a6a09dc0b717be) (ReplayFast.packedGroup 6 0xac62808edc855f384424a89fc80133a1c0048e22855b049c2314173824e05ca155c5151e8e094a154c2a9162e163458d42a98b0a161c58a42a796322c842c18b1e853f102c21e429b82323a9a14bcea3097109de2cd8eb684eb1424285822a84e715f42bb82630b6106fe23481be846b01643fc41b5836a08d45f5425f91ea04c212dc5011861096602c84691ef9094e140829084a311dc54a424f85860b1413281c0829333546528149171d0936132820284973ac42bc82ed0271091626d823188a23b5a113c04106921b14051422599061452102c1d30e2a1a6c7ee851483ff010c2e68f9a83ef36145368343154507ce306895283e3184c0f7c60f12a907b62f98b0883c30e9c21a41dd8502302a019c503008604f43f081b900a600ca0e1c5371f2d06a62f384d50b4a18120cfc19f0352248a0dfc05916ca0da20dac099046a327c11b8ca88353247c0cf83411229069e11b823319d9067e233891e833b2224091812113a5063e07780aa82fb10141e1416f87f63bf20b0c3fd07e63d5a0afc21f193505760868d9c82ab04340c78d9c819300bc114822f04c6032208bc1d1022e0a4a0a5c50f0085036e02080db02da18d40af40e381c617d209dc35d08d504e610e82e6822f3d1c28b40e38baa038a080c1d106d5038e2eb8e4a81970c0474340bb8246049444240b7816e048c092888a816f22d409089d4816702c44568121139902c60918125110502a604b840f1e1102060408c35195e054c5b1408181022d240a68c7a8103051c0a28bb480ef17242e882c280df022412182331ba9019614081d31fa2087c3bd816f0521017e0938e5f08c5010e1de857c8067029c05f80f3087e08aa014c5cf0b8e0b02010c58309fe1a1a006c3f5031a1c42004c2691e19001e0748e90800b11c423e8d9a800702a42d884110af900060008bc702962c8c5998005000603ec7d88bd2800b001402f83f517c20bec0008bc70006052c1f980e2800b00140a58b2300022f1c0a6848717a900160008bc70006052c5918065000a052c5918007042608340198bcd036e2f3a003c00301ae052c591806100022f1c5eb8189000e1b2c6ec864900122f3c14f806f001a20b2004c00500022f1c5eb818902962c8c030800301ae001c388862500522f6405f8021016640345e5877300862f32003c00517ae00045e38003017e02ec010808d011e00245e88bdd000e2f340dc8f8f17b200cc01486251b7201bc3b98bce80df0a7c0f64033800602fc0a58b23041a07ec5e740298006052c5918021016601f477f8204800f00140008bc717ae052c5918213000e2f3c14f878e800f409c002c001178e2f5c001814b164600145e7802900662f648108021011a2f440df808f17ba000c05d8f8f179a001c14a8001178e052c20c806f17a6040402186250c8a20b2021c0030182010a037c001178e404c001403380022f1c001814b164600cc032d00f17a500ce014808b1792023c5ee808d17a200045e3800302962c8c81080330d8e06fc00180bf1e5240ac032403382962c8c1c4800301821894371807d042e3ca45ea85370a6217bc1538be30ba638fc25983cd067100a60008bc70312000c06b80bf02962c8c03087110d9618946e6805f005200cc5e98bd900fa084c5e68be51e4201965ed852509dd017e0008bc702c2000a019c001178e06240a58b2300c2000c06b87110c4a030405d80b9004210640148bd3020205345ea82a7056200cc5e680439f4e3e2c5ed4033836e0892014c00302960af45914005800600045e38bd701ae0084059873f1fe9000600180d702962c8c03080210166001407f80fb17be2f2c00086c7005240340aa82b917aa2f3c156847b17ae2f6c0bf8251070e19fa014c003000a03fc5ef83f307ea401c5ed401189d61322000c00302962c8c0028001057a2f3a000c6e30c4a052c59180010412083c5e68bd50006001407d8bcb01fe2f7c06b80c102962c8c01080b308f611c423e84770bee01945ed8d6517c2147c1c383f303c213ac2128bd9079a373c2ac833b0a120f12000c003000a03ec5e580ff17be052c591847b08ee2f6c5f083f3030200040aa825117aa032c5eb4005a0662f4c0198bcf048a052c591820d000a18943638db90052010c08b81ef00220de2021c0050c4a1b1c0148bd300662f3c122814b164608346dc802101662f7c1f98375002207740f64029800a18945e98033179e09140a58b23070e2f7c08b847700522f82002c021016605045e98033179e0a5425e824502962c8c106800307fe00040c08bcb1dfe35741fe81a7000a3a7c33b40018006035c0a58b2300c2017c08b8bdf070e0002019cbd30006035c0a58b2300c200840598141056e0abc5eb8bd5048e085c23d8bdb0066189423b82b917c22f2c1ff83291dfe3574000ce6300020ff2019c47b17b62f4c059802102820adc5eb8247056a17c401985250a6200a42e9848117c100ce35a814b164602cc0108141055e2f5410b82b717ae091c14a800301ae02fc0308f21179a11dc5f083ff0652369c78b82f917a22f742fe861d17c500a61ff86c70006035c0a58b2300c20dec1be838700163bfc1db8710800700a40018bdb0162000c819402980862f7c019800317b601bc03b8029179e09140a58b23041a40bc01080b3016e2f440408bd900760e2403e863d0c4a))))) (q (q (q (ReplayFast.packedGroup 6 0x112424544dd88a2137474a444f91b623b213ac44f0c7d098613082748d1f174415a848a8d0f1fcc20b875c8d03185446146578cae37c233fc6131bf5169e2d385a501a9135630984d48cf7042c1624673839e08e2337c2251542089478246698b3a167c06a46679e4a08ba19ac3351ad1019627e80650a29196613f8298844b0894248855e8caf056c65a46559892181a09dc7130e3e348208ec11d027600c20f3c4db03cd194e794857c8c9f138406a464d850233d2325c9190c2e244a324c64907a20f3c60c46499a6a0f5460e464785b22692322c301037a187a26bc4d70b5a182a22bc9190c26246a007c00f08ad0fee00783fa85f3003c17c4009801e0022054c00f0151190e0078dc28c83003c7c7463f801e3cb2283c00f0a0d18d60078c088c3f003c7b94601801e3dd22ccc00f0e81165e0078f588ae3003c7834543801e3c2a27dc00f1d7d12e60078d6c81ab003c06a4031801e00c2227c00f089d104e2868cb886e7134476b436d89a23e6473384b886930d1c44e4225844a0d241b6841314da0dcc2cb4413844a0db42b88413151622944bb8245152e13f42cc89c4882708941a4836d06e615c4209861712ea228427d8a8309fa16644e044fb877a09dc54089c109f61662209c349044a0db430f8373987a104a1b6c22509b60d24112845106e62efa1a4c2250692150c54e836d09a23f5a1b6ca9d1fae203c1b64543844a184c30084d10a8518063098349044a150c405836d8862176430043499fb20d241b6856f9fae2a721b6c3490c26150a1a4c56f044a13441a48a65153a17541b6861b984e376a1b6c7f3141e0b5448c4349844a15bc3098a6706921344300882500d6160454c836d10220eb422084b48c0313440f3c7f303cd176600785e7035230222b8c5710bb228e2209c00f0bbe134454a8431060a30246538ea30825176624a860086ef110c0928377185915361768d70855714242a642258abe17641128a8b147225dc4e28281024a074c148869905561aa427c84fd09f62a5c549859b0495089611286350c3626fc4b98281024a074c148869f0e321a2c7798a7512222d2c3b28cab14ee13e431cc21d1f8d186e2af82250c6a125430d819b0f76048c4e089750df20a040e98b7c8c6b29cc4e18443024a228c0ad8c2d07361bbc16786fb141a3004254461f8c2e29fa112ca37146625a422189b103a6049461686f50df21c6435182248c37185c45046018c2e28d211ccc5104721c722ecca6d0c2e125453545718ae228e22ebc15b013e05d22d4c61714e116660e981270555165e30b8a6a8aeb179c3cc45718c2628ea2b7ca8d0c262a2a2a5c3610e5a11aa056c0ad0fba01442354545815a1f74029813c871b0ef47da84b8869329bc4d58a8c85df003c2a242a389a218120f3c5e902661ee43f4406d8bd2136c7f4835d0b361fa2035c59b104901a61c28d1a808f0c841a4401f8506079c17782a2802b048c1c6400f801e011c30b8f64801f003c16580150be6184c2b74015801e0b2c036806b00d2007c00a85710aea165c2a582bf093604bc18681508a97152c3f545978f86003a2bac00f0596214465f87e68ae30a543c6800e847f027c11f456f90a21e9465f82d50fc5003e007856f0c2a011c249800f100e15ba007c00f092a125c401456f8ade124c406456f9096011a2abc4a10785152e30787e28a8f082c5c240658e261c74354868d0d4601922a1c6151509150620886048a7f184c30a89428a7715dc2be82631f6d0cee130833a8a5b185c52f45178bee33c2289c3d10e61143e5bf8fe082d705ac5fe44f38ac634a20b5cb9902e205ac5f844ed87ee369211cc68d04710c1e3028306895f0ab40938376867312bc207833880eb13ac03a44d58c2a2bc2265c563063513261f883d1084a37dc05244599626183c587445788b2115c01844c587ee16dc215413182623cfc29144bd88223d32259c30f1d763a92244c08b1c6501d61f880e900ea38da243c3870ccd121607f8e8088cf02f4068843c887f33bc607823319ed10e66fe85f4886f073c0e88960885f0fdc5a2441597fe0002209c4cf0971050e657814319b5102e0a0819119b5101e04682430d95100607f843c8553074c14c42a785520a9a194c3291c5a3e1a1f4c67b04350e361a38c130a2500de1f4803707c90cc62f584d10c11059e0d282d902cd066e0d2865c82d337c43508661034a36620b3c1211be23384636411b82ce046c01685f1066205940b480d103363a540cc838d06fd0fee78380310a1e207a1f7c4ff19a50ede1aa813c876b176445c812113b105ce0ad8f791b1205ca0eec1d103b90ea64dc889b024e291a1cec52f1d250e6e72f8d90873322dc091812113ad0e562e7824e8727012475e838f9bba0fb21c6c54b05910df62fb8c4e86e70dcc1bcc70109690dde79a829086e7114426d85ab0bd218245b8836f83323b3a1b5cb73099a3a9c27b435d88ee3acc099433b8b96174481c433789c23c02198c11902cd0cbe1fb8e3e86530fe47b5431b879e407218ac0ff053d0c3e1f99040861300d462a4287850e3c5217dc28518e90be602b8d9485ef03745dd42f58962358a173c2630ae63b2a160c5c90ca506360c685fd1e850af67b18d3a84cb10bc1aa83e48403099410042af855e279c30b89fa857717747df42b9872e075a0e4c1f90391) (q (ReplayFast.packedGroup 6 0x351433381c518b2120c7e9482b8c36140416585f30a460cfc3068b270c262b5c530805f11a51cfe26d87f286d70a8c09e836b0a060d4c7f583610e7d0dae09e83a106d507d60fa87ea86d717cc1b5849e8c7f17c46568ede86d704f41b5836106a60d5c2818feb054617cc2ae84650c7d176e3098a9b15ae02dc2ed436b827a17cc1d0882b027a36045b9836b1f56058a415c5030aba32c442e859d0b3e28b4114857c8e9b184c4ee46d793ba185c4ed42a385461b5c16f82a28e17049c2edc80116ae17d2151c8a10c260a8c50b89ad1126049c36685f50e8e1a6c37888888547228430982a30bb624b44ea8aa3116a2b3c4c28c2b013e073434f868b047a087c52245db8bb62284309882b13921c2c4e285f506821d1c37880b708c51c2e309882b11e20a8c157870b0bb6183450085f50e9a1c8c2a889f507de1604711482b8c2620ac2ed87c71f2920ae4458869113a21e2385c61305461a043858f950c2a1a7c4a18aa915fe1a2c4ca809f039a20ac11e42a3827a0e841514871813e2212151c13d0be61574438860d0c26288c1518a3090e317cc2ae813d1142360465885030bb621cc035827710e23eca439c6130be62b5c4398a9a854706a42cd85e704ee0a8c51648a98c2a258a451c6150c26265244ec5db1139228624684d7111e12342f986150c262c242ea8a2313d2265444ec7c71855223e246853e91133d141468b4f142d21ce306887311a628c43a381271669221609680b70001220e6cb8e3890e718342fa8a3105a22802438c28908a921b67928faf1e660c7230dc5f30ab9005600a85b90c3521767c18ed90452034c51648518bd60666662819905910e3e1d1838e9097166c7c140d59fd603521c7c66d071d0cde2f582c908ee1822181c86b124a027c472413b8276314206ac5a30b420352134c3031ef5091612285e908a2136c7f4860904d216b419b84111f851b161d68e7486f3112c1bc86c49083184c527473795f6185c58b452d8a5a2942396c6130c2a293a029c72d00a5135e29f82d514450c1646886171189033e06780d1060a135a240c271004111562288b70801f003c01844178842107445443fd8afa15dc2d18d7e87872fec62180008407080c1268736871b35140f18606833311542408dad0c1105960b28199206d029e5b780511c2e029c1f280c116bd0cf601c83fc85df0f0c7d98840801f003c19e40c985de03240184273882e09ca1b9c4d106e60e3472846439dde39142bb4349913e0d24451450d87da0fac23380f90c850eee28680c981920eea1e0c0bf018216c219ec3c106791f9e2be87e70aed1ff63e0821f0ff9201e5558806908b14dc2bc48418b42182a418c5e90b422c42416c87912de26144ca819b1311204611487ea87770eec2be476b872e122a279c9311216251c49d819b10d90bce27982f30eee085c3b544019c421002107c811042a083c674481f91fa185c47c481596ce083c36e48119712081c5cb480f8c26238a105c20b057914be2978b50901b3bbc5fc8ed8901700b41b44807953a299c20f8a8690073e940e18f828feb1fd45c747998a4236aa0a6c1b5029a2cb2105c06904161e645d18ba707062e8231ec7df06390b5e30982d681b3408c31e80d9183d16662cc857c8ff307cc0f7c1ef12a11fd668783871a251fae00185788fcf098c114478d91be238442d878d11b11f8e30a88dc8e6733ec1c38cfc8d6f148473644f389e6082c106873289e71adc68f84f31a591ade10786b68f47349c6928385173d01a603487a28fc3184c30a8afe8fbf02fc06781ae8fbb254430b89448f8703ec3ddce09035d1ee64cf8617132d19764b5897b10e219744bc47b5842e08541078ce28f471e8c5cb47918f221e96307861715111e8e5c8838317251ade35b8bab0ac62e6a3ccc20f00d301a41c483871a3101a60348d1c8f2f2464307891c85e733fc1798d068ed721145ca42bd857a1dac7b78bb48f270d6c21a47918eb62a12339c2710ce51e360918345182620523b9c41b155d1dae7af8383175d1d6e3088a9e887703f421d475984ba16b23aaca830c2e2a5a3a8cb1b0c2e2c023a5cd6f16991d0e30b8b028e83141c39fc571103d014e0f5835b1eb62dbc02980a7018203cc1e58d828e7b00b40b1473b89f22d6239cc1cb04791cde13386068e6b16fc230473397662ee42b18b9c8d8b179c36285d28e5b0d6c77245bd851616f42fa464f89c6193a347c123024a2202262c5cb0d1d03ae07584c480230fd4008470f81d21c3a38fcf0515411b162e586c48e2b0b3c6c647138332059219bc5e9066d11361128a8e869f11341a7406f81ba01ba217c249085d05861c3816081cf039c7fb40078302001a008c18100211c3e0c08eaa8d8b17443628f9885ef022417b44e19d62138430f428385063f3a16bc2d705be23f2340c6130d011c2e30a89e88ddf09fc50346df82423dda36ecc0517e62e0c65e46d785ba0b5c474418d8806063236ac057006114662df85188d9f049c61043798b8e0de2362c4d10d891b362ea8e2e8d8b0dbc30446c1825a000235ece8709a610c430f46059ac618121bcc5cd09a20de415146bb9f0639d42d083c28d730d4c35c44f782b23f42216c42d09ed07ce30981f28d7314041b08274853f378c14f46b58a063ab20d0c1a109c91a5e7948eed0af11a4e03b81c08d23) (ReplayFast.packedGroup 6 0x76c0cf838f0cda020c0428ddd003200740608163078a05ac5d280b103ee0d241f18417087d067e28880b5025a0b2c18e830103b606d205ac12d0a22143c05a81cf042206944378c4c80bb0b2c18e8301092e04b428881e303b60b2c02e89ed03a6069c0a8838f0cda067a0d3c35d0341067e1b1819f19e6069c6064037892e00da0dac64d029b317c10b8b38806f003c1658491006e053418085db0fe505360848d6f0fbe0b2c28881db00ee156c2d781a106ba372c5e085e1053611cc099405d8f1a235a01bc491025a14440ed800f0fbe08b42ad81c91ade2d3408485370a7a14c43ae81b5058200dc26e881909f60ad4162833f0786053443740379ade02c419f8ead025a00dc12a805d078e32dc01842c1825a073c108821510de2cf20dac5110ab614dc3ae85310a7a35bc5a687df045a04240d084dd103213ec15a82c1036a0b1628d871b13da3d5456242c18a22076c2878617029a238a0d0c4f3034202c4307861e84ab0fb401bce55031e03bc00e83cb006d07e61ae82be836b0cfc1f6819e83431444308850e82f7084410a8b3c80ef01dc3da8547170101de1088207042a2e3201cc2d913d9003e3b98fc10ee6142416585e5036a0b2c3b985090aa63ab403b8491025a382c0b18e290046100471085250a223ccc3f08fcd0b3e14d433480d701e200e406482c11dc206847cd836302f6003a01cc12d0a22076c1658295057e11dc1ae803902d602c419f83ed033e07dc1a48417041d02c628d871b158a1bdc05840398a1e02d440a8b2f0dba2d9c60381a50c7a0ffc0d88039110e36c466440778ee614242f282cb00ee06d614281f91e220b1203bc2cb092204b43b985090aa63ab428881db00ee0bf417f8d8702c61f847e6859d0a6a03241608ee103423e6c0f08363001e05ec336810904aa0f0c437814703690f0e0008c5d18ca319c6318415096509561b180b50786095436e417b8a220d8c0ed82cb00ba13ec0a840c988e239da03bc12d0a12149428881db05960c740d187df021235bc1148b4d0af215f429a8537075a01dc15f84fb06ba03243268c5f16723194633817b18b5032609685610a22076c28788070e9a032402e833f0b320b6421b89590de6255a2ccc5110a1e13cc46c86f3089d03262b080c90b321972403c86f02a62cb232ec74d0cba324c30b81f719011f8e30b860f128d1f8628488448ee714443ed475184a20afa014c30b0af23f9c014474d839e2caa3a0c15b1ae119c6531860f14bd04fe30883b480ef04fc0ca80771dc118f666e8cd7199619c466c434f98fe0d3a267c75d06021a1c32a87590c790ee626783b9052d01960e980648e4f201c582877315391bc616f88ee8d9b0c0419846b9968e0aba326c3b50c1e02da30fc919068a24b22bbc73d12a5150614282c489fb0b7c16e88f084e709cc2bb40a9815215021b9c4df0b4a2092017c2f9005e2d8200ac1db0029033e16b80cf06e6187c22e80cf891a0dcc06784fd0c3f187c4548fc50fc5187e67a86151ce113f622e80cf8d9a193435c81bd06e613f42b08e390de21d1c2688727086217640678297075a0ee42b2861f1ea119361b9860d164e19343a0827f1f8a33d4473464d9136193443e45ef90621af21b9c3730e9a07b445181d30c2a17ba3a6c45d06e712341b9874d0be61a043858ac28e9b11741b9c3730d9b1b3430989850e1621e2366c2050c261d1c36685f486e71ae41578b2706e61bc63098e3913aa27743a384430de202dc22f47418e16286235cc5110d711cf630889428ddf0a0437746b983b6142a35ac34708c119fe0e7823c8bdf184c52785d509ae10e2285c015090f0b747f14255840e067a106c7e10ea105ee106817a8393142c0e4411d869e04720c6c255031903a60748d4e82f70fcc24340db82f6036a1bcc73d16ed005633f86b5002a1d741bc845d0a7e07443098615132a293c1408cf505321f842cd8af886f319fc0658015802a117429f86130c2a288c44e8994802b1ad433f80150bde0de440745ef8cfe1ad40e886130baa0de421c896e86f308143a38e38802b1ae433f85ef0bce17cc35a8741039e00541bc874d02ca184c4da888b02b60b8c66640158c262724445801513a91d06309895c8cb3074c32c46b98c2623c235ac22f09aa08bc4a4822f0cfe1ad40658613144e22744cd46b58c2627ba33fc67f0c1a2c9c5f789a1040a1d1c30986b50e3a1a8c6f68a608d6b14542dc85f48cff08bc33f461b9fda20fa2f7c22f099317cc2ac44638c2602da1cac0df099104167f5813d0d6a17ba058c463020a02c21b5c13d0742186a151c5cd072908be151822f06021d02117c22f091e08bc2a886b906d60a8c3a0875d0d0e17cc3ac85ad0fbe0c7416588358c2618543408ac30e1627a23a0c1ed0d73124c11745ef86c20d4c3a0422f8c3614042f7836b054617cc79b81c918821ae411741319d0a04c2415c5231f4200a23bcc4bb1f3e12da2f7c7790546186c280882b0bde0dac1c681c9045e17cc41a86b98d722daa3bcc2a310561fcc180877909e20c723bcc5f30c3608bc4158b6b054614042f7836b071a07241b086b9004a04a41b583170c261de2415c5f316121234117c2a30c3608bc241866786021d743f985370bb711dc15f44838be6128c2ed422f854617cc41580cb093d072614281c8826f17bc0f18137045e))) (q (ReplayFast.packedGroup 6 0x3bb416442c594b600146f686990df60aec466815b1bae0b142be83ad095612fc2fd87f316310b160028a5b1bda1a7c38c81f7161613e428a42c3843a1b1425641f785760eec4ce894d119a296c00289f7039a07dc160c21d168205640ad8ae5077a2e920fbc94d000a26744fb8f1b0d321bec0e68503108639d402183ad15ca056c0fb84ad159a11042a58edd11ea0fea15dc94d14b62c544ce89f7000a085c58b42b787be10d424d8362856b0ad4440812313790ad63478121113d05be19183d302de362c05142a388d23cfa14dc46506d10a1e00d8e8884ab2d6c15b8b8e84a3163c1d9419b9cf60dec69c85271a1905de309801e8067001401989a511d500ce00282d9059e23da00fc8a5138a05dc00f8a9d0c1a2a7c441801f02ee2a74019850b039604841494033850e066c545803305da05dc00f8a9d0c1a2a7c2ea825100a628e408f8f7e84a3007c2ba855c8067066c545817704aa140c143835b1dba00cc0e5825114f10a1e0bb801f050e2a7212ac177003e2a7412a82878e1629b212aca9703362a2c0bb8053023e25dc51c821f04a72d746f842519bca28e20cdc01f0a2219ba0bbc005059e283a00fc495150a1d6c51c801f02ee283a00fc2250a9e2a4c48c89c50bbe17740f482cd044a2024402819b0d3e1a6439186fb0d4a0aec00f82ed05e2181c3048581097e136c271852b19a60fbc53c85bf152e129c06a8f8707f2035c311419b859e09420bbc8a5092a2a140bb8a6d03361cfc53c4177938a1254542800512ee22940d281211eee37c453c869f0d42112c3928661190a05dc0ac809f097629941d68f9b152e087c763856b0c22113427f854f1525094678d897682d304840b4424f84e207a47e58c2a845b087c2b38df0842f09c4108421583a232ac344869d0e2e323c2e08764842307345c5420b8a9e08920e4c2e3123623fc4798303059e0722100c597028104662e98d650232190203bc07710c907f64c1892b13a107e65728a1f03d224e20fbc12702b6094c5a18ec483eb337c3868f4483e30f546a984ee81bb037420341ef9e5207d434b419587e20f3c3ab41938326065454a41e389e23a9c25b41df8032202a0e7c2011f2e363a0e4cc1b16620e1c60f41b580c2019c5d841a798fe04a42b8867a82f707ac117416b9a1e0ffc68a400f8ffa2122002c00502d6003c2a7817a801f0014007817b82f60b7c0d3400f800a02e400b8d5f018e03140b58feb001e155424a85ad0eba02e4063843d018a16b40618827002e025401381b5188e1e843d387af0f3a1e543c2858d0842348a0dac27b03b201da0bdc78b05ba1eb20b5c00f000a1f2c16c879e825f0d845b54005800a032c2518005019605ac0da81ef0c1e04ba0b5c495000902c6307894a800b02c40bd800481631854002c0050162001430b816b12a106d64aa82d9140505ee16e86f0816302c44a2416b800a04ba01ccf83055d00de0db8696805317940158697050d001600282cb00521d7418085370ea100a6002854f036900160b5800503b6147c6ef82cb092204b401480c902a100a60ed8555059614842488039063a00a46e98f2708020afc1f6835d006d05ae00281db0aaa148428f8da11bbe0b2c01c830d058e0c643ef8d6f039e35fc7908b4d0b620dfc0fc83ed078e04cc10582f30ea9051e0b582070db900de0998147006d054e46581c913e505360bd814c800b0b2c002803986021d742f284cf0b4609440114037806e27b4562803907ae2c1a01cc7430c2e26645298afd039a120201bc153128d00162f282cb03be06d42aa800500720bfc01b845106ba093c15187e906de148c26c8da903ee325a01bc30b092204b40da85e5059600dc15185230746054201bc1e3056e11ec064851d03e219b46ee803703fa051c1da41fd8786081c1088c68828f1844307814680730b2c0ef81b50922001418e882b1c161474756816303fa17440fb8779007107f62f28f11058500e601c803683ef0d441af8570800b0b2c3e187df061a04240118491000a0d740f8c077006f00dc27941df8bca0b2c0da8503039e00a417e80c90fd620443d485408053179418e8e211a9a3f9c0148cc510d9073e2f287df061a008c3f5881108e23c920e4c127159506d60078af4834f0b643e941a19b1205da0cfc8cf024e2b420b2c1590a9901764c3812710f5003e0d381a1033e003c02e84870a22076c4af81cf036a17ac36689df025a26dc446839902ca056c61c41b5801e2a6c0d3c2d9033f01740078487034224bc4a888f311ca074c0f886cd1272067c48441a1801e01742888dee80bb003c243805d0162185c097c2d913fd02c616c89ea80bb003c24387dc801f12540078f31001e14442488017092e02e4063855b004a04bc0d081df1abe030c62080770a6e14c429e875d09ca02c4262814d1e2201720d0c495001e1e7430b87a6833f0a041bb400f892a003a0a9c61712a5051e16c89e882671f8c2bb40b5889e236c0e78958816314442878437039e084410a81d112b213045d4405d82a6051c5a940378c22183c4a140238bca1a4c15f4005800a07f2007c4970a220b2c2ad86670072003c3e18491092e04b401182cb02a211dc3f9812d0596054475981330341003e1658037063a0c04007851103b61244096805d016a02c41d581b4816302d4096851105960c7418081e31f22) (q (ReplayFast.packedGroup 6 0x1bc06b80c1030201f400386cb0c761b8c03a8dd1084a2e3c1e683d107aa03dc6888d0d1a06013c1d280f880fb004403d8d1307ea01bc03e8b8f01ee340c1218d0101d21b9c3728dcd0c6204447c38d10822301ec68980bf0ae603c401f8ecb19c903c61e683d5097a0cb468640e980de01ec68980d7084a0f341e881111a2101f60c0807b1a260fd403780d7018201d43738707084a10ac1e683d107aa34446868a2d0942152203ac071034601ec6898dcd0292053c635810b061e0a8c686401180ce01ec68983f500de035c68b807d1a0603ec66a80111a220c941e8842500ea1b9c37280f10db20942008cd1700fa340c07b80fb19aa019c037807b1a2603a408c87530dce1b8c07887050b22004208cc07d1a0603ec66a818100f6344c1fa806f01ae03042c4858b03e2343407886e70e0e109426383cd094228b2078c06f1b9a0e42074cb8f19aa0604044807b1a260fd403780d7000e1b2c3718dcd084a053c1e68c6b03360164234832d1bfd01f6044806700f6344c1fa806f01ae092407586e30e220034244818b1a16334465281131e1d002e0318d0f00ce3454037807b1a2603c40778d0319aa002c688808f00fa345c12485b701d101f6688832501de33540788d0301da2e3c033807b1a2634540378581023201f4686411987ea00ec0ca83cf0fca1b9c372807504261b0c36c8243069604ec18d407d9a2203bc66a818101e2340c0768b8f00f6344c03780c1017e01f46808243064e14941e085ad1cea0e84112407d80aa344407880ed00f6344c03e83b101432e3c03b833d19c901f6192807b1a260fd40378f56801703bc66a818101e2340c033807b1a260fd403780d70016189431686290d8e1bb420380a1084a03ac680831f079a12f468b400b81de33540c080f11a06019c03d8d1307ea01bc06b807d084a03ac1e68d17022234041218407001637340504111897a1874299883e801703c4681806701ae030400583210c7634346e88055074203e2050c06f00f6344c1fa837480fb03bc66a806700f6344c1fa806f0dce1b8c6e6807d0cd6001a03ec0f11a0609241218d171a0215cc3c080f11a06090c68082491a2e03b45c7807b00fa344a031c07b1a2634541fa8063023234441998111182203b40788b8f1a06092412180a11a2e340437384bd0c5201f61f082e71a1a01dc03e41119a2a018c08c8d1100f6344c1fa81110c6e1bb405081c68223345403181191a220ccc05c816b171e03dc07a8d0319aa09241218d171a0212f42b983cd1aea00fc1508ce518d604440dc86d482d70464688807b1a260fd40c68d0301f605aa0c6c33300de092412180a11a2e340437384bd0c520f34184826d0e6105ae038818c823301ec68983f502d61b9436c8119038f340c07d80f70319046603d8d13048e09246858d1702320a7425084a50e2633420b5c06f00f6344c06b842507a20f3c6088d0d01e2340c124816a80c7018c60880ed01de063623d8148814301bc03d8d1301ae10941e68d4b00de01ec68980eb1a2e14d438084550781018e03d8d131a2a0fd403780d7011211ec6528063031602820b5c0871a2d04660438d0c81ff2e3c01a8d0300f6344c1fa806f017e0f441ca87e5046601dc07ecd7f1a0102863888d430dc6128421283cd07a2352c688406f81fa0e0403d8d13018201bc04385351a1a11ec23982bb1dde329468a80f701da03d468886490846018c6818c1119aa037431786bf0e0a001c18d8011048615842fc8e4d1a0101be07e83810182345c07f8d1502d63434749832b073a1494297853908f611bc6528063031602840378d0301f60522037c0bd017e02e4135806f182201540778571060e0c72037c07b1a26345c2db824904d634540c5806307ee035c060808910b206343848d0b0b26158419d8d010eee01bc78c811900ed028603d8d1307ee035c07b80ed01ea340c6088cd50492022433a80a082d703fc68a807b1a260fdc06b8389171e03dc07680f51a06304466a85b707aa0374275842881ff11cc07ec38100f6344c3fa8d0f07063af468640f9865a12f41e283671a02158429081b319c9028602780dd079a0f44688832d01420d942348c6a81bb00fc6ef8ce481430b04050852119c903261738d0080f703e45c7806101e6304401a808901fa335407f8d03017a02e40a4814f03fe31ac085847b08ee11c423e8d0f02d634540c0826f00f6189431486c701ce037473d83751a163404686831f0192071c02c803084df03e45c780fd19aa05240a78c6b08f6042c151877e80f7018407c80ff01ae02e403d8077074e0be400f831f04de3caa162c4770291066e0a4847b0336343a160c367046a0f341508c6a85772e3c68987f507123a4c68641ff99aa2e3c0a4814f1b6631aa0fbc005019e23ea06ac5b101aa16b20d0c1210e2a06940d0404380861cda0a5c6f70e69010e0a58ae513ee23340218a2b02421c5435086f7091a3644566414b93ee23344ce80431456052c5b98ee9155a0564619414b933a2c5452d821f008628ac4fb827f119a2dcc0ac82eb0d5a1a7438a4043919a27dc090800514b6010c4fb899d0e6e2c5c4668aad013e37c4350860f0cc22c640ba83010662056c572404394b627dc0fb8b0b057623340028e0d05820aec52d8005058a2b940a581ff00860ef40ac8eb30b9e171c2bd8dd705da) (ReplayFast.packedGroup 6 0xa8a008c00d1a1a0e84001800d1a1a35545c7801100f2007a008c00b19aa000c7028d1507ea00346868d55171e01846818c1101be022420c80110fea021c68b8249005a139c01a82f70c4233941e68798806b062c017c47b194900b60d7817909d9004601a80df1db6217c315862d0d2a1bb4213809f04f10036001800d07020e240428b8e801b30441ea833f0832002c66a8011005a0034189802e801b002c66a83131a1600ec5c7806107aa037c0448003007e1b9437186d904f6090412b825d0e2200346808d170312061468a84cb194a33443e68d10807f1d5c27387ba805f342c0498095012e334468083e705ca1fb2016c011171e3044681802f0d8600445c78d03182200bc6e683d500820cfc20c802d002e009404b83e700961ffc02383971a1d00be1ea86330db61b9c398803f065e08cc6728d171a0206e41738263045634442b0901c805b340c5c783d5008202246e68629061201dc0258c6b00ae00b40238d0f08f60184652804f085e345c15c831f08a611e41a58511005d013e0c584731a29011e635804708b604aa016cc6b00c200b4085810d194a33440c1842f1a2e0ae41878d0e80970514652830f08f6343a01ec65102ad00ee1fb83f51a2e180468a400b80162e3c008c3ab00060212005c1a300e2052423d807103460b1468a814f18d6052408580e11a1e002c668812d08b611a41b88d0d0efe00ec190812918fe0144608816d02de089c1ea8d11079a05f4689400b80e2068c0a78c6b0292042c0cb8162800f373473d4003817202f400185cb001633540038c1101da2e3c0a781ff18d601440d34007809634540058cd500f6344c27583f500de035c00884250dd21994387803d18d6002c66a8063017a05b4003401180f6344c1ea80111a1900f603d8d13009634540058cd509d60fd403780d7007a05c40278d0d0022364c051401180c601ec68980c1079a0f445168d108017000c06080bd017e13ec07d8c111a06002c1198d01038a08a2005c00b0c6602f405f80c109f6304407a8b8f006a018c03d8d1301ae3a9428980a51a1a34441e68a2c8017016463580bd017e030427d8c1101ea2e3c0258d1500de37340a28ca508f6343c0058f8700210166031804b1a2a000c0aa8cd1030e016403381bb03b1019e05e80bf018213ec608808901ea2e3c01a80fb1a0601ec689804b1a2a0fd403780d700ee339418480d9046e189c12482430c62345c6808513014a03c4688405981f6340c05e80bf018213ec60880f5171e01bc03d8d1300ae016403b8ce51a1a0c2411b8df91d49018e02580030ba212dc00180bd1d9d00460088d10809f0f546c9883a8097018c02584731a1d012e0278d0d01da012c608406388ee013c686807b1a262e3c2398d0f061e1b24318803b0642058406080bd017e02e40a484fb0a86304403b83d50191013e23b8ca50746000c5c7814518d6043c151400782ba3342001c007009e343c03a8c110006018c686804b80f6344c1ea80f71a0601bc0258d17065e1b9431880dc8097019c03d8d1307e60f5403e8d0b00de035c025861909ce10946a8830e80fb03d466a80f71a060224073862f01b9012e03d8d1307aa0c8403784a10096334425883291a21012e03d8d1307aa03d466a806f01ae05b406d82270206041c22d8c6b009604aa031c3a3000701d4608807b1a26013c687800700de030405e80bf01722e3c03e8cd509e2150c00180a1019a34341d080630a42344411284e509420ca2066ccd500f6344c06486331b9a0c3a064c0b9018202fc2a18d030e6208cc07e40a19a0633940508df9007d018e19683a109e2016c2908c29046a089414d8367019a11dc23a811c800702e40608007017e013c687807500fa33542a18c1100f6344c1e683d107aa3444686832d000618a451480a08007001c03a8c1100f6344c1ea8d0d0172030405f807d19aa150c681806f0dce000c20f806280070f3403a8c1100f6344c00383d11a220ce403780bf01d6345c38080f117ee174c2ff800280fb068c1624075800e03b407782c480c70e8400f404f88e6001e06080070016343c1cb847908de0cd2005c0bd017e030403d8d131a2a13ac66a84fb182203d45c7803501f6340c037800b1a22018c1e6841f07aa013c6868d17065a092403a8e03145201da03acd1307aa34346818237046633944178d0080c7002c68880bd017e030403d8d1309d6335427d8c11011203d45c7806101f6340c1fa806f00c608dc1198ce51a020b9c7658d170ac209242db842f10ee130c2ca86ea80c702f405f80c100f6344c2758cd509f6304407a8b8f01f60fd403787310c66373431480a1061e0dec68685250a420e842ad400b80f6344c2758cd501f6340c05e80bf018213ec60880f5171e0fd403783250016144c7f88632801701ec68983d100de035c05f8237046633946808ecb0ac20ecc36d86bf0c521b8c1848271084d001e68a80631a1e002c608800719aa03d407d801101fe3442008c0f5171e00d407d8d03002201ec68983f500de035c02784250fca1b9403b86310e6208cc064404f81f6340c07a808900ce01ec68983f501ae030405e80b9079a0f5407887011a1a34041968a2d04860f142b0804f0d06374434286290c7621640508187194a016c66881130401013e19681b314523392003c0110112019c03d8d1307ea)))) (q (q (ReplayFast.packedGroup 6 0x9c411f40e793962a9436f8a3e81cb0af411240e19be201ba053c34f014d037e16981e90bee000a06ec6170041036e09380d983a20a4c08b814b0d41029630b802e8133185c028c09900a201c6248812c80a3036c4a88491014a014429f895080a3125c052894300a20694434405180e224b44788125014a250c06e80d91ade2d3406f893700a2136c1888c7d09d231ea06fc8f110d205cc48340dd925a23c4092837d00e3001403888fc81b7029429f40d992a6029439e40d7859a093a069c0050c8d034602789fe819b174442840c985de0f2202dc05b0d6d02ae093844302b6195c7468c3e814b125404c409d8242321204cc099125a223c4a8409990d223c4090895109fa18544a181f30012241c1cd893680e30b3c47840378f2e192c42f845700122444019849b121e048c475839b120100a6385802e8043026401080290a0600dc2ad406986022f9a014c8ef0052270401bc45d092e27aa014c45d13d617dc0108037013a143c04c802910061a5c0f782850fe60c0431f40298052000c00282d3135100a60108037013a143c04c8381027a11744f589e5040e07a410489a90052041475e82a3005e02ec59f4037870202644f2802103b636844068037014a10046ab80ab00d207a44d4800500e102ae1c080a51aae100404c802103b6368440689e508ba27ac17089a903d201a62908068814b0e044ad89e904e202644f2845d13d6029417089a9009a07a403c8b8c814b0e0404c802103b63684406895b13d209c44f280a5135207a41698d02814b00142908ddf0f4502761c089e90132256c138802108ba27ac05580a50ab6027440140ab870202640108401019a0324002855b027a190c65d80aa81930e04200809900421d140648cbb027a156a066c3810132279422e89eb05c226a43a28c5303d201e45c040c9870202644f280210ab6148c32180ab000a083c4d481e919ce0e1c5c040ab8e662e1a052c95b13d209c404c89e508ba27ac67181e91352027600282e119e1026622e89eb004227b42a789e911de256c13881db0a1e166c6c78fc113520b4c18585168043008422e89eb12b627a4477809d055d008622e89eb014a256c4f488ef04e20abc4f284ff00de087c0af80210e521cbc0e587210d1a334c11d89a9013227b400285e505c21d74343838d0eb23052052c8ef13d20abc22e89eb12b6160c4f2809d8a9e278c339806e81370ebc0ad8f77187e37c40bf869f0d321a8439286fb0d52198469f84ab1d9a05d42df8445088e0884111809d013615942018db480d71ee430b8a25193a2c24166824f008614b410b820d014a01aa054cfed082502963dc8c9d0a5a0a0405282ed0602180c51280a90d321aa4797820d0a12092a054cc9d18562512052cc9d1b7a2c143dc852d0bce181c2cd820d042e2512051c2cd0421028630b806e812f3cf43d88f2e812709c403fc1cd07d2323a037c84114a2125c037403583d200d2037c9b300de024c03f802f146a293c481896d04e201e410d86790d3632cc4d940939366240c0e6896c810f17dc63d407f8922293c3098a5080df00141678a04801330f4037807f035a002203fce231ee201bc268807f017a10c4043806b01260db2043cf7100fe10cc0f3407f89a201bc3228a9500fe021c18e407f890a3dc2037c4d101a201bc7b88405052d01be1b980d10182034c26887f307720a5c05584050822103465380a90c1617240f18311062600ac00c824d012e01fc47a850b00dd025e24c83ab11ea142c03b830300cd025676e822e81270de475140878fe60b8a03ec0571f7501ee282852280eb031406385b280e3148415e406f80ee0722033c3990d81018e00282d71a62001416b88f3059e23fa02cc1230242269a02ac0050c8e23da028c4db1529013e0288b2700c6013c020c59b04d201ac2f38040809f018c028836b136a01644ee888b02b613f402880630a062c9c02789d507fa0eb476280550dfd018e27e82af136a01644ee8063135a222c0ad80550d5a0a0c4ae40558e920152031cb27136a013c4ea805913ba110c3f984bf00aa1d1c37e84a902b6222a030c3b7045d01660288059045e25744e4804f11162ef443840599fca1f3c30a89e909a210c42ec824480ab38e47f240518c2a27a44f780cf01962c9a027c48d08b9012e00280ce808f01445b6404190960aac23f8fb6807f049c45f403b906e2ee2017c981158600ec170802f158a1d7418087f31f82008e2d18477004500ee50a802f1582273c5628929059a30ac0e6824f0d3e2af434585090c7232aa01ac2d3000500be5618abf158200bc0028a43139e085c494402f942a273c55f8ac112520b34615824f0d3e2af438c8b4b0a9e2aea016c8ef0c2e23c2008c14d18c231cc1098b3e801b1384720400b89420f2a003c1d31b91000e0038d13074e002c66a8003000e344c27a8467035d001e01684e70022343c1f9800d0832002c66a866d171e1fd4072818f1caa0f3402a84251a1a001c373402d801a19b40058cd5000606bc0c88ca5001a2e3c0a2802c80230034336800d00163354008802d9b4631aa008cb8f028a00ba006c00d00160c6466a400d800600346868d55171e340c6088419002216dc68b80871a1e1fd41d0802d194a05146358259037e0f3429080a0805b0e840058cd5000606440d7802d18d6123415a402d8216) (q (ReplayFast.packedGroup 6 0x10404a402980e200540278031037a0244014804180a601f402040958be620d2048c6bd09a63a1c186842c808302540bd835b014d00c60488015008217cc0278feb0bde00c42ae4091802a0244020836a809f0054027822f0123072c24380bc809f032c00a822f0396013c26b80c8809f005411781cb000a032200dc61b0d7500562648e13002a0c04067801b093207dc071401b818e005670981f7002a006c61d8090803707dc00a85e70c0e16940388e130d7a123c309804f003620b2071c613009f231c027870b158d02f62f98e390e8e184c34d80bc80e3136c03840c78602031a038c7f3019e01c400484d4817b02f402740299446185422e868105a200a2064c5d501c501c600480c900e2032407781cb0012185422e802f05ba0a4c40087c680e31854038845c81df08bc06480090be603bc1aa849e81df03242f985230b9a171c004849f09b60d743b540c9801203bc11781eb023e00640648e3881df30bc2908fbb1dc903263a3869b0c2a0322074c9af03d223ca03acfeb00e9039e0e785f701d5038e22e84390e59026e0268ebd0a45012e025809a8027012c00940e1937639ba06fc06f0c2a14b206ec6a90df6056c1618ecc81770734074409d8bf2027205ac1cf01bd028e4ee8061126e292445e849502ce2b7204ec4910a22028c06e809d01ba02d403083450a361c7433e80bb12b209c400c8d6081bb249c47680bb80c202d400c828e8147124403089dd156e26241a28f670e361bdc15688bc80c30354051806115d2125c00f4061803e037406589dd01c2033c570861515ba02ec03040e1800a0b4450e40dd8c2a2b7205dca4913ba072c6f686a30e9e038a030c061017608bc2e785c70a0a09945e286048147038406e80d501ce184c051861701962b7a051c939131609c450f80c30086010457380a31495039e06a8613131624e40548ae304e2085410e82050cf208640738a1f03f23f147e48ae681cf292c14082171ea62b9c7e0804281c3037430989de81bb125c24a85a881ab392c57680d5092e29f206ac93b0032278403c8aeb149a0a04049898c81a704945aa40cd855e074458640c5912a21ac43d80d711a1030e5748a1f1272035c4c540bd8dde031205dcb3b045d02a649c8005143e0b344ef40a1800a28244db82cd121102764e68ab31482027400282cd1425027614081d10c262ae404e8a6900f2024c4bf409d8aa60a6455a406796260024579405d8346030c0c7805d013e019a047c9cb111a027c4af408d80121c7a025c08f013a012c306808d1c72214a04ec0050096027416a82d10f1102763c7804b000a0b6c3e2408f8e8e1aac046804b0be61fdc3c380d0811b184c025408b839a3962044c1cd00a101c6092802e80ab02ec017404b809612543be8055108e21343df8071103a1f440458089011a3b4432f868b0e4a15a411d40718efa1efc02a8847013a20f4045808f011202343e887fb1fa21abc34586e10e4a01c411e873b0ad5027602a88470f7e3b24397868d0f560224046867e80ab1f443be87bf0116022404687fb0f0e1abc358868b0dc219843bd8ed1107a207403887390279012e00c80a10096015441487d10efa05a43fd4055817a01543af8019092e023c045809d095612b42e185bb0b7e110476a84bf011e023424885e3104239043f98a950fde16043ec82ed0f0e0ba435786a70e4a0a942b681351036122c418859b01520dfa04ec08b0e06198c359809d0f0e1db202aced300aa048c3b340bd8f92022c3f887870d62198404e87708143012c41c8823092200840178055824a3b4a025c04b00aa02f405080bd01a60354066802081ab022c04487870d621984768860f0f05034e0698491005d034e30b80bc819b18443ea40bd90a6184441940558096215c3088838809701540254071867e023c044808d0ef620f41ed835b102501563af8071019a015439f87d680ab01c405e808b00a9033605e8089034102f63b6878705021ab434e8761191e30ac002876880e31d8c04587b300ab2dd404e404b8f6e00843ba8089011a012c00c81211a09012e0e6879a80371854067804b0042074c1028747000a17d42de85b91e91006600c809900360b3c03184950041006e03184950032001440f4019800a0b641698055075619b44b28083009a021440b801b003202fc05e81fb02c6051c43f405585a60b64031800510fe01c402a80cd01a601e4248849500b200840d28b36819b125c031405585a6001416c8063019a015424e80dd1359033603882d305b2018c002838100f212546b78021092201645a689ad08422d22038c07100c503260708020818f033c26a40c585160342061c0e7115501764b8887b12be01747bb898a817300c406380c5018602e43ae855101a900c606480310aa204f418085eb0caa1d7413385230b9e0cda018c3010a3e00c400d848f0eba1fcc39f84bf0aaa072c00285511dda03345b8827d01de327414586990df603dc078898706ee262a07bcad306ee2ba2078c6170a5a2b0c56f8945042e3a5c10683ad07f903be13e80051c721d1c34d828b08b900c66cf8ead0bd615c401885d3036e0662064c359069a15c4180873f069a0d542f585510a3a174c3ae86870192033413386530b59003641885e90c6a00342d1864e81db30dc42d405980b22244092887e81d707a4166800281d3) (ReplayFast.packedGroup 6 0x123c2468ee3021a10d4007808318f602045da8f11029e0454205400b801635dc248848f089200da005c057091e1244015835b091a0ac476e807b027a171c7b6869100c23d746c18047081e002c03940618922123c1ad848d1ab2102407983eb00160bd4039402b891a123c2488063001e112421a810d005633f4234813d019e096c02180610bd2047409480ad017a046c0bd40cf850e003c087828880c3041c6484057801e3a3c08580570a0e11a42914057891e1244097402b801e1244171400f892201842248057020a0464246835b06a60d5c015810d0aba140417d813704ea076407f80cf001e03940e68cee820b01842f884491916041208cc44900ae17c4645848f16d501ce0b68b0880af1234030805701722c2202bc06106c201cc02b8b6a80e701841b08072812f34dc5da81671a75018624880330242047c2f88005091a047408c8b0901be025c0e980610eba002434f859b0e323bcc02141218922123408c848d023a1124235833f006612340028c370242048a0becfd1001105ee0868435183d05e608e80ff0121029e07c80f5014e03dc0a480c682ef01ac07341739b4201ea0abcb3f02ce31e2011c48d092a008a046cc1f1a5608dc67e402b86ae1e4a013c1590fce009c046802b1e9d05562d0815702aa07520b8c1a904ee05be30d855682db052c075809c803f0e2c00f416b8706007a0b3c385003d058e1c3801e82c30e2400f415d8842007a013c4bb004d05661de802682af0efc013415589be009a0a6c4cd004d052e228802682030064080407f803201fa0a4c019042d051e00c8f1a828b00640fa409385b2024a09cc00504a904ae1a1801e8253366c101409783a637b434f86990e4a1aa4140809681d7136c01340bd839a03ac05e40678836007a019c03300cd048e0198304811f00cc04740a180660282062c033018901ae019806a823b00cc64e40438066010a007c033001d046e0198302823300cc3dc4117806619c2089c0331b8d04460198b28821b00cc393410780660a9a07fc0330fa503f601987bc81f700cc42740f9806625f207bc033139503d60198aae81e300cc46840ef806621ea074c033136d039e019894481cb00cc3d640e38066267a06dc033132d035601989a2819f00cc3e040cd80662c12064c0331641031e0198a3e818700cc4b840bf8066297a05ec03312cd02d60198a2e816700cc44c40a980662422053c0331249028e019895e80f300cc446400990aa0834246803300c629740198009004e0abc467807915a101ee1a8807a813b12dc013404f891e157a019c04f091a00ca04ac231004d023625a802680fb0d0400f406788b2232452b85f91b8a2bcc0338027091a018c4f88ac900f317a4055401595a6005456b407180320772036c079003d01860e9829280bb257409389848027004c36440538012009a027c01503d900de12d855c806700542414031883a007a014c345003d009e0148027006500a601482e1092e1254248812d009e001401b8053023600c2029c01f117622f4430842100f2021c0d58b3e8063007c002803100f22cfc024896517d100c602886170061013e24a86d6806f048409288ac80672ba44c589df0c1e018452582810052277c0028053127100a601b8033009e00a402e8ae3143e277c4c5806304fe196458e8cf500861a6457385e70d52166c30382ed149604e47e4405d8052013c4ef8a1f04fe00dc4c580a91272030c0218551003e014e03c8092809f184c01b4041868e146435a403780522ba4013c015004d00a624a80288067183c06a4029892e007c2488029006e008445d8a1b005e02cc558827f00321a7c35086cf0e461bdc1a2845f15b216fc56e89330a9e00cc56d40378c2200a2019c58719a500a601980d5013a286c56c89330a9e00a456d40338c2e028a018c4951265009e30680d4800304c4000402388c60e6200fc0310f22007c01180270c2e2a02013c20b004d008e0138525003e185c01887a5004200dc01180e71415008e013801f00621e9401b8617004200cc29282e10eba1fcc180806f12ea085c0118a828063125401340298a4a02d2013c1770066271c453802914de1c7c01385e914f602ac51d4029803e185c2468a86804f02342b7402583b607f400c8015159204b43b785f718c1005e00c80170a2200941128027068a0abc014886711660362014c2af01b60142013c345055e185c46080db128100961578015092e067c4678b010702005c4a78019055e14442fc80cd05261a8433086f7190a36440ac85ab00c1005e548802e801b009400b84f10bbe0034013830d0ca9009e0c980bf035d005e00b8025861a2a5200bc2690bbe005c00d81fb004e12e401286070a9e0c442a9853d0212082c73280190579009600b81c3003714dc3ae4017802e0b8418085da802f13c418680191b1e333c21d85f70326005c2d380f50aa6153c29a8225057a12441b140178bbe009c00b8025092237cc14485530a9e3a7429a810901c9003600685e70b360c34303400d803600342ac401b8fb60036014800d061a363a006c00d0052177c2d1830d062e2a54281806d08da11dc0e08fb70a760afc00d40298aba00361868555001a02e401480150086006440182e3000603a406284db091e0172014c5e90c1100367f581ad0019005600a8071009e00c401480cb000a))) (q (q (ReplayFast.packedGroup 6 0x7c0098005010e005c67e40058002003c1348015092a0784200800500920e7c28640058002003c2a781db003e014413480150026002c0088077002e006c29e800519f633e40b38b86801f000400f800f00a200540068495001604b405b8c7b03c210046ee817300223a6c02d8040802f000c005812700ba074c012400f802a156a006c01f001602dc000800b003e10640078067001a006400b8a45000637c434c86a9002600b42ef802a805b05a400140178002007c0018013024e200400b85c10b8609f414086ef08be1d7403486f50b02079400d87230a52296200bc0010006004c093801f0d9e0a3419f80290d321a8435486f71b22005c2a781731eda0fb43368046802f00042ef800300562952006c0190002000c009801f00162a8c0938a3d001a003c1cd80eb025a2c92009c0190002005c0058003092e007c44b88c7116a02dc1408012802f003c00b8617112d005e000800b025a155400780030132007c45a80b7002e0e6c4b28ddd01d62c9200fc617001d005e00580b7004d003e000800b092a177c001802f00de005c00f8019001e005401088bf0a0604c402a809b004f01b459f4021805201c200ac4970001003e000849700021254005802f0006049c00c806f1ef21a8437b845f08821a64354805f067e177c05580170502003c09e8503004e3ef46d081e10496075c023400f80021254005802f0bbe000c055805f067e00a403e8aa7001e05640aa8014803f000400b8495001601bc001802f0bbe218c00c80ab00be125c018807d1241005e0008495001601bc001802f002e007c2a7802110ea26544c988dd1322049c00c8145073600b44b1402180021254005806f0006005c00f854f0bbe0e34017802111822bfc57b8941024e035c00c8a21073600b607587f28043000424a800b00de000c017821f0042230c028812700320734638825f19d500860008495029224fc431858309fe049c00c822c803f000c578898f15de052449e40178002000c140800b092a005c08088dd043e074c0328239027616d4461401380523082001c001092e1254010800302ba006400580e100a201b409680b7072600cc59f40038002000c24a802c8007000424a8021003200dc23b849700da11ec23885e3001617dc01e81b5176a2ec4233801f028236cc08a8b3f0006153c7c6819d006a0162001c001020617dc24b800b0fb6077c3958bf70bda2ebc5c38bb900060c8463780450362004a00fc001006e11ec00c85f7092e01b424a802108ee00f45d88bb7176a11c400587f300721f6c021803b1772012c5d685fd13b200a400f8ee70da5012e0008525052a04d473b813904c214245ce82af0b8a158c33b8bb30da20adc6378bae807700042fb8471092e1254057831517ee0acc18e4039800211dc3f98497092a10d400c85f7176e11ec010854f007201d405783c1062a397418e40399772012c50089f90076160c79480388097012c35c4043886a00844f789f300960abc14f8585177100f60008497001619b440b8c53009a25946ee8b25011a21ba01bc0010bee002c0968019006e05446ee80010286021a01bc001001604b424b849502121d2c04040338bee000200acc990869002609280d30079001600081fb0a9e300a000c00b000a2a6c0028179000100160218117000a010c30780d50086001458487f90502124c0368092800b00140668611009d0016002803301a200540788063017e038c01180fb1be21a64354809100a600dc0a5814d001213dc04e40538d52110c0ad80dd02f900ce0688015017e0a0401980f1092600a408984ae800b038c068808901ea0054002807d0002124c584400581a200045848023002a00141488b790d4100162e1827f08c202d437c80051911013e064804301a100de2818159012a39d43f38273038a00da025c4bf09820252021c0010086032c0de809080872b0c2f480df024a018c6f886990d5200ac0928063073500ae075802b02d9009e2818026806303ac04a402b82ca1822000c03109ce047401886170086013c140800b01ea04440718015013e012c0048001005600ca025c0f50086038c04f804f043e01440458146808700c42738122806300c40668e8705da03d402980d1009e008c07180f10e82196c2eb4031803200c4004804f0086008406d814901cd010e027800900a6008c025821f008603dc03c808f0bae197c3458725047616d46a04043809e087c01180531be2094c34f82ed0e4a057c0218cc70b023504053404b8046014c02780a301f203f402580ee8063018c02780310502015c06d806100660aa40218fc102ed0186018805701b6013c073828104e201fc03580b900d9015e02780231be21a6402b804301961aa403082ed1d0d0186029804f0e82031202bc02300a6179c2cd81a90aea14247e082ed04a608740b7857e8063008402980310ab2179c7e081708063008c02980f70146013c03c808f0002056c0ba865f0dc2126401840018bd2140c2a28000806300c41ee83d9067e04ac1d683af0066002473a813d1de23b62027c0c7018603a405481cd017e028406f802305261a7c34580bb0165011e04b8047175e058c699404782d605845d8404182ae31da01bc14b04b500ae0e9834705222dec35086f70081003e0ac83e4801712440278491001e0b8c248800b00c61124235851d06c2) (ReplayFast.packedGroup 3 0x153c2a9800b001e0024003c007158d002600c80030022231c03681a50011004600c802901b1003630b8001000600442a9800d0026001400c801700520054076401780220034009800780020064005812d0a9e000c0ed800718c10056001802900be183c4854013800200442a7800501610046000854f000a002c008801302a618440118003001600fc01740138002002c00880230aa60014001860f07520084052401180020044000854f000a000c0e8849515e9004600c8553001604b4630804d004d003e30880050006002c56a812711a50036011800300163f5401740058032002c0968001001e153c0ed8015001a)) (q (ReplayFast.packedGroup 2 0x2c0028495000604fc02a40038032002c0968003004e3af46ee8085010631dc63d80c1003a05ac1bf8c78800f000400284950265000e0008009001a153c001849515e1000e00080070016003405b812d00a200642a78553000607440148c611fbe31da003c0010016003405b854f000d0026000800d00a2) (ReplayFast.packedGroup 0 0x10bee000424b8001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24642 : (runProg 6 (evenMask 217) (s24642,get4 s24642 0) p24642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h94 h96 h107 h108 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s24642 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4484,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z968 u84 84),(R (R Z5416 u90 90) u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),Z6933,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3255⟩,⟨⟨(R Z190 u84 84),(R (R Z4940 u78 78) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u57 Z1242 57),Z5688,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2228 107),Z7147,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3519⟩,⟨⟨Z386,(R (R Z5103 u84 84) u93 93),Z386,Z386⟩,⟨(R u96 Z1586 96),Z5848,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u121 Z2535 121),Z7568,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3739⟩,⟨⟨(R u7 Z714 7),(R Z5270 u86 86),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1818,Z6793,Z1818,Z1818⟩,Z2825,(R Z4118 u78 78)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4587,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,Z5490,Z1038,Z1038⟩,⟨Z2047,Z7001,Z2047,Z2047⟩,Z3326⟩,⟨⟨Z268,(R Z4995 u78 78),Z268,Z268⟩,⟨Z1361,Z5707,Z1361,Z1361⟩,⟨Z2295,Z7204,Z2295,Z2295⟩,Z3569⟩,⟨⟨(R u12 Z452 12),(R Z5141 u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u1 Z1663 1),(R Z5872 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2602 116),Z7659,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3787⟩,⟨⟨(R u71 Z751 71),(R (R Z5311 u86 86) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6831,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,Z2865,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4702,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,(R Z5543 u93 93),Z1129,Z1129⟩,⟨Z2083,Z7059,Z2083,Z2083⟩,Z3388⟩,⟨⟨(R u71 Z322 71),(R Z5038 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1389,(R Z5771 u120 120),Z1389,Z1389⟩,⟨Z2404,Z7297,Z2404,Z2404⟩,Z3633⟩,⟨⟨(R Z540 u76 76),(R Z5174 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1723,Z6739,Z1723,Z1723⟩,Z2652,Z3835⟩,⟨⟨(R u65 Z851 65),(R Z5356 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1914,Z6869,Z1914,Z1914⟩,(R u57 Z2946 57),(R Z4248 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4913 u78 78) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5585 u93 93) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7085,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3456⟩,⟨⟨(R u7 Z339 7),(R (R Z5069 u84 84) u86 86),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1427 96),(R Z5825 u120 120),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u107 Z2444 107),Z7469,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3675⟩,⟨⟨Z625,(R (R Z5207 u86 86) u90 90),Z625,Z625⟩,⟨Z1758,Z6758,Z1758,Z1758⟩,Z2719,(R (R Z4051 u78 78) u84 84)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5396 u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1957,Z6898,Z1957,Z1957⟩,(R u121 Z3046 121),Z4356⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4503 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z973,(R Z5429 u93 93),Z973,Z973⟩,⟨(R u71 Z2012 71),Z6938,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4947 u78 78) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5692,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2235 107),Z7164,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3530⟩,⟨⟨(R u1 Z398 1),(R (R Z5113 u84 84) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z5852,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R u121 Z2544 121),Z7587,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3754⟩,⟨⟨(R u7 Z722 7),(R (R Z5289 u86 86) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1831,Z6801,Z1831,Z1831⟩,Z2832,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4643,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5500 u120 120),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2054,Z7039,Z2054,Z2054⟩,Z3353⟩,⟨⟨(R Z295 u78 78),(R Z5005 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1370,(R Z5735 u120 120),Z1370,Z1370⟩,⟨(R (R Z2318 u46 46) u61 61),Z7227,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3589⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z5150 u84 84),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u1 Z1675 1),Z6716,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2635 u52 52),Z7691,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3805⟩,⟨⟨(R u12 Z776 12),(R Z5320 u90 90),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u116 Z1863 116),Z6836,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R Z2872 u120 120),(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4716,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1139 7),(R (R Z5563 u93 93) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7069,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3425⟩,⟨⟨(R u71 Z327 71),(R Z5045 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1393,Z5777,Z1393,Z1393⟩,⟨(R Z2426 u43 43),Z7302,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3644⟩,⟨⟨(R u12 Z551 12),(R (R Z5180 u84 84) u120 120),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1734,Z6743,Z1734,Z1734⟩,Z2658,Z3860⟩,⟨⟨Z859,(R (R Z5370 u90 90) u120 120),Z859,Z859⟩,⟨Z1922,Z6885,Z1922,Z1922⟩,(R u121 Z2956 121),(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4918 u78 78) u84 84) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1175 71),Z5664,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2177 108),Z7096,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3489⟩,⟨⟨(R u7 Z343 7),(R (R Z5073 u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5835 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u64 Z2462 64),Z7496,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3692⟩,⟨⟨(R Z651 u93 93),(R (R Z5223 u86 86) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1762,Z6769,Z1762,Z1762⟩,(R (R Z2743 u54 54) u61 61),(R Z4063 u78 78)⟩,⟨⟨Z926,(R (R Z5400 u90 90) u120 120),Z926,Z926⟩,⟨(R (R Z1974 u110 110) u118 118),Z6903,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 (R u107 Z3056 107) 121),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4544 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z981,(R Z5461 u120 120),Z981,Z981⟩,⟨(R u71 Z2019 71),Z6961,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4956 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5698,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z7189,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3546⟩,⟨⟨(R u65 Z422 65),(R Z5130 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1638 96),(R Z5861 u120 120),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2560,Z7591,Z2560,Z2560⟩,Z3763⟩,⟨⟨(R u71 Z736 71),(R Z5293 u86 86),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1848,Z6810,Z1848,Z1848⟩,Z2843,(R (R Z4136 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4662 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R Z5507 u120 120),Z1077,Z1077⟩,⟨Z2071,Z7045,Z2071,Z2071⟩,Z3373⟩,⟨⟨(R u7 Z306 7),(R Z5016 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1376,(R Z5751 u120 120),Z1376,Z1376⟩,⟨Z2336,Z7258,Z2336,Z2336⟩,Z3595⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5156 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u65 Z1695 65),Z6721,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2643 116),Z7713,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3818⟩,⟨⟨(R u1 Z814 1),(R (R Z5328 u90 90) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,Z6841,Z1893,Z1893⟩,(R Z2876 u120 120),(R Z4196 u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4726 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),(R Z5570 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7073,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3433⟩,⟨⟨(R u71 Z331 71),(R (R Z5054 u78 78) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1398,Z5784,Z1398,Z1398⟩,⟨Z2430,Z7322,Z2430,Z2430⟩,Z3651⟩,⟨⟨(R u12 Z558 12),(R (R Z5190 u84 84) u120 120),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1744,Z6749,Z1744,Z1744⟩,(R u116 Z2695 116),Z3866⟩,⟨⟨Z879,(R Z5376 u90 90),Z879,Z879⟩,⟨Z1928,Z6889,Z1928,Z1928⟩,(R u121 Z2963 121),(R Z4307 u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z4926 u78 78) u86 86),Z141,Z141⟩,⟨Z1195,Z5680,Z1195,Z1195⟩,⟨(R u108 (R u107 Z2219 107) 108),Z7108,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3501⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5085 u84 84) u90 90) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1565,(R Z5840 u120 120),Z1565,Z1565⟩,⟨(R u108 Z2487 108),Z7512,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3708⟩,⟨⟨Z663,(R (R Z5233 u86 86) u93 93),Z663,Z663⟩,⟨Z1768,Z6782,Z1768,Z1768⟩,Z2758,(R Z4091 u78 78)⟩,⟨⟨Z942,(R Z5406 u90 90),Z942,Z942⟩,⟨(R u7 Z1981 7),Z6918,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 (R u107 Z3060 107) 121),(R Z4391 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4560,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z992 u52 52),Z5472,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z2030,Z6993,Z2030,Z2030⟩,Z3317⟩,⟨⟨Z247,(R (R Z4977 u78 78) u93 93),Z247,Z247⟩,⟨Z1347,Z5703,Z1347,Z1347⟩,⟨(R u108 Z2279 108),Z7195,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3563⟩,⟨⟨(R u65 Z430 65),(R (R Z5135 u84 84) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5868,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7605,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3780⟩,⟨⟨(R u71 Z745 71),(R Z5297 u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u108 Z1853 108),Z6817,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2851,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4667,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5529 u93 93) u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2079 u120 120),Z7054,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3382⟩,⟨⟨(R u71 Z318 71),(R Z5020 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1385,Z5766,Z1385,Z1385⟩,⟨(R (R Z2345 u110 110) u125 125),Z7275,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3610⟩,⟨⟨(R u12 Z499 12),(R Z5170 u84 84),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u65 Z1703 65),Z6734,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2647 116),Z7747,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3824⟩,⟨⟨(R u65 Z843 65),(R (R Z5339 u90 90) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1899,Z6847,Z1899,Z1899⟩,(R u57 Z2939 57),(R Z4230 u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4732,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1161 71),(R (R Z5578 u93 93) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z7079,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3447⟩,⟨⟨(R u7 Z335 7),(R (R Z5063 u84 84) u86 86),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u12 Z1408 12),Z5817,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u107 Z2438 107),Z7431,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3663⟩,⟨⟨Z599,(R (R Z5200 u86 86) u90 90),Z599,Z599⟩,⟨Z1754,Z6753,Z1754,Z1754⟩,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R Z3899 u78 78)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5381 u90 90),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6893,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z3020 57),Z4331⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R (R Z4934 u78 78) u86 86) u120 120),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1208 u32 32),(R Z5684 u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z7130,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3509⟩,⟨⟨(R u71 Z367 71),(R Z5095 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1578 u32 32),(R Z5844 u120 120),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2507,Z7523,Z2507,Z2507⟩,Z3715⟩,⟨⟨Z705,(R Z5258 u86 86),Z705,Z705⟩,⟨(R Z1789 u43 43),Z6786,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4112 u78 78) u120 120)⟩,⟨⟨Z958,(R Z5411 u90 90),Z958,Z958⟩,⟨(R u7 Z1990 7),Z6923,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3211,(R (R Z4412 u93 93) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4486,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z969,(R Z5417 u90 90),Z969,Z969⟩,⟨(R u7 Z1997 7),Z6934,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3257⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4944 u78 78) u90 90),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u57 Z1248 57),Z5689,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2230 107),Z7153,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3521⟩,⟨⟨Z387,(R (R Z5108 u84 84) u93 93),Z387,Z387⟩,⟨(R u96 Z1588 96),Z5849,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u121 Z2538 121),Z7578,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3741⟩,⟨⟨(R u7 Z716 7),(R Z5271 u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1819,Z6794,Z1819,Z1819⟩,Z2826,(R Z4119 u78 78)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4623,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1041,(R Z5491 u120 120),Z1041,Z1041⟩,⟨Z2049,Z7017,Z2049,Z2049⟩,Z3328⟩,⟨⟨Z269,(R Z4996 u78 78),Z269,Z269⟩,⟨Z1363,(R Z5714 u120 120),Z1363,Z1363⟩,⟨Z2308,Z7208,Z2308,Z2308⟩,Z3570⟩,⟨⟨(R u12 Z453 12),(R Z5142 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u1 Z1666 1),Z6713,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7681,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3789⟩,⟨⟨Z758,(R Z5312 u86 86),Z758,Z758⟩,⟨(R u108 Z1859 108),Z6832,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2866,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4704,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1132 7),(R Z5544 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),Z7060,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3390⟩,⟨⟨(R u71 Z324 71),(R (R Z5039 u78 78) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1390,Z5772,Z1390,Z1390⟩,⟨Z2411,Z7298,Z2411,Z2411⟩,Z3635⟩,⟨⟨(R u12 Z547 12),(R (R Z5175 u84 84) u120 120),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1724,Z6740,Z1724,Z1724⟩,Z2655,Z3854⟩,⟨⟨(R u65 Z853 65),(R Z5357 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,Z6875,Z1919,Z1919⟩,(R u57 Z2947 57),(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4914 u78 78) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5586 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7087,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3458⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5070 u84 84) u86 86) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5826,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2446 107),Z7490,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3689⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5215 u86 86),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1759,Z6759,Z1759,Z1759⟩,Z2735,(R (R Z4055 u78 78) u86 86)⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z5397 u90 90),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1963,Z6900,Z1963,Z1963⟩,(R u121 (R u107 Z3047 107) 121),(R Z4358 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4504 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z975,Z5447,Z975,Z975⟩,⟨(R u71 Z2013 71),Z6939,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4949 u78 78) u90 90) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5695 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u107 Z2241 107),Z7173,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3531⟩,⟨⟨(R u65 Z415 65),(R (R Z5114 u84 84) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5855,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u121 Z2548 121),Z7588,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3756⟩,⟨⟨(R u7 Z723 7),(R Z5290 u86 86),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6806,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z2834,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1072 u86 86),Z5501,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2055,Z7040,Z2055,Z2055⟩,Z3357⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z5010 u78 78),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1372,Z5736,Z1372,Z1372⟩,⟨(R (R Z2319 u46 46) u61 61),Z7241,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3591⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z5151 u84 84),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u65 Z1689 65),Z6717,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2638 u52 52),Z7692,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3806⟩,⟨⟨(R Z782 u32 32),(R Z5321 u90 90),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6838,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R Z2873 u120 120),(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4722 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),(R Z5564 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),Z7070,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3427⟩,⟨⟨(R u71 Z328 71),(R Z5046 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1394,Z5778,Z1394,Z1394⟩,⟨(R Z2427 u43 43),Z7304,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3645⟩,⟨⟨(R u12 Z552 12),(R Z5182 u84 84),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1735,Z6745,Z1735,Z1735⟩,Z2659,Z3861⟩,⟨⟨Z864,(R Z5371 u90 90),Z864,Z864⟩,⟨Z1923,Z6886,Z1923,Z1923⟩,(R u121 Z2957 121),(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4919 u78 78) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1182,Z5665,Z1182,Z1182⟩,⟨(R (R Z2187 u110 110) u122 122),Z7097,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3491⟩,⟨⟨(R u7 Z344 7),(R (R Z5076 u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5836 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2463,Z7502,Z2463,Z2463⟩,Z3694⟩,⟨⟨Z653,(R (R Z5224 u86 86) u93 93),Z653,Z653⟩,⟨Z1763,Z6774,Z1763,Z1763⟩,(R (R Z2744 u54 54) u61 61),(R Z4064 u78 78)⟩,⟨⟨Z932,(R Z5401 u90 90),Z932,Z932⟩,⟨(R (R Z1975 u110 110) u118 118),Z6905,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u121 Z3057 121),Z4366⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4547,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,Z5465,Z982,Z982⟩,⟨(R u71 Z2021 71),Z6965,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4963 u78 78) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5699 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z7191,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3547⟩,⟨⟨(R u65 Z424 65),(R Z5131 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1640 96),Z5862,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7592,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3775⟩,⟨⟨(R u71 Z739 71),(R Z5294 u86 86),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u108 Z1849 108),Z6811,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2848,(R Z4143 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4663 u120 120),Z35,Z35⟩,⟨Z1079,(R Z5524 u93 93),Z1079,Z1079⟩,⟨Z2074,Z7046,Z2074,Z2074⟩,Z3375⟩,⟨⟨(R u7 Z309 7),(R Z5017 u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1379,Z5762,Z1379,Z1379⟩,⟨Z2339,Z7265,Z2339,Z2339⟩,Z3596⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z5165 u84 84),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1698 65),Z6731,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2644 116),Z7741,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3821⟩,⟨⟨(R u1 Z817 1),(R (R Z5333 u90 90) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,Z6842,Z1894,Z1894⟩,Z2877,(R (R Z4199 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4727 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),(R Z5571 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7074,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3434⟩,⟨⟨(R u71 Z332 71),(R (R Z5055 u78 78) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u12 Z1402 12),(R Z5786 u120 120),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u107 Z2433 107),Z7333,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3653⟩,⟨⟨(R u12 Z560 12),(R (R Z5191 u84 84) u120 120),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1746,Z6750,Z1746,Z1746⟩,(R u116 Z2700 116),Z3868⟩,⟨⟨Z882,(R Z5377 u90 90),Z882,Z882⟩,⟨Z1931,Z6890,Z1931,Z1931⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4927 u78 78) u86 86),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1203 u32 32),Z5681,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7118,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3503⟩,⟨⟨(R u71 Z364 71),(R (R Z5086 u84 84) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1566,Z5841,Z1566,Z1566⟩,⟨Z2489,Z7514,Z2489,Z2489⟩,Z3710⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5250 u86 86),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1771,Z6783,Z1771,Z1771⟩,Z2761,(R Z4094 u78 78)⟩,⟨⟨Z943,(R Z5407 u90 90),Z943,Z943⟩,⟨(R u7 Z1984 7),Z6919,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3071,(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4575,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z996 u52 52),Z5481,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z2041,Z6994,Z2041,Z2041⟩,Z3318⟩,⟨⟨Z262,(R (R Z4978 u78 78) u93 93),Z262,Z262⟩,⟨Z1349,Z5704,Z1349,Z1349⟩,⟨(R u108 Z2280 108),Z7197,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3564⟩,⟨⟨(R u65 Z431 65),(R Z5136 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1649 96),(R Z5869 u120 120),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7607,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3782⟩,⟨⟨(R u71 Z746 71),(R (R Z5300 u86 86) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 Z1854 116),Z6818,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2862,(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4668,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5530 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2080 u120 120),Z7055,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3384⟩,⟨⟨(R u71 Z319 71),(R Z5029 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1386,Z5768,Z1386,Z1386⟩,⟨(R (R Z2346 u110 110) u125 125),Z7293,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3611⟩,⟨⟨(R Z519 u43 43),(R Z5171 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1704 65),Z6735,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2648 116),Z7749,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3825⟩,⟨⟨(R u65 Z845 65),(R Z5352 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1903,Z6858,Z1903,Z1903⟩,(R u57 Z2940 57),(R (R Z4244 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4904 u78 78) u84 84) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1163 71),(R Z5579 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,Z7082,Z2136,Z2136⟩,Z3451⟩,⟨⟨(R u7 Z336 7),(R (R Z5065 u84 84) u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1409,Z5818,Z1409,Z1409⟩,⟨(R u107 Z2439 107),Z7448,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3665⟩,⟨⟨Z609,(R (R Z5201 u86 86) u90 90),Z609,Z609⟩,⟨Z1755,Z6754,Z1755,Z1755⟩,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R Z3903 u84 84)⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z5390 u90 90),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6894,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z3022 57),Z4332⟩⟩,⟨⟨⟨Z164,(R (R Z4935 u78 78) u86 86),Z164,Z164⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),Z5685,(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7132,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3512⟩,⟨⟨(R u71 Z368 71),(R Z5096 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1579,Z5845,Z1579,Z1579⟩,⟨(R u57 Z2509 57),Z7524,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3733⟩,⟨⟨(R u7 Z707 7),(R Z5260 u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1790 u43 43),Z6787,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R Z2769 u118 118) u125 125),(R Z4114 u78 78)⟩,⟨⟨(R Z964 u84 84),(R (R Z5412 u90 90) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1992 7),Z6924,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u64 Z3221 64),(R Z4415 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4501 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z971,(R Z5424 u93 93),Z971,Z971⟩,⟨(R u71 Z2007 71),Z6936,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4945 u78 78) u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u121 Z1276 121),(R Z5690 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2233 107),Z7155,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3524⟩,⟨⟨(R u1 Z389 1),(R (R Z5111 u84 84) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1589 96),(R Z5850 u120 120),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u121 Z2541 121),Z7581,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3750⟩,⟨⟨(R u7 Z719 7),(R (R Z5274 u86 86) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,Z6795,Z1822,Z1822⟩,Z2827,(R (R Z4124 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4624,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,Z5492,Z1046,Z1046⟩,⟨Z2052,Z7037,Z2052,Z2052⟩,Z3351⟩,⟨⟨Z270,(R (R Z4999 u78 78) u120 120),Z270,Z270⟩,⟨Z1364,Z5730,Z1364,Z1364⟩,⟨Z2310,Z7217,Z2310,Z2310⟩,Z3572⟩,⟨⟨(R u12 Z456 12),(R Z5146 u84 84),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u1 Z1672 1),Z6714,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z7689,Z2613,Z2613⟩,Z3801⟩,⟨⟨(R u12 Z771 12),(R Z5315 u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u116 Z1860 116),Z6833,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2868,(R (R Z4178 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4712 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1135 7),(R (R Z5548 u93 93) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2100 57),Z7061,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3422⟩,⟨⟨(R u71 Z325 71),(R Z5040 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1391,Z5773,Z1391,Z1391⟩,⟨(R Z2423 u43 43),Z7299,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3641⟩,⟨⟨(R u12 Z548 12),(R Z5176 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1726,Z6741,Z1726,Z1726⟩,Z2656,Z3858⟩,⟨⟨(R u65 Z854 65),(R (R Z5360 u90 90) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1920,Z6877,Z1920,Z1920⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4915 u78 78) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5660 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2164 108),Z7088,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3472⟩,⟨⟨(R u7 Z341 7),(R (R Z5071 u84 84) u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1461,Z5830,Z1461,Z1461⟩,⟨Z2451,Z7491,Z2451,Z2451⟩,Z3690⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5219 u86 86) u120 120),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1760,Z6761,Z1760,Z1760⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4058 u78 78) u90 90)⟩,⟨⟨Z917,(R Z5398 u90 90),Z917,Z917⟩,⟨(R (R Z1971 u110 110) u118 118),Z6901,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u121 Z3048 121),(R Z4360 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4506,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z976,Z5448,Z976,Z976⟩,⟨(R u71 Z2016 71),Z6951,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4950 u78 78) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5696,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z7176,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3534⟩,⟨⟨(R u65 Z418 65),(R Z5127 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5858,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u121 Z2550 121),Z7589,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3757⟩,⟨⟨(R u7 Z725 7),(R Z5291 u86 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u108 Z1846 108),Z6807,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2836,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4648,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5503 u120 120),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2058,Z7042,Z2058,Z2058⟩,Z3359⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z5013 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1373,Z5745,Z1373,Z1373⟩,⟨(R (R Z2320 u46 46) u61 61),Z7250,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3593⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z5154 u84 84) u120 120),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1692 65),Z6719,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2640 116),Z7696,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3808⟩,⟨⟨(R u96 Z804 96),(R (R Z5324 u90 90) u120 120),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1871,Z6839,Z1871,Z1871⟩,(R Z2874 u120 120),(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4723 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1143 7),(R Z5565 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z7071,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3428⟩,⟨⟨(R u71 Z329 71),(R Z5049 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1396,Z5781,Z1396,Z1396⟩,⟨(R u107 Z2428 107),Z7310,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3647⟩,⟨⟨(R u12 Z554 12),(R Z5185 u84 84),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1741,Z6747,Z1741,Z1741⟩,Z2665,Z3862⟩,⟨⟨Z875,(R Z5374 u90 90),Z875,Z875⟩,⟨Z1924,Z6887,Z1924,Z1924⟩,(R u121 Z2961 121),(R (R Z4303 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4920 u78 78) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1183,(R Z5669 u120 120),Z1183,Z1183⟩,⟨(R u108 (R u107 Z2216 107) 108),Z7102,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3498⟩,⟨⟨(R u71 Z361 71),(R (R Z5080 u84 84) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1553,Z5837,Z1553,Z1553⟩,⟨(R (R Z2476 u44 44) u46 46),Z7504,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,Z3696⟩,⟨⟨Z654,(R (R Z5228 u86 86) u93 93),Z654,Z654⟩,⟨Z1764,Z6779,Z1764,Z1764⟩,(R Z2745 u61 61),(R (R Z4067 u78 78) u93 93)⟩,⟨⟨Z938,(R Z5402 u90 90),Z938,Z938⟩,⟨(R (R Z1976 u110 110) u118 118),Z6906,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u121 (R u107 Z3058 107) 121),(R Z4380 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4548,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z984,Z5466,Z984,Z984⟩,⟨(R u71 Z2022 71),Z6972,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4964 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1341,Z5701,Z1341,Z1341⟩,⟨(R u108 (R u107 Z2274 107) 108),Z7192,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3550⟩,⟨⟨(R u65 Z427 65),(R Z5132 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z5864,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7594,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3776⟩,⟨⟨(R u71 Z740 71),(R (R Z5295 u86 86) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u116 Z1850 116),Z6812,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2849,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4664 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,(R Z5525 u93 93),Z1082,Z1082⟩,⟨(R Z2077 u120 120),Z7048,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3376⟩,⟨⟨(R u7 Z310 7),(R (R Z5018 u78 78) u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1381,Z5763,Z1381,Z1381⟩,⟨(R (R Z2342 u110 110) u125 125),Z7267,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3606⟩,⟨⟨Z493,(R Z5168 u84 84),Z493,Z493⟩,⟨(R u65 Z1700 65),Z6732,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2645 116),Z7742,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3822⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5337 u90 90) u93 93) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,Z6843,Z1895,Z1895⟩,(R u64 Z2887 64),(R Z4214 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4730,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),(R (R Z5574 u93 93) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7075,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3443⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5059 u84 84) u86 86) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1403,(R Z5787 u120 120),Z1403,Z1403⟩,⟨Z2435,Z7413,Z2435,Z2435⟩,Z3656⟩,⟨⟨(R u12 Z563 12),(R Z5192 u84 84),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1750,Z6751,Z1750,Z1750⟩,(R u116 Z2706 116),Z3875⟩,⟨⟨Z885,(R (R Z5379 u90 90) u120 120),Z885,Z885⟩,⟨Z1937,Z6891,Z1937,Z1937⟩,Z3018,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4930 u78 78) u86 86),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1205,Z5682,Z1205,Z1205⟩,⟨(R u108 (R u107 Z2221 107) 108),Z7123,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3505⟩,⟨⟨(R u71 Z365 71),(R (R Z5087 u84 84) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1574 u32 32),Z5842,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u108 Z2498 108),Z7515,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3712⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5251 u86 86),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1787 u43 43),Z6784,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2764,(R Z4095 u78 78)⟩,⟨⟨Z954,(R (R Z5409 u90 90) u120 120),Z954,Z954⟩,⟨(R u7 Z1986 7),Z6920,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3095 u44 44) u52 52) u58 58),(R Z4408 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4583,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z5485 u120 120),Z1023,Z1023⟩,⟨Z2042,Z6995,Z2042,Z2042⟩,Z3319⟩,⟨⟨Z265,(R Z4991 u78 78),Z265,Z265⟩,⟨Z1355,(R Z5705 u120 120),Z1355,Z1355⟩,⟨(R u108 Z2285 108),Z7199,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3566⟩,⟨⟨Z436,(R Z5137 u84 84),Z436,Z436⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5870 u120 120),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u116 Z2589 116),Z7613,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3783⟩,⟨⟨(R u71 Z748 71),(R Z5305 u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u116 Z1856 116),Z6819,(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2863,(R Z4164 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4687,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5539 u93 93) u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2081 u120 120),Z7056,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3385⟩,⟨⟨(R u71 Z320 71),(R (R Z5033 u78 78) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1387,Z5769,Z1387,Z1387⟩,⟨(R Z2347 u125 125),Z7294,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3613⟩,⟨⟨(R u107 Z535 107),(R Z5172 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1706,Z6737,Z1706,Z1706⟩,⟨(R u116 Z2649 116),Z7762,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3830⟩,⟨⟨(R u65 Z847 65),(R Z5353 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1905,Z6862,Z1905,Z1905⟩,(R u57 Z2941 57),(R Z4245 u86 86)⟩⟩,⟨⟨⟨Z87,(R (R (R Z4905 u78 78) u84 84) u90 90),Z87,Z87⟩,⟨(R u71 Z1165 71),(R Z5582 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7083,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3454⟩,⟨⟨(R u7 Z337 7),(R (R Z5066 u84 84) u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u12 Z1410 12),(R Z5820 u120 120),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u107 Z2440 107),Z7458,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3666⟩,⟨⟨Z615,(R (R (R Z5205 u86 86) u90 90) u120 120),Z615,Z615⟩,⟨Z1756,Z6756,Z1756,Z1756⟩,(R (R u116 (R Z2717 u84 84) 116) u120 120),Z3947⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5394 u90 90) u120 120),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6895,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z3033 57),Z4340⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4936 u78 78) u86 86),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1235,Z5686,Z1235,Z1235⟩,⟨(R u108 (R u107 Z2225 107) 108),Z7134,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3515⟩,⟨⟨(R u71 Z369 71),(R (R Z5099 u84 84) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u96 Z1584 96),Z5846,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u57 Z2512 57),Z7526,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3735⟩,⟨⟨(R u7 Z710 7),(R Z5266 u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1791 u43 43),Z6788,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R Z2770 u118 118) u125 125),(R Z4115 u78 78)⟩,⟨⟨(R Z966 u84 84),(R Z5413 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1993 7),Z6925,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3231,(R Z4416 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4502 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z972,(R (R Z5428 u93 93) u120 120),Z972,Z972⟩,⟨(R u71 Z2010 71),Z6937,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4946 u78 78) u90 90),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u121 Z1277 121),Z5691,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2234 107),Z7158,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3527⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5112 u84 84) u93 93) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1605 u93 93),(R Z5851 u120 120),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u121 Z2542 121),Z7582,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3753⟩,⟨⟨(R u7 Z720 7),(R Z5275 u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,Z6796,Z1825,Z1825⟩,Z2830,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4640 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1049,(R Z5496 u120 120),Z1049,Z1049⟩,⟨Z2053,Z7038,Z2053,Z2053⟩,Z3352⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z5000 u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1369,Z5732,Z1369,Z1369⟩,⟨(R (R Z2316 u46 46) u61 61),Z7220,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3574⟩,⟨⟨Z459,(R Z5149 u84 84),Z459,Z459⟩,⟨(R u1 Z1674 1),Z6715,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2632,Z7690,Z2632,Z2632⟩,Z3803⟩,⟨⟨Z773,(R Z5317 u90 90),Z773,Z773⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6834,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,Z2869,(R (R Z4180 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4715,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1137 7),(R Z5550 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2102 57),Z7068,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3424⟩,⟨⟨(R u71 Z326 71),(R (R Z5044 u78 78) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1392,(R Z5776 u120 120),Z1392,Z1392⟩,⟨Z2425,Z7300,Z2425,Z2425⟩,Z3642⟩,⟨⟨(R u12 Z549 12),(R Z5177 u84 84),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1729,Z6742,Z1729,Z1729⟩,Z2657,Z3859⟩,⟨⟨(R u65 Z856 65),(R Z5361 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1921,Z6884,Z1921,Z1921⟩,(R u121 Z2955 121),(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4917 u78 78) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1174 71),Z5661,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2166 108),Z7090,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3488⟩,⟨⟨(R u7 Z342 7),(R (R Z5072 u84 84) u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5833,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2454,Z7494,Z2454,Z2454⟩,Z3691⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5220 u86 86),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1761,Z6764,Z1761,Z1761⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4059 u78 78) u90 90)⟩,⟨⟨Z922,(R Z5399 u90 90),Z922,Z922⟩,⟨(R Z1973 u118 118),Z6902,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z3055 121),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4508,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z978,(R Z5451 u120 120),Z978,Z978⟩,⟨(R u71 Z2018 71),Z6954,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4951 u78 78) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1312 u58 58),Z5697,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z7188,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3545⟩,⟨⟨(R u65 Z421 65),(R Z5128 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1637 96),(R Z5860 u120 120),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 Z2551 121),Z7590,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3760⟩,⟨⟨(R u71 Z733 71),(R Z5292 u86 86),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u116 Z1847 116),Z6808,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2838,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4654,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5506 u120 120),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2067,Z7043,Z2067,Z2067⟩,Z3372⟩,⟨⟨(R u7 Z304 7),(R Z5015 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1375,(R Z5750 u120 120),Z1375,Z1375⟩,⟨Z2332,Z7252,Z2332,Z2332⟩,Z3594⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5155 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1694 65),Z6720,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2642 116),Z7707,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3809⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z5325 u90 90),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1879,Z6840,Z1879,Z1879⟩,(R Z2875 u120 120),(R Z4188 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4724 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1145 7),(R (R Z5569 u93 93) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z7072,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3430⟩,⟨⟨(R u71 Z330 71),(R Z5052 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u12 Z1397 12),(R Z5783 u120 120),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2429,Z7320,Z2429,Z2429⟩,Z3649⟩,⟨⟨(R u12 Z557 12),(R Z5188 u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1743,Z6748,Z1743,Z1743⟩,(R u116 Z2694 116),Z3864⟩,⟨⟨Z877,(R Z5375 u90 90),Z877,Z877⟩,⟨Z1925,Z6888,Z1925,Z1925⟩,(R u121 Z2962 121),(R (R Z4304 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4921 u78 78) u86 86) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1189,Z5670,Z1189,Z1189⟩,⟨(R u108 (R u107 Z2217 107) 108),Z7107,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3500⟩,⟨⟨(R u71 Z362 71),(R (R Z5081 u84 84) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1564,Z5839,Z1564,Z1564⟩,⟨(R u108 Z2485 108),Z7507,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3707⟩,⟨⟨Z657,(R (R (R Z5232 u86 86) u93 93) u120 120),Z657,Z657⟩,⟨Z1765,Z6780,Z1765,Z1765⟩,Z2757,(R Z4082 u78 78)⟩,⟨⟨Z940,(R (R Z5405 u90 90) u120 120),Z940,Z940⟩,⟨Z1977,Z6910,Z1977,Z1977⟩,(R u121 Z3059 121),(R Z4383 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4552,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z987,(R Z5470 u120 120),Z987,Z987⟩,⟨(R u71 Z2023 71),Z6973,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4976 u78 78) u93 93) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1346,(R Z5702 u120 120),Z1346,Z1346⟩,⟨(R u108 (R u107 Z2276 107) 108),Z7194,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3551⟩,⟨⟨(R u65 Z428 65),(R Z5134 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5866 u120 120),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7596,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3778⟩,⟨⟨(R u71 Z742 71),(R Z5296 u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6813,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,Z2850,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4666,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,(R Z5526 u93 93),Z1088,Z1088⟩,⟨Z2078,Z7050,Z2078,Z2078⟩,Z3380⟩,⟨⟨(R u7 Z317 7),(R Z5019 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1384,(R Z5765 u120 120),Z1384,Z1384⟩,⟨(R (R Z2344 u110 110) u125 125),Z7273,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3609⟩,⟨⟨(R u12 Z496 12),(R (R Z5169 u84 84) u120 120),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u65 Z1701 65),Z6733,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2646 116),Z7743,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3823⟩,⟨⟨(R u65 Z840 65),(R (R Z5338 u90 90) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,Z6845,Z1897,Z1897⟩,Z2888,(R Z4227 u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4731,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1158 71),(R Z5575 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),Z7077,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3446⟩,⟨⟨Z334,(R (R Z5061 u84 84) u86 86),Z334,Z334⟩,⟨(R u12 Z1404 12),Z5788,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2437,Z7420,Z2437,Z2437⟩,Z3661⟩,⟨⟨(R (R u12 Z572 12) u44 44),(R (R Z5198 u86 86) u90 90),(R (R u12 Z572 12) u44 44),(R (R u12 Z572 12) u44 44)⟩,⟨Z1752,Z6752,Z1752,Z1752⟩,(R (R u116 Z2713 116) u120 120),Z3881⟩,⟨⟨Z887,(R Z5380 u90 90),Z887,Z887⟩,⟨(R (R Z1945 u46 46) u54 54),Z6892,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z3019 57),(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4931 u78 78) u86 86),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1207 u32 32),Z5683,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7129,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3506⟩,⟨⟨(R u71 Z366 71),(R Z5090 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1577 u32 32),Z5843,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7517,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3713⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5255 u86 86) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1788,Z6785,Z1788,Z1788⟩,(R (R Z2766 u118 118) u125 125),(R Z4096 u78 78)⟩,⟨⟨Z956,(R Z5410 u90 90),Z956,Z956⟩,⟨(R u7 Z1987 7),Z6922,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u116 (R u108 Z3117 108) 116),(R (R Z4411 u93 93) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4584,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,Z5486,Z1032,Z1032⟩,⟨Z2044,Z6996,Z2044,Z2044⟩,Z3322⟩,⟨⟨Z267,(R Z4992 u78 78),Z267,Z267⟩,⟨Z1358,(R Z5706 u120 120),Z1358,Z1358⟩,⟨(R u108 (R Z2294 u76 76) 108),Z7203,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3568⟩,⟨⟨Z440,(R Z5138 u84 84),Z440,Z440⟩,⟨Z1659,Z5871,Z1659,Z1659⟩,⟨(R u116 Z2590 116),Z7633,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3784⟩,⟨⟨(R u71 Z749 71),(R (R Z5310 u86 86) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1857,Z6829,Z1857,Z1857⟩,Z2864,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4688,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5540 u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2082 u120 120),Z7058,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3386⟩,⟨⟨(R u71 Z321 71),(R Z5036 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1388,Z5770,Z1388,Z1388⟩,⟨Z2401,Z7295,Z2401,Z2401⟩,Z3620⟩,⟨⟨(R u107 Z538 107),(R Z5173 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1712,Z6738,Z1712,Z1712⟩,Z2651,Z3833⟩,⟨⟨(R u65 Z849 65),(R Z5355 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1911,Z6864,Z1911,Z1911⟩,(R u57 Z2945 57),(R Z4247 u86 86)⟩⟩,⟨⟨⟨Z88,(R (R Z4909 u78 78) u84 84),Z88,Z88⟩,⟨(R u71 Z1167 71),(R (R Z5584 u93 93) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7084,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3455⟩,⟨⟨(R u7 Z338 7),(R (R Z5067 u84 84) u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u12 Z1414 12),Z5821,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2441,Z7463,Z2441,Z2441⟩,Z3670⟩,⟨⟨Z621,(R (R Z5206 u86 86) u90 90),Z621,Z621⟩,⟨Z1757,Z6757,Z1757,Z1757⟩,(R (R u116 (R Z2718 u84 84) 116) u120 120),Z3955⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5395 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1951,Z6896,Z1951,Z1951⟩,(R u121 Z3045 121),Z4344⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4937 u78 78) u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u57 Z1239 57),Z5687,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2226 107),Z7145,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3517⟩,⟨⟨(R u71 Z370 71),(R Z5100 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u96 Z1585 96),(R Z5847 u120 120),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u57 Z2518 57),Z7567,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3737⟩,⟨⟨(R u7 Z713 7),(R Z5269 u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1814,Z6790,Z1814,Z1814⟩,(R Z2771 u125 125),(R Z4116 u78 78)⟩,⟨⟨(R Z967 u84 84),(R (R Z5415 u90 90) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),Z6932,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3254,Z4472⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24642 ok24642)
