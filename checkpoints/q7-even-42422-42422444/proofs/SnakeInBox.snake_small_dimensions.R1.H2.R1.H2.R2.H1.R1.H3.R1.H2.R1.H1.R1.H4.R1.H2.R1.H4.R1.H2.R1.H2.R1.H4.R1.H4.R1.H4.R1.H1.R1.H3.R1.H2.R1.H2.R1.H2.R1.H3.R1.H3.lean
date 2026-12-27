import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s18418 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6493920521460625080328) (lf 90117) (lf 90117)) (lf 1026915284114751620) (lf 62128917192777) (lf 3227943)) (node (node (lf 352267) (lf 8191291192222633558024) (lf 352267) (lf 352267)) (lf 12819226795) (lf 5973385289) (lf 3162479)) (node (node (lf 14027202705) (lf 6125057705276382412822) (lf 14027202705) (lf 14027202705)) (lf 35738356162593) (lf 15772475619) (lf 136348770959472)) (node (node (lf 88521223397525) (lf 828759094365454384) (lf 88521223397525) (lf 88521223397525)) (lf 13490512069) (lf 16040943823) (lf 8412724209487914467392))) (node (node (node (lf 1335431) (lf 7674521149379438624776) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 5839167571) (lf 3522875)) (node (node (lf 112711552835717) (lf 666609716570521612) (lf 112711552835717) (lf 112711552835717)) (lf 106114751766673) (lf 999920078253801626) (lf 117656804573195)) (node (node (lf 14295408773) (lf 7674755344256643710998) (lf 14295408773) (lf 14295408773)) (lf 15235326147) (lf 1062975421309026468) (lf 1053944574500093992)) (node (node (lf 6375596055) (lf 936856480538820676) (lf 6375596055) (lf 6375596055)) (lf 8043708269824413548682) (lf 1693419988264353848) (lf 8043744298613848326220))) (node (node (node (lf 4630814725) (lf 7453223270889304653832) (lf 4630814725) (lf 4630814725)) (lf 8633913991695749628042) (lf 121510330785941) (lf 3293515)) (node (node (lf 1302673) (lf 7453250294686092181516) (lf 1302673) (lf 1302673)) (lf 12752191654) (lf 12913153249393488019486) (lf 1053944576715079738)) (node (node (lf 5973155863) (lf 6494019613846566944800) (lf 5973155863) (lf 5973155863)) (lf 125908377247941) (lf 136354878750920) (lf 864785693971841068)) (node (lf 6509830173) (lf 121509793800333) (lf 3195139) (lf 1008923971792142422))) (node (node (node (lf 581639) (lf 792708307113869320) (lf 581639) (lf 581639)) (lf 1433647) (lf 122609976631447) (lf 3473755)) (node (node (lf 5435957261) (lf 6789122476433113088020) (lf 5435957261) (lf 5435957261)) (lf 12752216234) (lf 53332287299617) (lf 963886877550231636)) (node (node (lf 85232590957989897410068490) (lf 7674737337554715590692) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 7896134315035445444742) (lf 1062978719843958954) (lf 1116994970223247418)) (node (lf 2886000675) (lf 6375989319) (lf 3260687) (lf 1117018059967430756)))) (node (node (node (node (lf 286731) (lf 7305577260705321746440) (lf 286731) (lf 286731)) (lf 10847144907794660253702) (lf 114912858317001) (lf 3162411)) (node (node (lf 1400971) (lf 5682263784414951669772) (lf 1400971) (lf 1400971)) (lf 16040583343) (lf 8120967257) (lf 3309935)) (node (node (lf 10403094675) (lf 6494001593950499291158) (lf 10403094675) (lf 10403094675)) (lf 106115691323553) (lf 15772442787) (lf 7527046286976412385308)) (node (node (lf 990879889489084564) (lf 891809489148756016) (lf 990879889489084564) (lf 990879889489084564)) (lf 14027399365) (lf 1076488969238724782) (lf 9150611986836148224064))) (node (node (node (lf 1597579) (lf 6493947543058389352456) (lf 1597579) (lf 1597579)) (lf 90068884478223274941366282) (lf 14698586323) (lf 3547567)) (node (node (lf 7527046280383705464964) (lf 6051207673089068548108) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 864788446912544912) (lf 14832853205) (lf 94567328481320)) (node (node (lf 10256777031044682629126) (lf 8191075029336124031002) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 14161633475) (lf 16040911075) (lf 1116998268757737512)) (node (node (lf 12819112095) (lf 8781560015069509140550) (lf 12819112095) (lf 12819112095)) (lf 1679437) (lf 16040845503) (lf 1117004865827897420))) (node (node (node (lf 13221568645) (lf 6272640657369000624136) (lf 13221568645) (lf 13221568645)) (lf 24741897609229) (lf 120960574963860) (lf 3244369)) (node (node (lf 1433739) (lf 7674737324360576057356) (lf 1433739) (lf 1433739)) (lf 12752044182) (lf 15101321431) (lf 105562176880704)) (node (node (lf 3825377289) (lf 8781442900588476366880) (lf 3825377289) (lf 3825377289)) (lf 8412670172895966150788) (lf 16644866248) (lf 963864885774172204)) (node (lf 123705863954589) (lf 8707800064226900869260) (lf 3350935) (lf 1053959968065929302))) (node (node (node (lf 1630343) (lf 7674674271766769500168) (lf 1630343) (lf 1630343)) (lf 7449485359) (lf 122060220809366) (lf 3342687)) (node (node (lf 3288604689) (lf 7305793440084505690132) (lf 3288604689) (lf 3288604689)) (lf 11732417495893935505438) (lf 123709958095056) (lf 1008923973335646294)) (node (node (lf 6862900449933387776138) (lf 792724799788285990) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1646665) (lf 15906726061) (lf 9150503900445091135552)) (node (lf 11476983971) (lf 14027448519) (lf 3227927) (lf 6124949611188743929864)))) (node (node (node (node (lf 548899) (lf 8191020976244990836744) (lf 548899) (lf 548899)) (lf 26940786663461) (lf 114912724066449) (lf 3309867)) (node (node (lf 80999653353768227677749252) (lf 6272559594774731063308) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 62125695672361) (lf 1558297154224275530) (lf 3252619)) (node (node (lf 14161240211) (lf 7305739397988488773654) (lf 14161240211) (lf 14161240211)) (lf 106115221553312) (lf 195719848542244) (lf 9150449837458353291292)) (node (node (lf 2214846491) (lf 882806687940509752) (lf 2214846491) (lf 2214846491)) (lf 1663051) (lf 974899) (lf 9150639008433912496192))) (node (node (node (lf 7158066364012550996100) (lf 6789122469836043321352) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 129204227498147) (lf 14430134467) (lf 3211591)) (node (node (lf 647185) (lf 7231799293808627335180) (lf 647185) (lf 647185)) (lf 1507492) (lf 15101304989) (lf 128652189450280)) (node (node (lf 1543675913) (lf 891797394520850458) (lf 1543675913) (lf 1543675913)) (lf 55531042086981) (lf 16040911015) (lf 981901273039798312)) (node (node (lf 14966579355) (lf 1071965570348023878) (lf 14966579355) (lf 14966579355)) (lf 44535388872717) (lf 15973728446) (lf 9150566961834990714964))) (node (node (node (lf 11074183301) (lf 747672310840082440) (lf 11074183301) (lf 11074183301)) (lf 130304007577771) (lf 1761367) (lf 3391829)) (node (node (lf 1695879) (lf 5903633724897170210836) (lf 1695879) (lf 1695879)) (lf 16711688377) (lf 14967038159) (lf 954873081225707592)) (node (node (lf 5972959241) (lf 891800693055733792) (lf 5972959241) (lf 5972959241)) (lf 98531217785703672605851654) (lf 1630363545429098570) (lf 1116987273641852972)) (node (lf 864779649745649808) (lf 1695823) (lf 3326217) (lf 9150612001129799385178))) (node (node (node (lf 79791760605864921497911300) (lf 882780299661443080) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228243495) (lf 5973401685) (lf 3457381)) (node (node (lf 10805715085) (lf 7674755343157132083220) (lf 10805715085) (lf 10805715085)) (lf 12953575611) (lf 123709823778976) (lf 1117010364392734806)) (node (node (lf 8043618172539877081226) (lf 882796792335859750) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 48933703852103) (lf 1067481769849749676) (lf 8634031095177303195712)) (node (lf 1351717) (lf 14966972619) (lf 3244315) (lf 7305541231908302716936)))) (node (node (node (node (lf 1204357) (lf 6493929528659879837704) (lf 1204357) (lf 1204357)) (lf 31338833174537) (lf 941365585509941392) (lf 3309873)) (node (node (lf 95117487743109) (lf 7231790286609372577804) (lf 95117487743109) (lf 95117487743109)) (lf 91880723694654925561987088) (lf 122610245066907) (lf 3219847)) (node (node (lf 10537312403) (lf 7674728322658879438870) (lf 10537312403) (lf 10537312403)) (lf 5033746499) (lf 130307497681061) (lf 9150638988642703196188)) (node (node (lf 2080595991) (lf 1071957873766629432) (lf 2080595991) (lf 2080595991)) (lf 99740291179273090748661770) (lf 1859795) (lf 8486484168583169130568))) (node (node (node (lf 4630585349) (lf 6125057697579801018376) (lf 4630585349) (lf 4630585349)) (lf 6862972516324592599178) (lf 8043744303020015894674) (lf 3342663)) (node (node (lf 647215) (lf 6272586616372495335436) (lf 647215) (lf 647215)) (lf 12819308711) (lf 1826911) (lf 963864887317676076)) (node (node (lf 3825475607) (lf 6493992592248802672672) (lf 3825475607) (lf 3825475607)) (lf 125908377182403) (lf 127008828350631) (lf 1117021358502264872)) (node (lf 1318945) (lf 121510062301381) (lf 925793) (lf 9150639019429028773972))) (node (node (node (lf 1105927) (lf 7231916385199915925512) (lf 1105927) (lf 1105927)) (lf 1062946280693907620) (lf 52232641470535) (lf 3539285)) (node (node (lf 7600842271574581133446) (lf 6789077440436839301140) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 34638576050203) (lf 53332690018385) (lf 1026930675263766600)) (node (node (lf 50031738724379) (lf 747687704002871332) (lf 50031738724379) (lf 50031738724379)) (lf 113812943986883) (lf 131407411962027) (lf 963872582355566650)) (node (lf 1008911880453062800) (lf 7449747535) (lf 3326221) (lf 1035951067114553440))) (node (node (node (lf 109960827576454) (lf 891787498916200456) (lf 109960827576454) (lf 109960827576454)) (lf 11879702695) (lf 8120901719) (lf 3391851)) (node (node (lf 11879456905) (lf 6789122477532624715798) (lf 11879456905) (lf 11879456905)) (lf 1564831) (lf 15504023779) (lf 1117015861950873696)) (node (node (lf 15944730714125) (lf 792726998811541546) (lf 15944730714125) (lf 15944730714125)) (lf 44535120437257) (lf 13503521126143666798638) (lf 9150548936441364922432)) (node (lf 15369281699) (lf 16040845519) (lf 3522845) (lf 5682263782215928414216))))) (node (node (node (node (node (lf 286725) (lf 6789068426640514777096) (lf 286725) (lf 286725)) (lf 1368103) (lf 101553310987325458780586000) (lf 3260711)) (node (node (lf 614411) (lf 999873890375893000) (lf 614411) (lf 614411)) (lf 16040452267) (lf 8120901717) (lf 3244399)) (node (node (lf 1204243) (lf 6272631657866327261206) (lf 1204243) (lf 1204243)) (lf 35737953509409) (lf 15504007363) (lf 864776894657396764)) (node (node (lf 86322065875085) (lf 7305793455477668479024) (lf 86322065875085) (lf 86322065875085)) (lf 110514274869385) (lf 16040943791) (lf 1008911877164236864))) (node (node (node (lf 1597575) (lf 675614716802023432) (lf 1597575) (lf 1597575)) (lf 58827831877675) (lf 6107603027) (lf 3277119)) (node (node (lf 112711552966797) (lf 8191020978444014092300) (lf 112711552966797) (lf 112711552966797)) (lf 864788446912544912) (lf 990912328639266970) (lf 864776899690758172)) (node (node (lf 954848892909928580) (lf 936831191771381782) (lf 954848892909928580) (lf 954848892909928580)) (lf 13624729795) (lf 1892455) (lf 1116994970222805032)) (node (node (lf 6375858207) (lf 999906875724726340) (lf 6375858207) (lf 6375858207)) (lf 8634004080183119200394) (lf 2039992) (lf 963882477960216652))) (node (node (node (lf 9463472261) (lf 7674584199774221926408) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 117112149942421) (lf 3342667)) (node (node (lf 1433745) (lf 765688908372852748) (lf 1433745) (lf 1433745)) (lf 12752191638) (lf 12913148743045081579550) (lf 1116994971498381370)) (node (node (lf 2214764553) (lf 765699903489130528) (lf 2214764553) (lf 2214764553)) (lf 7822338331541218279556) (lf 16644882660) (lf 9150449846254446313516)) (node (lf 53328528777233) (lf 130305886822541) (lf 3227907) (lf 9150593984532266614870))) (node (node (node (lf 1122439) (lf 8781442887394336833544) (lf 1122439) (lf 1122439)) (lf 3288719403) (lf 118211661586583) (lf 3490139)) (node (node (lf 2214731785) (lf 720657310145576980) (lf 2214731785) (lf 2214731785)) (lf 12752216218) (lf 123710025212113) (lf 1008922873824018516)) (node (node (lf 102815008792731) (lf 891802892078989348) (lf 102815008792731) (lf 102815008792731)) (lf 8486430125394151096454) (lf 1071985919098699946) (lf 900825486107148352)) (node (lf 11208532131) (lf 7449731143) (lf 3293455) (lf 1117021358502314090)))) (node (node (node (node (lf 548875) (lf 7453151213295266594824) (lf 548875) (lf 548875)) (lf 10847144907794593103878) (lf 123709085573325) (lf 3195179)) (node (node (lf 1663115) (lf 5903624713299868942348) (lf 1663115) (lf 1663115)) (lf 1450033) (lf 8120901705) (lf 3342703)) (node (node (lf 14161191059) (lf 747680007421476886) (lf 14161191059) (lf 14161191059)) (lf 106115288670369) (lf 8634112179769926238370) (lf 7822194192156302082076)) (node (node (lf 990879889489084556) (lf 909823887658270768) (lf 990879889489084556) (lf 990879889489084556)) (lf 13490495625) (lf 62129856716849) (lf 1035933474928508992))) (node (node (node (lf 1335443) (lf 6051252706886319079432) (lf 1335443) (lf 1335443)) (lf 90068884532267569981440010) (lf 14295916739) (lf 3195205)) (node (node (lf 7527046286980976582794) (lf 6272568601973985820684) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 105564995960976) (lf 14832853197) (lf 109960491499560)) (node (node (lf 14429642899) (lf 7453232287984164061210) (lf 14429642899) (lf 14429642899)) (lf 15235375299) (lf 15504007367) (lf 1008916274136809512)) (node (node (lf 14966595743) (lf 936857580050448454) (lf 14966595743) (lf 14966595743)) (lf 44535388921925) (lf 1949918) (lf 8265105231896812109908))) (node (node (node (lf 10000375941) (lf 6494001586253917896712) (lf 10000375941) (lf 10000375941)) (lf 26941055082509) (lf 117112082825364) (lf 3293521)) (node (node (lf 1695883) (lf 891789697939456012) (lf 1695883) (lf 1695883)) (lf 1515577) (lf 15101321423) (lf 105562445316160)) (node (node (lf 5972860937) (lf 828750298272432160) (lf 5972860937) (lf 5972860937)) (lf 1630279) (lf 1925227) (lf 9150548925446248644652)) (node (lf 106113677893777) (lf 8707854109071898132620) (lf 3178761) (lf 1117010363386036310))) (node (node (node (lf 1122313) (lf 828737104132898824) (lf 1122313) (lf 1122313)) (lf 3154468903) (lf 118211594469526) (lf 3514795)) (node (node (lf 5436088337) (lf 882786896731209748) (lf 5436088337) (lf 5436088337)) (lf 11732417495893935505438) (lf 123709958095008) (lf 1026938371845161046)) (node (node (lf 8043492070650799079562) (lf 7305739406784581795878) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 44535120453701) (lf 15906676941) (lf 7896161332227578953792)) (node (lf 15235080355) (lf 14966989007) (lf 3277079) (lf 6272523563778688778248)))) (node (node (node (node (lf 77978150488493595035746308) (lf 5903633718300100444168) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 31338833174565) (lf 123709085556881) (lf 3457325)) (node (node (lf 81000833945388945089052676) (lf 6493920523659648335884) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 62126769446957) (lf 1558297154224275482) (lf 3408249)) (node (node (lf 945840594210685075) (lf 828744800714293270) (lf 945840594210685075) (lf 945840594210685075)) (lf 1597507) (lf 195719848296484) (lf 963856089681149980)) (node (node (lf 2214846487) (lf 7674737348549831868472) (lf 2214846487) (lf 2214846487)) (lf 58829979623499) (lf 811091) (lf 1116998268758130752))) (node (node (node (lf 1089541) (lf 7231844327605877866504) (lf 1089541) (lf 1089541)) (lf 129205167038635) (lf 14430134419) (lf 3227975)) (node (node (lf 385035) (lf 7674521151578461880332) (lf 385035) (lf 385035)) (lf 1507476) (lf 14832804045) (lf 9060614184)) (node (node (lf 3825393685) (lf 909811793030365210) (lf 3825393685) (lf 3825393685)) (lf 55531042021381) (lf 15503777959) (lf 1053958868151468072)) (node (node (lf 12819095703) (lf 999910174259609674) (lf 12819095703) (lf 12819095703)) (lf 114912724082885) (lf 991345) (lf 9150593983432754987092))) (node (node (node (lf 13221666949) (lf 8191102041038283653128) (lf 13221666949) (lf 13221666949)) (lf 130303739125925) (lf 52232775721031) (lf 3424597)) (node (node (lf 1433759) (lf 6051207677487115059220) (lf 1433759) (lf 1433759)) (lf 16711688377) (lf 14967038111) (lf 963880280480464968)) (node (node (lf 5973155873) (lf 936836689329520672) (lf 5973155873) (lf 5973155873)) (lf 98531217821732469624815622) (lf 1630363545429098538) (lf 7822284280641524072506)) (node (lf 1008894837821505680) (lf 5436465227) (lf 3178765) (lf 9150639022727563657306))) (node (node (node (lf 79174032212100) (lf 8191237149027105013768) (lf 79174032212100) (lf 79174032212100)) (lf 7449468967) (lf 53332287348809) (lf 3506533)) (node (node (lf 11879456909) (lf 936830092259754004) (lf 11879456909) (lf 11879456909)) (lf 1581247) (lf 1859683) (lf 1117012563684425818)) (node (node (lf 1286173) (lf 7674737338654227218470) (lf 1286173) (lf 1286173)) (lf 44535120453641) (lf 1957999) (lf 954868681635692608)) (node (lf 55528357437477) (lf 16040714443) (lf 3277083) (lf 7674476113383164837896)))) (node (node (node (node (lf 1335429) (lf 6789077433839769534472) (lf 1335429) (lf 1335429)) (lf 26940786647049) (lf 1008921229322190992) (lf 3326257)) (node (node (lf 95118293082253) (lf 7305577262904345001996) (lf 95118293082253) (lf 95118293082253)) (lf 91882494582086001678942224) (lf 122610245001371) (lf 3416479)) (node (node (lf 14295408787) (lf 882787996242837526) (lf 14295408787) (lf 14295408787)) (lf 13356277955) (lf 15906676933) (lf 1116978477548830748)) (node (node (lf 4228112411) (lf 891820484265033796) (lf 4228112411) (lf 4228112411)) (lf 99740291233317385855918090) (lf 1851602) (lf 8634085142770878251080))) (node (node (node (lf 1409392645) (lf 6272631650169745866760) (lf 1409392645) (lf 1409392645)) (lf 8633859947400709554314) (lf 1531272257522516036) (lf 3195211)) (node (node (lf 81605370723245044590002182) (lf 693631314334793740) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12819308695) (lf 53332690001951) (lf 94567060602924)) (node (node (lf 5972959255) (lf 738678305724858400) (lf 5972959255) (lf 5972959255)) (lf 117111747322053) (lf 1071983720075411622) (lf 136347495825448)) (node (lf 2214846493) (lf 130306155323589) (lf 925761) (lf 1117009263874408532))) (node (node (node (lf 73735) (lf 7305703361494888349704) (lf 73735) (lf 73735)) (lf 1062946280693907596) (lf 65427317907527) (lf 3359067)) (node (node (lf 1187857) (lf 7305586274501646270484) (lf 1187857) (lf 1187857)) (lf 1414164371814629418) (lf 53332690018337) (lf 109960223391816)) (node (node (lf 50031738740763) (lf 765702102512386084) (lf 50031738740763) (lf 50031738740763)) (lf 118211393167559) (lf 131407411765419) (lf 1008908578629353530)) (node (lf 1335331) (lf 5302214727) (lf 3162383) (lf 1053965465624068192))) (node (node (node (lf 109960827576452) (lf 8191246156226359771144) (lf 109960827576452) (lf 109960827576452)) (lf 12819243183) (lf 53332287332425) (lf 3457387)) (node (node (lf 14026940553) (lf 7305631311597431685142) (lf 14026940553) (lf 14026940553)) (lf 1581121) (lf 15772459235) (lf 126452897808486)) (node (node (lf 18143888187405) (lf 882798991359115306) (lf 18143888187405) (lf 18143888187405)) (lf 48933166948361) (lf 13503521126143398363182) (lf 8265123235300205346880)) (node (lf 11611185285) (lf 8781650092566125297862) (lf 3277089) (lf 5903624711100845686792))))) (node (node (node (node (node (lf 548869) (lf 7010429355525432049672) (lf 548869) (lf 548869)) (lf 10846892702916925472774) (lf 101553901283135817486237712) (lf 3309863)) (node (node (lf 1155211) (lf 1071931485487562760) (lf 1155211) (lf 1155211)) (lf 12819226791) (lf 66526963769417) (lf 3260783)) (node (node (lf 1812127763) (lf 6493992586751244533782) (lf 1812127763) (lf 1812127763)) (lf 106115691389105) (lf 15504007331) (lf 1008892084880736284)) (node (node (lf 121506572230805) (lf 882802289893998640) (lf 121506572230805) (lf 121506572230805)) (lf 14027399367) (lf 16040911055) (lf 9150593972437638709312))) (node (node (node (lf 1204363) (lf 6051225685288554807304) (lf 1204363) (lf 1204363)) (lf 58827831894059) (lf 6107619411) (lf 3309887)) (node (node (lf 6346382602072256233604) (lf 8781316788803793485836) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 105564995961004) (lf 999919527894007962) (lf 1008892087766876188)) (node (node (lf 1237015) (lf 999881586957287446) (lf 1237015) (lf 1237015)) (lf 14161600707) (lf 61029808136231) (lf 1008911876090232872)) (node (node (lf 10805829787) (lf 1071964470836396100) (lf 10805829787) (lf 10805829787)) (lf 8634058123378647646346) (lf 1941725) (lf 1008918474234003532))) (node (node (node (lf 10000343173) (lf 738665111585325064) (lf 10000343173) (lf 10000343173)) (lf 26941055131685) (lf 121510330671253) (lf 3178833)) (node (node (lf 1695889) (lf 792710506137124876) (lf 1695889) (lf 1695889)) (lf 12349390998) (lf 123710025195735) (lf 900825487650652224)) (node (node (lf 3825475605) (lf 7453277327278972731424) (lf 3825475605) (lf 3825475605)) (lf 8412634141899923931268) (lf 15436906696) (lf 7896161321232462676012)) (node (lf 6510092321) (lf 8707854109071898132676) (lf 3252619) (lf 9150611998930776129622))) (node (node (node (lf 1237127) (lf 7231952413996934955016) (lf 1237127) (lf 1237127)) (lf 3288719399) (lf 122609976533143) (lf 3277151)) (node (node (lf 3288473609) (lf 747678907909849108) (lf 3288473609) (lf 3288473609)) (lf 12550750362) (lf 123710025113761) (lf 116557293158484)) (node (node (lf 102814874558611) (lf 936838888352776228) (lf 102814874558611) (lf 102814874558611)) (lf 8486466154191170060422) (lf 15906726117) (lf 8265060184905422045248)) (node (lf 11476967587) (lf 7449862223) (lf 3326223) (lf 5460866824533992112136)))) (node (node (node (node (lf 286739) (lf 7674512142180183867400) (lf 286739) (lf 286739)) (lf 15503515811) (lf 123709085573321) (lf 3244331)) (node (node (lf 1155085) (lf 6051198665889813790732) (lf 1155085) (lf 1155085)) (lf 35737416622121) (lf 1794139) (lf 3482023)) (node (node (lf 10403111059) (lf 6494019608349008805910) (lf 10403111059) (lf 10403111059)) (lf 106115624272048) (lf 1876069) (lf 8412490002516081475612)) (node (node (lf 990878240020267148) (lf 936845485422542896) (lf 990878240020267148) (lf 990878240020267148)) (lf 14027399305) (lf 974947) (lf 9150620994035402981440))) (node (node (node (lf 1597587) (lf 6125039683181291503624) (lf 1597587) (lf 1597587)) (lf 102816082665643) (lf 14295916691) (lf 3227973)) (node (node (lf 7527046286980775231620) (lf 6493929530858903093260) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 105564995944592) (lf 15101305045) (lf 117656804573224)) (node (node (lf 963857191810515078) (lf 6494019610548032061466) (lf 963857191810515078) (lf 963857191810515078)) (lf 46734412161093) (lf 15504007335) (lf 954875276826345512)) (node (node (lf 10671579287) (lf 8191291226307494019142) (lf 10671579287) (lf 10671579287)) (lf 44535388921869) (lf 1949886) (lf 963886876006727764))) (node (node (node (lf 11074117765) (lf 7305658325498614562824) (lf 11074117765) (lf 11074117765)) (lf 1351106279510458380) (lf 990909030104334484) (lf 3342673)) (node (node (lf 1302663) (lf 8191264172823892541452) (lf 1302663) (lf 1302663)) (lf 1581241) (lf 15101321375) (lf 1116998269764829248)) (node (node (lf 5973155861) (lf 7305793446681575456800) (lf 5973155861) (lf 5973155861)) (lf 56630151028807) (lf 61030076604459) (lf 9150566939844758159404)) (node (lf 123705863938193) (lf 8707854107422429315212) (lf 3227913) (lf 1008926170815397978))) (node (node (node (lf 2751602697) (lf 7305793433487435923464) (lf 2751602697) (lf 2751602697)) (lf 4228243499) (lf 122060220711062) (lf 3375461)) (node (node (lf 5436219409) (lf 7674737328758622568468) (lf 5436219409) (lf 5436219409)) (lf 1432179870104141854) (lf 1013431976714698912) (lf 117656804786262)) (node (node (lf 8043618172539944263818) (lf 828753596807315494) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 48933166964805) (lf 15906676909) (lf 8265096213702441074752)) (node (lf 15235113123) (lf 16040730831) (lf 3326231) (lf 6493884492663606050824)))) (node (node (node (node (lf 1106053) (lf 6051207670890045292552) (lf 1106053) (lf 1106053)) (lf 22542605918217) (lf 123709085524113) (lf 3178801)) (node (node (lf 81000834017446539126980612) (lf 6789068428839538032652) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 35737416572945) (lf 1558295504352788506) (lf 3449251)) (node (node (lf 1220629) (lf 7305793441184017317910) (lf 1220629) (lf 1220629)) (lf 4765294659) (lf 15906676963) (lf 1008892085954936860)) (node (node (lf 4228128799) (lf 891813887195267128) (lf 4228128799) (lf 4228128799)) (lf 58829979639883) (lf 811059) (lf 8265096218100487585864))) (node (node (node (lf 872488965) (lf 7305631303900850290696) (lf 872488965) (lf 872488965)) (lf 129205167055019) (lf 14698569923) (lf 3260743)) (node (node (lf 385031) (lf 675616915825278988) (lf 385031) (lf 385031)) (lf 1343636) (lf 14832803997) (lf 136348502523944)) (node (node (lf 5972877333) (lf 1071941381092212762) (lf 5972877333) (lf 5972877333)) (lf 97926090784102505085681668) (lf 131407143526599) (lf 1053962166686400552)) (node (node (lf 14966579351) (lf 1071971067906162768) (lf 14966579351) (lf 14966579351)) (lf 130306155323595) (lf 991329) (lf 9150611997831264501844))) (node (node (node (lf 13221798021) (lf 6494019600652427411464) (lf 13221798021) (lf 13221798021)) (lf 130304007577765) (lf 52232775720983) (lf 3473749)) (node (node (lf 1695903) (lf 6124994653782087483412) (lf 1695903) (lf 1695903)) (lf 1531963) (lf 8265145767599913156766) (lf 963880280748900424)) (node (node (lf 5973155849) (lf 1071944679627096096) (lf 5973155849) (lf 5973155849)) (lf 98531217821735768226848774) (lf 131407546245291) (lf 864793390553235514)) (node (lf 1008911880453079196) (lf 5436465223) (lf 3195149) (lf 1117012562409291866))) (node (node (node (lf 900799099506311300) (lf 7453376393276635529224) (lf 900799099506311300) (lf 900799099506311300)) (lf 7449600047) (lf 6510288983) (lf 3408231)) (node (node (lf 14026940557) (lf 999880487445659668) (lf 14026940557) (lf 14026940557)) (lf 1564859) (lf 7181475939) (lf 123154362925152)) (node (node (lf 18143888236565) (lf 891803991590617126) (lf 18143888236565) (lf 18143888236565)) (lf 48933166964745) (lf 62129856929895) (lf 9150539929242110165056)) (node (lf 11611185315) (lf 14966972615) (lf 3326235) (lf 630578720528236552)))) (node (node (node (node (lf 1597573) (lf 7231799291609604079624) (lf 1597573) (lf 1597573)) (lf 31338833158153) (lf 1008921229322158224) (lf 3359035)) (node (node (lf 112710479126669) (lf 7453151215494289850380) (lf 112710479126669) (lf 112710479126669)) (lf 91882494649641645491159056) (lf 999920078253867210) (lf 3383707)) (node (node (lf 10537312389) (lf 7674737329858134196246) (lf 10537312389) (lf 10537312389)) (lf 13624713411) (lf 15906676901) (lf 864785690750451752)) (node (node (lf 6375596059) (lf 8191246189211708604484) (lf 6375596059) (lf 6375596059)) (lf 99740291233317385788735498) (lf 8121147495) (lf 9150593976835685220424))) (node (node (node (lf 2483134469) (lf 6493992579054663139336) (lf 2483134469) (lf 2483134469)) (lf 8633913991695816810634) (lf 1531272257522515988) (lf 3244363)) (node (node (lf 1187979) (lf 720652912099065868) (lf 1187979) (lf 1187979)) (lf 12416508055) (lf 105784551419033653416149022) (lf 1116987273641295879)) (node (node (lf 3825393673) (lf 6494001599448057430048) (lf 3825393673) (lf 3825393673)) (lf 125907840344261) (lf 15504023753) (lf 9150422824656682041388)) (node (lf 2214830097) (lf 114912724033677) (lf 794689) (lf 981902374027870294))) (node (node (node (lf 188423) (lf 7453277314084833198088) (lf 188423) (lf 188423)) (lf 1062944631225090188) (lf 52232641372183) (lf 3391835)) (node (node (lf 2214731789) (lf 675621313871790100) (lf 2214731789) (lf 2214731789)) (lf 1414164371814629402) (lf 6510338129) (lf 963882479503720524)) (node (node (lf 85231410240267290920763402) (lf 7453277329477995986980) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 127008023060679) (lf 1071986469458690250) (lf 9150611983537613340730)) (node (lf 2617548835) (lf 6375989323) (lf 3211535) (lf 9150639026026098540640))) (node (node (node (lf 106507) (lf 909801897425715208) (lf 106507) (lf 106507)) (lf 16040468655) (lf 6510288981) (lf 3506539)) (node (node (lf 11879587985) (lf 720658409657204758) (lf 11879587985) (lf 11879587985)) (lf 35738356228145) (lf 15369789635) (lf 1117021359777448042)) (node (node (lf 1279039888305635348) (lf 891806190613872682) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 48933703852041) (lf 13503516619794991923246) (lf 981890279399964736)) (node (lf 15369347237) (lf 1712209) (lf 3162407) (lf 6051198663690790535176))))) (node (node (node (node (node (lf 155659) (lf 7231790284410349322248) (lf 155659) (lf 155659)) (lf 88859811084653856798556166) (lf 101553901350691461298454544) (lf 3326247)) (node (node (lf 1269899) (lf 5534689831825006821388) (lf 1269899) (lf 1269899)) (lf 16040452263) (lf 6510288969) (lf 3285391)) (node (node (lf 10134659219) (lf 738672808166719510) (lf 10134659219) (lf 10134659219)) (lf 106115691389089) (lf 15772442819) (lf 1116978477548240924)) (node (node (lf 88521223348365) (lf 7674737344151785357360) (lf 88521223348365) (lf 88521223348365)) (lf 13490512009) (lf 16040911023) (lf 1026926275673751616))) (node (node (node (lf 1335435) (lf 6125012661583527231496) (lf 1335435) (lf 1335435)) (lf 90067113590792198824411146) (lf 14430150867) (lf 3350935)) (node (node (lf 7526974222789667537028) (lf 5903633720499123699724) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 97318457409680) (lf 15101305051) (lf 1116978478823964700)) (node (node (lf 5838725143) (lf 720660608680460314) (lf 5838725143) (lf 5838725143)) (lf 15235342531) (lf 13208400242012121219110) (lf 105560632983592)) (node (node (lf 10805829783) (lf 909835982286176326) (lf 10805829783) (lf 10805829783)) (lf 8634058124478159274122) (lf 1933532) (lf 9150593979034708475980))) (node (node (node (lf 11074084997) (lf 8191093033839028895752) (lf 11074084997) (lf 11074084997)) (lf 26941055131661) (lf 120960574963908) (lf 3211601)) (node (node (lf 1302667) (lf 882782498684698636) (lf 1302667) (lf 1302667)) (lf 104465954029718) (lf 15101321435) (lf 963875882433953856)) (node (node (lf 5972959253) (lf 792721501253402656) (lf 5972959253) (lf 5972959253)) (lf 8412670170696942895236) (lf 16644882632) (lf 9150539918246993887276)) (node (lf 87046201075363972919820304) (lf 8117504253868195217548) (lf 3318163) (lf 1035945569556414550))) (node (node (node (lf 1368199) (lf 7305739390291907379208) (lf 1368199) (lf 1368199)) (lf 4228259887) (lf 122060220809414) (lf 3318163)) (node (node (lf 5435957257) (lf 792714904183635988) (lf 5435957257) (lf 5435957257)) (lf 1564735) (lf 123709890896033) (lf 1117009264881107028)) (node (node (lf 120409073885339) (lf 7674638259462424887334) (lf 120409073885339) (lf 120409073885339)) (lf 8486466157489704943750) (lf 15906726093) (lf 918839884616663104)) (node (lf 15235063971) (lf 14027448523) (lf 3211543) (lf 6051162634893771505672)))) (node (node (node (node (lf 548883) (lf 666607517547266056) (lf 548883) (lf 548883)) (lf 1035923583015338118) (lf 123709085556937) (lf 3260715)) (node (node (lf 42334217805837) (lf 6124985642184786214924) (lf 42334217805837) (lf 42334217805837)) (lf 35737416605737) (lf 52232909840411) (lf 3391859)) (node (node (lf 14161207443) (lf 792716003695263766) (lf 14161207443) (lf 14161207443)) (lf 106115624272032) (lf 195719848542276) (lf 864776897878818844)) (node (node (lf 990879889489035404) (lf 999895880608448560) (lf 990879889489035404) (lf 990879889489035404)) (lf 936859236700815496) (lf 974931) (lf 1053947873438023744))) (node (node (node (lf 1597603) (lf 6493974564656153624584) (lf 1597603) (lf 1597603)) (lf 129204361732267) (lf 14698602707) (lf 3162439)) (node (node (lf 253969) (lf 6789077436038792790028) (lf 253969) (lf 253969)) (lf 12416491669) (lf 15101305037) (lf 126453166161960)) (node (node (lf 2214780949) (lf 792718202718519322) (lf 2214780949) (lf 2214780949)) (lf 55531042054213) (lf 16040911047) (lf 963886874261880872)) (node (node (lf 12819095707) (lf 999907975236354118) (lf 12819095707) (lf 12819095707)) (lf 42336231399437) (lf 1818814) (lf 9150548947436481200212))) (node (node (node (lf 13221601413) (lf 7674593206973476683784) (lf 13221601413) (lf 13221601413)) (lf 97318390292645) (lf 120960574849172) (lf 3375445)) (node (node (lf 1433735) (lf 936825694213242892) (lf 1433735) (lf 1433735)) (lf 2039993) (lf 14967070935) (lf 1116998270033264704)) (node (node (lf 3825475593) (lf 882793493800976416) (lf 3825475593) (lf 3825475593)) (lf 98530627489893313900199942) (lf 58830516477995) (lf 1008900882047959084)) (node (lf 123708011454621) (lf 8707854109071898083468) (lf 3293449) (lf 9150593986731289870426))) (node (node (node (lf 4899282953) (lf 7674728314962298044424) (lf 4899282953) (lf 4899282953)) (lf 7449468971) (lf 999917328870719638) (lf 3391845)) (node (node (lf 9731940489) (lf 891794095985967124) (lf 9731940489) (lf 9731940489)) (lf 1432179320012783646) (lf 123709957996704) (lf 117657073221718)) (node (node (lf 8043618171440365453450) (lf 7305793449980110340134) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 40136939708425) (lf 15906480301) (lf 8486457142587358347328)) (node (lf 1017906985415508131) (lf 13893198023) (lf 3195163) (lf 7231754255613330292744)))) (node (node (node (node (lf 1138821) (lf 6124994647185017716744) (lf 1138821) (lf 1138821)) (lf 26940786663433) (lf 8265082710607389065360) (lf 3211569)) (node (node (lf 81000834017453136398098442) (lf 7010429357724455305228) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 62126769446953) (lf 122610245066955) (lf 3187075)) (node (node (lf 5704491029) (lf 7453367393773962166294) (lf 5704491029) (lf 5704491029)) (lf 5033730115) (lf 15369789605) (lf 9150611967044938924060)) (node (node (lf 6375612447) (lf 936849883469054008) (lf 6375612447) (lf 6375612447)) (lf 99739700883462732043010058) (lf 1666396739890462770) (lf 9150539933640156676168))) (node (node (node (lf 2483101701) (lf 720650713075810312) (lf 2483101701) (lf 2483101701)) (lf 129205167022243) (lf 14698569875) (lf 3293511)) (node (node (lf 385055) (lf 6051225687487578062860) (lf 385055) (lf 385055)) (lf 12349374612) (lf 14832738461) (lf 900814492534374444)) (node (node (lf 2214780937) (lf 6125057710773940551712) (lf 2214780937) (lf 2214780937)) (lf 97926681079912863791333380) (lf 131407143526567) (lf 1117012562409111592)) (node (node (lf 14966841503) (lf 1071978764487606360) (lf 14966841503) (lf 14966841503)) (lf 130305886871749) (lf 991297) (lf 9150621005030519259220))) (node (node (node (lf 7231862348606289805445) (lf 7674611221371986198536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 792728653582860428) (lf 48934106488855) (lf 3490133)) (node (node (lf 1695919) (lf 6493929535256949604372) (lf 1695919) (lf 1695919)) (lf 34638576115755) (lf 1843297) (lf 1008916276754251848)) (node (node (lf 1269787) (lf 7674593222366639472676) (lf 1269787) (lf 1269787)) (lf 98531217821735768159698950) (lf 131407411962059) (lf 9150449853951027707962)) (node (lf 1008911880453079184) (lf 6376005711) (lf 3244301) (lf 9150612004428334268512))) (node (node (node (lf 109960357789828) (lf 7674737322161552801800) (lf 109960357789828) (lf 109960357789828)) (lf 11879702699) (lf 5973401673) (lf 3359083)) (node (node (lf 10805715081) (lf 6493974572352735019030) (lf 10805715081) (lf 10805715081)) (lf 1564847) (lf 7181492323) (lf 123154631360608)) (node (node (lf 18143888236557) (lf 936839987864404006) (lf 18143888236557) (lf 18143888236557)) (lf 48933703852101) (lf 110620845065368920025317422) (lf 963875880890449984)) (node (lf 125905692565667) (lf 16040714439) (lf 3440925) (lf 5534689829625983565832)))) (node (node (node (node (lf 1204359) (lf 7305586267904576503816) (lf 1204359) (lf 1204359)) (lf 31339370061833) (lf 1728595) (lf 3391803)) (node (node (lf 112711552868493) (lf 7674512144379207122956) (lf 112711552868493) (lf 112711552868493)) (lf 106114751783085) (lf 999920078253867162) (lf 9060024331)) (node (node (lf 14295474325) (lf 891795195497594902) (lf 14295474325) (lf 14295474325)) (lf 14161584323) (lf 15369543845) (lf 1116987273641295912)) (node (node (lf 4228112407) (lf 909834882774548548) (lf 4228112407) (lf 4228112407)) (lf 129207314784459) (lf 8121147479) (lf 9150539935839179931724))) (node (node (node (lf 4630618117) (lf 7305649318299359805448) (lf 4630618117) (lf 4630618117)) (lf 8633913990596238000266) (lf 1531270608053633044) (lf 3260747)) (node (node (lf 1187975) (lf 738667310608580620) (lf 1187975) (lf 1187975)) (lf 12819161239) (lf 12913153249393756454942) (lf 1116987274916986924)) (node (node (lf 5972877321) (lf 747685504979615776) (lf 5972877321) (lf 5972877321)) (lf 125908377215173) (lf 16711999689) (lf 7822284272944942678060)) (node (lf 4362346525) (lf 130306155323533) (lf 3187075) (lf 9150566962934502342742))) (node (node (node (lf 319495) (lf 7674638242969750470664) (lf 319495) (lf 319495)) (lf 1062946280693858444) (lf 122609976631495) (lf 3440987)) (node (node (lf 3288473613) (lf 693635712381304852) (lf 3288473613) (lf 3288473613)) (lf 105015911211163) (lf 53332689952801) (lf 1117004867103031372)) (node (node (lf 85232590831888008332066826) (lf 792723700276658212) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 127008023044291) (lf 1071986469458690218) (lf 9150639005135377612858)) (node (lf 2885984291) (lf 7449731147) (lf 3244303) (lf 1117015860944175200))) (node (node (node (lf 221195) (lf 936823495189987336) (lf 221195) (lf 221195)) (lf 11745452199) (lf 66526426865737) (lf 3539307)) (node (node (lf 14027071633) (lf 8191075027137100775446) (lf 14027071633) (lf 14027071633)) (lf 35738356228129) (lf 15369789603) (lf 136348502524016)) (node (node (lf 1279038238836817932) (lf 7305739412282139934768) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 114912455614661) (lf 16040943847) (lf 9150566950839874437184)) (node (lf 15369281669) (lf 62127843418185) (lf 3211559) (lf 6124985639985762959368))))))
set_option maxRecDepth 524288 in
private def p18418 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x108c196843a948f180450a4a37883a2a1420c4a3180962a02517ca3106a10a6603e82988b9301f42e4468f80be1a3a512c05f144917f606e85fc93e701a44f949dd87b629922dfc0610b7d1a760738a568d37099c52346998106292234bc08314c51a461f284c28d1b018451b468b87ba2772344c06914dd1a1e0348a748d030f54528467b84d628ba038c05b00e1057603f815c840b017c102409580fa0252114c0810451057e03f815e82c301fc0b0435380c20d4a1a8c06106a10e660418398869f01841a7435780c20d5a1aac06106a9082e02f820a840f017c103420980be0822094c05d02510e5e04183968737020c1cd409780fa025a115c08104550e76041839c80271a44009466b8d2e1a6a314c6970d01188631486208bf318a42fc46638cd6198a32bc66b0cad19de346867a8ce31a3433846698d3a19da313c6270d15199e31386688c9b189c32646658cce1a22315c6870cc917ee34385fa8b871a6431540138b86004a174c2d9033609b41744a1580be2852502c089140928060448a009407022450149d981fe27621d0c08b074102b604280ac8153021405443a381160e8a1d2c08b0749083e033820e848302241204239811208e211dc0890475270e04489c2847f022411f4555811215521b1c06906c501e60318078814f021405340a5810a0292055c085015504b6032812c80eb018c03a49bb810e26ea0b5c08702d505a6043816882df021c0b7436580d20d921b0c06906c127b619189ec8c2f03ec30b4a81830e2a0251dc28914752a1e28380308c271a343094a85877e2742541c2010ad6169a540c0f1010a029c05289c103a529fe2b7825894fb0c04175436780d20d9a312c6670c49190e3138642812301f406f824b007a0242534c06714d129ee07e8279054d29e60d380d8938b078c100460b8c1608aa2f0c089138903be031804700e902ee2f080ba8087010c03180ee94ef011c4f149fd808e27f253ac10107d20362539c10114e30fac06c47a188ba1e82039c021003601ca2e4c5c9012929be1c38074941f01940968019141d01ee024807a94db09f41554a6b8b161012534c531041d299e31785ca94cb016c04185c7149d19d61d484188b2f165c33a4a6386322922512ca25017528561358a1494c3040452e4a5f8c6218ee34c863a94bb022413b80d88bb7016c05d85db0d2e172c03880030d1d296e26e84be874f022c1d34a5980ce09e406c4a5786f2100a52ac0d7054d294e17d82ec949f0f4c02d8319149d294602d8a4f86e60d422efc5df0175293632284049437286c05d45df8bbe173403845e58bca02ea525c243054d29262a6839c8b8b016c2e2469b8bb602ea347ca17040d165e34d868f0b2d291e180829c944b289410446238d0e188a522c2430545287e2f485f08b83004c05d8a1f0b81184633386108c5b1a4431646398c4e18e2521c305055517262e480ba8bbb177405d42278102089a30fc69b0c3d29060318045141d28fe07e82aa947b09e41554a2d81820334516465d8d3619722f1c5e30175194634d8650942703c45094a3b87da0362305c0bb143e182a304c6970c1128e603180fb071a01e251bc1e10a4a082a300c6910c01173634885cc9453017405d8a290251187634e861c8bab1a642ea46158c2a0a6a517c08100be078451782290bfe289e34c860a944b289c300460580be28ba2fec19102ee024e05d80930b93176c34b85d28b8f18e405d85c90bc916fe2fe86050b7e171c2e58637144918ce2ef80ba8b8b02ec2ed85df0b7e17142e58633144b28940384a3581760d442ef8a338d2218ca518c6050cce18da517c1e1040d277618c845d06ad185e02389dc8533024414c85d50d32185a516c04500e528ae04583e701b117a634885e8945317a4513c6910bbd18662e38618944b00141a84a13810a061c50945f38d0e17ca50eca1d0bf9288e34b85fc8bdf1a642f7462f8d2e18ba510c0bb0bde287e34c85dc9437286c2f1416d810e05b2077c0ef00e517ae2f586870c05287634b85ca847b022411e49eb811627aa50dc2051433171c30246798d3619e250bc6050176171c2f1423d850208f250ac1e10409185605d86150d2e176a509c04b014901de03180769423019c14281e3041d283e07b807282e3021c0b84a0d867612cc2234a0b83d6166a0e5c4b7039505f60ac817c94130b442d14695884610f22fbc5f70ca71a54329465b8d3a196a503c02b005a142a04ec4b7013a07340c54a0583da0a0c11d41cb839602740c54a03850208e2500c27f04750f16259856b06820f124ffc46508be044a4fec06301f201ca4e9c32313a527ee04583ef06460e9a4fcc0c501aa074a4fbc63513eb1a1c2f549f386c627c6295859a93df032c068803083cf079c2cd49ed80d20fbc1b049eb87e20e9a4f4c3f901b1279e085843893cb12bc1e549e381ee2786031807293bf041c09141d9895e0f3a0eac1d9018207524eec063071a01d24edc56f0b4d276627283eb0839275e031838b00e9275607e830b0555274e04583ef0741274627385a6939f138c2d349cd81160c744e6437f87d201a41bf831b06c527361d983e70741272e0ff81f9006127262b789c7896e169a2aac555138b0a0c11e49c383d208e2337c69b0cdd27062b789bf895e169a4dec40d082a03624ddc11102d526e6215842d0061) (ReplayFast.packedGroup 6 0x1f3603280630f9a21ac09d881a8f9b019403181530272208a3e3c7c10f8e1f3440187d982721fda3e6c06500c605143e4c12f10351f1e03287c100c6204c3fd813310611f063e0814f026e050c46c47c18f82238409e88d08f8304c40a488f88bd7082c2f581288d8b1b5c0e286c48f7b0ee42d347a580ce019416247a380d2018c433821712fd1e2e06880bf08390b1e033806505e60b1a3adc19514f91d66132868e8e9f16fc103474985c6090238ac31506da0d3a389c1dd0def09cc10346ef88062a2c324462d8c5a18f233fc3f706c519f628085628cc709fc12882a68cc30c741d046218486091c11d88568b3f123c0b0459d83320414094459180ba06842f1458f88621636195859a89db09ac10544d383162ba40848170888f0fcc2ab832b07450f2e2648a6309d2109c23384470a6a0dfa16ec1c909d90a8633b8660839704b416441578b3a167c2c8858f0b1a16d42d985b7054219fc33e86210cc6072c16e87770dda1bbc3e38b6705e612e426384cd099616b43de85870afe124c24880d90f92055c1c987a3013a1c4c0ac82e30eb10b7626483cb16ce2ae417384c90efa129c58782f502ae0b743aa43cb9572298c14482e707961b243c586cb0b0a15fc17c82f501b21e3c3aa82db05ba088c0ab81590e821c3c04d84b10392062a1e5c4c916cd072e37b86f50fb21f043c18b6705e612e426784d309a216b43e685870afe124c24880d90fb6055c1c987a503961c540ac82e30eb50a861e586f70dea1f643e0878316ce0bcc26784d309a216b43e685730b0e15fc06c87db0aa2154c1c982210f4a0a843a78223162a1d6a1e5c3cb0eee1bb437787c716ce0bcc26384cd099616b43de85730b0e15fc06c87c90aa2154c1c982210f460a843a48223162a1d621e5c4c916ce2b7c55c8a63051215cc364878b0d9616142bf82f905ea03643c787550aa2154c1c9839104461d9c3a084af0826027c2b783ca95bf298c2b98ab905e61e2c3be857f15be1e3c1c8855096df019c107802701b12db6213859a96d7011403b4b6989ea143a276c4b109d92d9e17985ae96cb0e7c1e64b6382360ad25b0c4f50cda19a42a84b5f8aea13dc2a84a1d810a02242b681fd04b9246650e8070916714042bf8562916316242d543ad875a22cc1d588b0875b0eb41d7891896b3129c5ac41cf810a021c0e74b5d895a2bea5adc1f3169d2d660458087098e12820e7c4b1039e062a5abc39309212d561c2836296a71084238843c96a316940c545298a52166a5a7c4f50a212d360458087085e133c25248bd899213aa0bcc17911792d2e13f81e9041d2d2613c8b4483db07b42cd4b478102098c2f14b4583c6083a55ec31b15792d0e1ef83190a4a0d5a5a0c52506a92cfe1d183a709562c3a59ec271034618ca26dc4db09c2220259dc4d909812ce607e81a9835203621dbc4af076e169a59bc30b05492cd607e81ab01b12cce1f48418966309dc1278b2f83ca08e2596c02d163626e40914b2780ca2c9a595c3ad07562262594c8a1027e221a593c06908d92c961fb85aa964703fc078889e82bb0664082815c9643022414080d8963f27ec4e985670abd2c7602a80309637140c2cd42a1854215bc04f825a83bf098c0ef824504512c6606b80c5041e006c03a4b0987de2c2258bc2df14050ab616785a2854b0ab406182a4962b0bc41704b13895a169a588c4ad088d2c3e217849e961b04240b44b0b88522832584c32306c52c1e07a80a8960b12a421484488b271944337850f0b2610ea581c42908992c060fe82b495ff109c2254afd867e113a57dc42708912be61a085208cbf13ec2ae46538cbe194c21e4af78b86191a0e6c4ff09fa00c20e4c1cd0392036257ac11f05692bce144858895e30bcc2d64aef87e61622576c05f0c6e28cc50c86330012081a2cbc08501e20362251c4ab0945149e2cb8526809f013c05342ef85b20bba533c35114ce01c253ec26714f92bae280855c81bf037c1d7803f0b912ba6258818e93072b9c4c4837b13052b9e1b7837513092b960d6810d02d126ee2b783cc893312644dd4ae381f2275e02489d695c3147c1a484a908912b7e21784a7098a127256ec0e1007e0ec404a4a998aca2a6256dc16902da044424e4ad981f22b1256bc1a70612075a543c101054d14262848a868a6b14d42cd4ad58966169a569c08503192b465118a14959f13242744325864e0c942cd4acd8776169a565c639069d182e040826d05b2182a50eca1d040d2b2613d830515812b1e1f48362958b0e3403c4ac3884e111a560c10105552afe1fa8366957b0e041b14abb80ca06cc06c4ab9899216ba55bc5810b552ad600c89e0956709f41534a7980ca29e2558c0d303a12abe12a85a6955b03f45514aab81fa1062554c48d02c12a9e13d8a42954b0c241554aa384f60aaa4f4c1b713d12a862708402953f11440964a9d8c4e181a51dc1b300ca28ea54dc321068d27a614489e8953313ec2b04a9781f6278254ac3e906c128de0788a36951f19ac2f285cb0c722a3a549c51704012a460f38200951f01c4002834e951b11740944a4d8cd62932545c5cd00e12a265118204950b28641024a81862a0d4253ac9d103ad29be28f834694cb042c2cd432186420c7c2cd4a63899216aa52bc04513c1294613282110533037c01e824b053103be1c380ee9493)) (q (ReplayFast.packedGroup 6 0x219c40d886b06da219420e83b913a204ec418434d80820da406880bf00d2019420e834d132a04fc488434d80820da4032836f06ea26441dc89d112950106034834d00820dd41b98996808326541be8992807b00d425c8369007a13ac1b4878b09722c9c02083b708ee12e4593806500c620dc43f882309be117437443b780ca0dcc1ba8953026e248a020c3690f1612e45938069008211dc4ab89aa808312e4593806900ca018c41a887909b6207c22a86e8807b169c06880cf019a02fc18581d709d22aac2b782a8806b0da40678473080200f4020837306de0dd41db8035088a265c4ea84f0888b0da41b9836f06ea0edc06880cf017e20cc20c43b7888a268c27189a0806b00f40208473006a10021a3c1e10d1d00d61a3837506de0da406880cf017e019c03280590042169c1dc89a3123625c457384e5101a0394132894f0832267c0c983a90ade159c1df83db0476231c01a897a868f0dd41b7837306d2019c0328059004600544bb89a1132e248c4c685a7055e039410b851b12fe25941a287db006e0ea42b783c3119e092c3f980dc808311cc200803d00d20194020834706fa04fc48e4347900a01a41b480cf00ca01640118015132a247c4d5837901ce266c22282af09e2258c01b83470b4e146c4ea83450fb626241d483b70ade0f0c13289a711960f4c310409584d61812020c03d00ca01a404a891f080211cc02084e5127d0ee606880bf11d9025601e837b080211cc02084e500d202541dc894c9067276c15343b980d2019409b8914806b00d446d4095817e0da40688419080211cc01e804109c62b32020c36901a202fc03489af06f60df44ce89ad077223ca01ec40108e60da4034806300820d3404a8879100a21dc1bb886d00c601a4157883f088a019440f8877019e0164011801509e20d1c2d3851b13aa0d143ed885b07520edc1e1856f01da099443a87f107a600f4310c24b0fe6172204ac34d00c60da4067806700ca016401180150c42208c428887f06d621c422282af108a077427883470b4e146c4ea83450fb621841d483c30ade03b413282110fea00f412580950fe7049c35c4621869a018c1b4806506e20db4410886f08ae111403180cf0046005401084f1068e169c28d89d5068a1f6c42f83c30ade159c35c86210fe511160118015088a1f362578342869b01a4031886710d60dc4434404188e6100443984e50f9a010405f836901a21062020c40108e621cc440804081bb09940ee824b012b172404a834d0bae18041034041855e0ea427284e306d2033c05f806900ca018c02c8021106621e44118837108a21c40c980410b4e20342b78567077e21f4153823b0fea0f6c430884901ba1bb42e4483389ca01a403280631066207c09d883490670194031836d103a04ec419475984221d62424c06700c609941318848910311cc1dd8401139e21ca376c247049620ea363c6ed0d8e0a4c35c487b90c220bc09d881890e70da40348063110621ec1b8836d110221cc47c83b9804600541dc8445068523e6031806910f6220c1b6887306e222041b488f581a202fc479c5a711db0eec20c48db848e1722408c0cf017e0aaa406c0d1017e0ed420c480b883215ac2a44347804600541a346f18ad6271a1a3c347068615ac378440188021bd615686f50df1074e06680bf00d2074c0eb8173030e0bec52888ca900b01a4033897511f225ca3ffc96306fa258237ac5b30de91fe6476837d11dd11ce031806908e6202403288db027e23ba239c47306d21fe43c587fd86ea0dcc47947f988e60dd41b988f511e6019427288dd026e238a239c2ad100a018c408840100c6200c521837106da203440387ff08e6122c37c447380c60da402c8023002a13145ae8adf139a29bc4bf83430ff6202c3fe83a9077a2a2c04183db0fca11cc3fc4a4380c6203a402c06310220da44028477101d201603180650fee2b7c3fd813b101d1ffe03180670ffe033c05f827104ca2014521880095bf139453ec80f06e220322fec3690f15100626b840088e700f42fe446b8b3211aa200c36901a202fc239841d08011bc600f8015138e048a200c40100c6121c43f46b58a92151c27c852088e716d4239837515be29f42008369055a034405f8067083a25dc1578965042a1ad214cc06712ee099410a80651246033405f813712a6074c0eb8173030e0bec14c88ce88e70ab45b8848508f611cc37387db0de12dc6200836901a202fc034841d13552b7e200836901a202fc0348adf083a23b2587c4b315f52b7e200836906ea1e2c4794a7d88020da4243878b132d252e4898137129529be011801514dd100620082ad14f92a2e066801f138e05aa53ec5b50dfd299e008800314cd1f1e03280630f8d25fe01180150a360d1a4b3c56d0b4d255e034806506e6247c49fc13712a1240636382970dd923e6034806700c60dc41be884c909f019c031884f12ae086c4b348e184220854430488580d2018c442852510f11b4623b87db0da123663fe81351029235640c81351001215e033806500c621444858137127d20e6033806500c620e440b814b11a920e60338063027e04d43ff46d780ce01940318839027e240223bc4770dd2121c369447788ea11dc36b47db80d20194213846a8da31b44240847d0dad1b4637184870da11f363e6806500c620dc40981411061) (ReplayFast.packedGroup 6 0x1f3c21187b28fb713dc2ba85528f9b021c56947bf89fe07ba3dec1d703151e8e0c4818d01e2075a363c6c70799059e0b3878a8f030bd43c082c8863b0c741d1416385c20b8c1a6816302ca072a3c5c2f505c51e1617a82e08f0714142cd4781869a0b823acc2e505c60a0411d442188421efa3a7c5b50b6e1e022c9c3310b2510ee198874f0caa10ea3a7c67116d11c3602680ac8b1b0ca42c6470b883e10f2195c32b0a151c2617a85ae8d8f0e9c1f383ce8d731ae436345b98b7216ec2db85bd0fbd16e62dc85b50b661e0a2dcc7930b721e1237cc02b02e11bde2db878e8823104406c46ed80461bb2377c43100611bb606883a68dd70bd42d846e98cae19ca373c3f30506090401783a68dc7279c2cd46e18866166a36ec0ed14991b1e3d985b70ed91ae62de85b50ee91ab60f4827f04811a8607386ee89a712c4269469b80aa2b82305c19b0c150b4e1f082d28d3303dc03c469780be2cf2348c3d716750bbe13682ee8d1b039c4ee468b81fa2b5a2cfc19d0b3d197e2558b648c430f8c5a0460582022cca2fec27b1671171e074869a8b870f7c34c45c187b61a5a28dc1a30d2113b6137868c89cf0184345439787a60e5a0b5c1b102d5138e13e89d489b703e434444998aca197a19ac52d066912160d8849888f71564502447784fe270a23ac525082d11ce2398841042e2572239c211042a2172222c0f50155105e533874e84270774109820482f307842764127824e05e44934401895a11220a6c14d0fed0f0e384870d06621c2a1dfc1e504010ef60d88b0c877314140184397862e0eac1cb43b78a5e19fa1a6c1e914010cd62cc832f941609e410740e1901e04f446e403f86ee0ec401f80e107aa0c5419787150c6228cc2e18649066a11f4201432f86ee0ec401f80e108e211d419a8af708050cb603f810503321702183c47108ea11e43d942d380fe0184229819d0b8e1c52049c07900ee031400e83608077149437b403580ca0da401a82d30076024c1ba837312461e2c032803b05a600d4049837506e6248c183892509ca050e0a188fc860f0da4032809306ea0dbc48d834d097213ac1b4809306ea01941b9892306de246c1dc89d081270194031811506d2208c1b8836d104220741dc83bd0125089e25b818e83a7108c21d417b83ba1d620b5c49b02d505d61138611168d049e0bd8175117500ee01a81310075024e1db83690046005404987db068500ee01a81350075024e58782ad077e11ec23f86f88077018c20b82d3006a04541b480cd017e04bc41b803b10e20dac43f809303ae074427384e5089e2c9c441845d0dc20cb419786dd0de21baa049c78b03a6274201dc063006a04bc41b8417019a02fc01d81d7060e019c03282c8807700d420b8063025e20dc033806500760c1c164403b86d20d341698063006a045420b812f106e100443f83d500ce214406780cd017e0164011801503a205cc2d389d512fe146c4308afb068a099407689c907520f0c36387f5024e01f401d809288030ee44e883b901a202fc2004417806a018c20b8131026a21aa20bc2d300ca018c40d8375122510063de8416877b0d342d342d3806a0ef4098806900ca052c48f41d385a6074a1dfc6e3090a1b9a1dec03500c601a4032881f026a21e21a6c023002a12b43e642998b3211320e9c0d1017e202a06fc137111503760ee820480832d7420e403d82ae168201ac03506d2008c00f8015080212bc25884ad06860104091803c8083007c00a812300d2018c020880906f623a2020c37506da201a01ec06900c6203c477836f11d500d601a84b9164e019c0328063007a0374020834d01be074c1f0829910c221fc411885101da099422e86a1055e16444228a1903ba0844102429989722c9c1b484e908ed074e034806309722c9c032887710f2207c26c845509d21ba206fc04109722c9c034806501be20140e9837d123a261c22a847283a701a440284b900ca262448f82af0ffe13a40e9893e81bf010425c837506e62634157896509d20a6206ec03d006a0da406880bf00ca01641df84450bfa037c1b7837509b6138c46e890f1236039410b83b9055e2744483841911fa00dc1d483bd032e037445a44e3806a037c1b4803d077e0dbc1ba84db08ba0da425c8b2711ea11cc57344db80ce23d44b840df877e0da4034806701be25d41bd88f512dd037e1df85fd06d201a403280df123e0dec48a83b913a2054447d40df807a0efc1b4806901be23d44c140df806a06841df85fd06d2034406780bf00d201640108265027e04dc4a889d10772266c51b880d083226ec46589a70ace0f7411d80df048e25f2222c3bf00d200f401a84b9164e019c0328445132a244c4b6898108ba11ce10b86ac888b01a401a84b9164e019c0328375122225ac3d184550d590efe01e803509722c9c1b480d1019e02fc034806500c60054010847310c221e4411845d0832169c2b78567077e1ae411d84450fe911ce01a803d09722c9c1b480d1019e02fc034806500c60054010841908e6216c40f84550b4e15bc2b383bf0d7208ec22287f088e702fc1b480d1083212e4031845306da23d442c8063164e033c00a80210b4e15bc2b383bf0d7208ec3f7844595061bb21dbc36908ed0d36034834d0ffa1fe21a6c06900c629f4404403d86d2034405f806900ca018c01e8041069a))) (q (q (ReplayFast.packedGroup 6 0x1ea1a3c081068d23461088217111a1f943acc64b0c2e227a325c2730a4a0f8c076858b0cc21f9453b88a111161d2c1b886490c9628cc332835106aa15dc18983190016114c2a5889d11460fc40b583a28d370da403b466181da09cc10b861586e611d218ec3b3063906de1ed83d5113a227c04581b6844f099402f868f0bc618540ed81e10cca090c4488577162e280c2a5875883730004004891882d706e40c98191110e2224113816a89bb0f5433086830c5228cc3228351118a0c4c00883150752137444c466184d2162c1ea857a89bb09a42c583d50cc21fcc24d84970a96222434d819b0332223444b8887057e223c29282110aee2a74103400b801609a42c580ed07aa01842f28a4d0c9a189c203857907520c6444e83130a961fcc26e88a29193253c1b48ae311320e1c1c6889b1192149418a8a2f09d922a613a83d906c20d8c22884650a46228c45081a30af61a4431586848d6b149418a83e306ad16762ce8a1f02b9122e29e856d0d69121e1c083b68137026c0c744818902122c24347c985620acc028812288bf117c5054249827e052c0a888d0848f091c12482451159091e454824712090ebe3e488f1075e227a3e4c3b1075622723e0c7dd08fa1ee2133c2670bbd1d2e1ea84e106e2101a392c01d06c51c1602a83488e07191c31d83988ca70eac3a5449196962d2412e400f801e0d3a0e0c4230ca612420a2c145038a070438141458e4a06fc38241338f821f240a287fb0266204a4a7c0f900f122e608f84b50f990f362b583cc82ef088c04580850112021c04788c111720e4c0ac86c0824f049c0bb43cd89660d041e647eb895a2bf2365c5b70b661b2a352c2cd05e60b0a150c3930542124233ec08b011219f2351c6a30b7a1a923f3c7eb129e1f9c12287ec929f091c124883c90771b3c2dd87008fd71fac41d824b10a90a662598341053221c24a6c08901162a6227fc25d01e6029a0fbc4ff03ee21c24a5c4cf0b5524fe29d835d0a91249e2b485010abd08ce1198237040124962bf855e88df1294572846e923b0ca424b83a68947299401843bd89460ef424e40ad809602b248dc6e1006120c61fc8830922b15fc2d5491387f20fc457548ff833206440ce88fe8c5b169412d4337862e0e643168336922309441524425884a2d5a104c271041111d61f18474882310442c4490b85060902471c4b3089d237e27480ff09d505de45088df02ee238a1b6c899111e226c1f181dd062a0db4437490786da0c540f083e310dd23f610b890a91f323e40a88137121d23e647e881890ef23e40a8887691fb04ec43048f9908a04ec40a48f59416083a0f6c1ed047119861f886608fef04ec3fb48f383d229a2477c1ed140523b6296859a8cc7198c2d347d986320f6c1a8431d87ce0c720a2c14503721f043ec87c891930f641f188c8825f04bc09c8894853b098c14e48eb818627820a4c10d029123a61f7832306cd237600580110d1d236e1b88aa090f3159443c48cf87ca15f2465c4a7098e127a3a5c3d308091d163a2874a846b0b34159422d846a08b40b148c78ade0a92462c0ed14d5177e02d85de8d53022404282570d51230e2998abc917f0f8438a48bb87aa115c38a41b781f6018c0db8a70910703dc2784881811209fc06c487f87b60c641a7416b821a05aa43ec1a1151921e627d855e90ef04dc483487581ca01c2439c3e303ba21ba419c0d1019e15a42c442ef83360bba051c0a310651b9e2ad86e690e315ac57c465f8ace197a302c3850c090f2e25683ca879300bc59643c7879216941e3486f8a4a28bc01d486d837e05f22fbc5870b590d0e029834282fb108c08b843d0bee05f2418c27d1669200e12f825d053e09023dec087010a1ef21e6c08501160f322f4c15d08ba17c42f4859c8dab11e424586d4834b06940b847c98f8220c43e4880286730ce4215844c85cb021c04482e48df31be411c47bd817a031c3de486990d225e4462824912bd21a643482450496230a434c8bf048e256a411c04900ed05260d6812c81c303840a481331045203e0d781708287050c471880f026e23720a1c8690286208a434c12f026220da433c281048121962a6822890bb0ca41d04849858a0b040d9812c8feb166c37087f490130a141074421901210843d84841858a20d6087859a903704640184795850e083a243c48309121e52240c481090e1eca3b5c76b103520ce25b89ba9043078430544d38392036404d84d2903f12c42d3481b90361dd23b5c4830ed5207621a83a28ed711e43b547cb8f7611c43e5481b88e21de23a2c48308f21d123a5c74708e21d2a35bc0350d6d1bde2d986f6901b13a427884cb0391168634985a08e8316dc2d987408e131324384480b8d9a16ec37f4809884610943d7440b8826102c06c45038b360ee628183b8900f10c458d4805859a0ac20bac26302e91ffe05d862b09791ff625a8ac28ff304c4487455189ea154a208c3f90b5d1026204841085430a842a846e9805e10e221fc43f0dd22da23cbc5710b4d144e1908344864b0c941b341d38662074c3748512890f121c3cb47f58862272a3efc4310b351e0608e847b83fe0ad20b1c2f50f021e1438485ad02c611ec3ef47f387e20e8a3f8c5730b5506260c4818d01e202a23f7c01b005e0d0a3efc4610b351e7627c859a890311f4240879c8f9f) (ReplayFast.packedGroup 6 0x22544ea8b3704ee090c49388910cf6241c2a68899063a2272007c00f0346065c44b888b036a2ab2007c37301ce0f8c030826f010202ec33585e513ea172c31c82d105e214944478b49111a00dc038836d110e1174007887c85e3020413783e305a2018407385e31432179431c83730b8a0d54443836d09da223a168c06101ce178c50c85e50c720dcc291868106aa0044443820b111e0af415941b586120c14445814f112906ce13c82a705560f541f88153113a293c31b866503662244137854d0af906ce13c824307e222745278631144e06cc31c85d106e6039c12781e904a222344898803006e0bc4038889711b609d4443819f0d1906ce5a5820f1122076c0d3c26f10c9054e07380eb0a46054c3f28373034e223c13c8b4916962dbc10782ab054e223444883f907e2076c1218037114a2274248826f0a9a15b411485430c1a0b442e68895043a01c20d3c1530fca148c1ea80e700c203ac29288a507f209f42c485a90a96225c06f8a5d01b2224404381e10c16222206fc065110e04f444a84e301bd054e07580731116256c024889d07e229644ab888f04fa149445240eb81d6222c0a988970366258c443415381d6222c4b18887036a054c45140eb80e6069a073c0e701d613024bbc073111522fe55e88989177093c54348a984820e9c16a8aa88e2b03a407284c1911601cc3f2445381da221a169c533041d06c609b8886834f069c3f241ad836216ba076c07301d9054e45081a70fca01cc445813b02a6221c44a88bb1142069c3f28073111604ec44381ad1112030413882d2871b114c45f84c10c5618d2169c1510fca275c44c8079070e0e3444d889f01d60b4a0d3c8a1165205440d3888a86ab11741aa42ef85de224234cc24f054d186e4f087e48bd70fdc1b3440587e2228a1b6cb4911b622321afc0fd14f106de039888b06960e2c450836d036e04ec44341b780e6222c15e80f782a62252039c0f706be226c20281b7114a01cc44984e304fa2acc15582c10a621244109ca090ada150a039c8a100e60f841ea88a3113e0e344ec407381ee275c44c8073111e101445286270c361c5431b8a19042506de20288a5051206dc30d85eb111e03dc4eb88a111321c5431b8a190d32224c13282128d330a2455245eb93c6006c142820f0a6614c444d840511490d7e1c3869884270d7c0ee82050426084444a84e311250d7e53b888c81db258c445400d914a162c1ec80ed0a46098406b845106ba0d7c443805d033e001c447827f11222d1c332857a800f067c02e80070c6628a4300800d0415001e00380090bd50d7e1af88a88dbb162c36e497580ea1f924b9cb290fc925c6443896f857e225a4b6c465114525ae1c2889e92cb152c1204963827622824a7c047111a08444a7889292c30e1c03c495d870e14cc58c836292b7005c04580bd113a01d41c6889f070e012444d495780c603e406c412f85720afc0978886923b0dd4450491991120b540b4426d810209b431948f384ca09ac4498a611121236e10e8215112a22ee15e888e8e97087c19a88928d370c8458e468382aa2282024c04901d601841e980830d36224c31386830c9218cc0ca8197112e228c45d874b114122ee2c585a911491a6e34d88a315c62cac44c80f901d60f4c4f088a10032236c3248a3310fe22ec2288887036a04b234dcae3165603ac1e984df0806192451984dd10fd1a0e519887f08a21a0c0c98191110e052444446838c4e018404183d301d619ac32280eb07a6228446d8b2b0c530e2c411462784c2098c13282691122223c47988a480930dac44c80490d35099e10881dd04ca0f5403080ed018a0fe41f988a3113a020c133888b032e137c33586450c4e0dac4eb88988c4f0f5420189d71655099e1b886270c5103761b8889301da086c01b80710b96288c133888f04ca0372133c371112603b410d803700e2174432685cf0c32172c31783d10d06148c3f988a507f20fcc451889d010621fc228845d110e052415f8889112e066c13347f39126086c07682690b162d2c14d824511211a0e1e880ed149e22741f988a50b16002e0058406836f0f840db88a28c4f2a1431b4073880a229407b82870a6201cc10744058ae6189c4438683080a224a341cae311320f8c30d88a10e2a18dc50c89fd111a1a0c13c89d502822252341c88f04e614940ee820a880b03dc4f080f713ae226430d83e300c60074023888d0d06223c03c88a106d20e3438a889f0c6228cc2c580ed144e1924202840707520ebc26c88a303560fc43f988810a96077c448468384221ad4292863714321c4a313c0f70c4e2b1444f4627914a03dc4eb8899062a189c0d3861b07c60dc41a786350c6e18ac50c8683112627f44f188a1111a005c47880d7147e0c241858897112a09d4109888f066a166c23088a303461a42478c06314b2297444788c911211a0e45283e30c3603dc4eb8899062a0dc41a78a330c92069c2c580ed080e135c57881d68c5321fc30dc4510c36221c313c1a7141d186e22b88a089bb114c45044bb81ce01c21b8c37111410a76325888f01da18a432286270c361a0c519866507c601841b984070016148c5a58b4511220a145a38897033e221c14e82bd11290a7610f82fd0539002e1b983e30d02293c1aa800b113a12ec26e88a287070fc448e407b86320c5c44d88990706)) (q (ReplayFast.packedGroup 6 0x4043cc840d0d1503a6073889f00e6222c0748ad911250e5e10c8ac91129070e1e8806f112e04bc447810d1112004c0e1819d0322228c44583f907ea0fac03988a51136227c3f2852506e2105c177c2190c89070e1e880c500de225c097888f00be0434444807f0026006405d85e30c6617942f98a191466190c0e188a505de0fbc1f3889b113e149411d8011062a00ec44c88d111262b8c15581b50fc908ee1e880c506a21a0411d42ef821a222403f801307a204bc447805f017617cc2f28643038622943198a33018a040c00c802b113a082c12082d50b3e228c1fa83eb1136227c2928319149e0d4411dc7e506d201d2105c89d114a0f4403f801300be179432186331466178c332854b0932082c24788a307ea0fac44d889f0a4a0c642bb835107fe0e62105c3d1005a00641ce839b06320c5c1d4889b11320e041a241c387a2040c01583f707f20fcc44d88a3113a123c2cf8319047501be097888f00be0434444807f0026040c01582e7033601bc058820b0be60bbc1e883f707f20fcc2f2889b11462274321848f0b3e0c6416c81c307390bbe037810f0a5200b403780b1021a2224097888f021e0984105862305ce00ac1cb874905dd0e5e02f854b0b3615641cb4409874e0e8c255849e872f2084448426184c2228c1f083dd1136227417fc5eb1006166a130c233113609841ed889c846711942f5420b80de02c40868889033604bc447805f00fe043c009802d017608cc451820b07aa0f4c44d889d08ca14d4474420b805a043c037810d1112066c03f8013025e223c02f80b10176009400f80eb07a2036411988a30c060b9c015889f14e603ec44987e5042e082c44d83db113a098429180951122156c3a442618b12155c2cd423387ae0f8444d820b8a6a25ac33f40b1803e009407580db01ce03641f6889e80df0434444819b05ce04bc44780130206007c012802b01d6229403780db01ce036444f83e907d60f9c44d88a3113a149424780b10d0a18fc46785c10387152c3a488908163039c44f83eb11460f9c44e848f016217cc315815f097e05cc26b81c313f2222a037c8a5021a22240cd812f111e017c03f801304c20ba405d86330c5628cc10584510466226c29286b50c420d5c44c836900221a3c411806f0fc908ce228810d1112066c016801f004a03ac23288a31142146c348848d091e227c44e8ac70812274a105c10d111201fc009819b025e223c02f82e90bca190c2f18665143200b410588a30466149444d88e906ca183444e8381113e123c1cb889884670b9c097888f021a004c01588cf0a961d240bc889084170ba40168abf113604bc447852500be0434444807f0026066c2f18a1905ce043c00c802b02f2082c512859b112207744688749111a224c27d823316610ba608683e507c60f7c451889b113a27fc4744261914a0434444819b05ce04bc447805f00fe043c0098103005a00ac2cd85010e9222440f082d904c208ac2a6889d05d202ec2f98161091a27ac2d842e9821a00b400f802501d60f441f283d907c60e8c451889f113610244ff8a9484c301fc00981030c1e289c2f985dd02c20f8c1ef848d113627ec44e412f821a222403f810f00260afc15e859b112e22540cd85371136018409780b90a02229413086ad07c6224416c85390bc6189417482fb05fa0bfc4498a3f111514e635688910032007c01280eb01b6039c06c89e1113e0f9c3f2889d0e9615343904537821e166c0158539041d130629c859a84770e7416a8964825f00ac1074013802608ec4528275112e0afc15c8887112a04bc09e84c089bf04a44fb887e84c3043415f82e28477004c130802b14d102e629b859a816f16a44514013911e09c444b8265112603ac01282610026255c3f2801f0bfa02d644580b382a22282009c88f04e622941f9889d07ee226c18c83f91146007c43a889f04d62244132889304e2225c05c80b7016a02cc13081030056160411d8241049e0b5416f888d11120774247859f0be217d40098667006e12fc3f284df12ed21d613988a501d60fb447948658c56130a401c3f30aae2cfa3ffc1a30576225a25ec36909b20f5c073864d0cce100c1d489d3091a12f43cdc1a10346221c44b869d82aa191615d889488ab03ac09642d180b613641eb80e70cd6191434e82d107520c8c1f789d3091a1ffc228836708aa14ac21b859a88ab016c26c80e701d61ffc22a86a1825a221a22fc64708be228c0f588a109b222940f48891005e006c350836311860da444c8703163e10bc505470387b20ff444e83af05a2153418b87028d43229444880c507de0d6c44e85630a9a25d426c837d14c61e6a323c02f06ce23a42f5836507a20fd444e88a51146191c44781e9112215341c3838111421f9444c8b2b09b20c5c381869c8c8f0fd445183d106d20e1c1c088a10fca226459584d9062e00e434e86a10c8e085431d888d073207942a688908c1b0e1454a460b84fa036415583f916cd13161ec82750c650b8644b81a3032a228c44580fd112e067c443819b111204340ca888b01d60c2c09681d705c213140b8438d82a2222a1b6c27711750d5610b8874863b137c0cb889b07aa0e3445042d181ce0ff444e83af07a6100a080c0730fca0404075888f05a2086410a8895111a2cdc18582f184aa29d2168c573111e148c03987e502aa) (ReplayFast.packedGroup 6 0x2d20b0c8a1025e224c56287e5071a01061f680eb00e603fc3f28041042e04cc4474041914203fc38a83ed0336010444885cb0c122b44447828702c1010603987e501fe0fb400980eb038601c45948033007200dc0968899111a0e2428f80411535070e1bd83751132226c2978abc833701cc3f280ff07da02241418a79165105ee34187e482c303ac033853111022d142c48891111a152c0ef4133850e14c45b7412f95b21f944508155112a138c1c6410d883212bc20e4103857e2b0452988968203004c0758a9e81df05c444440ed942e05e2072caed11ba0d5a05dca4f113902be184813280df0fa444f406d800601c202fc21706aa000e00182048027004c00fc88701da25ca009c013020600b4086810f111201fc037801f00da229413e828905060a1c44988971122223c38a82d900be02bc05d889b0466228c17f889d0b3e0f7451040bb80de01b44528287111e02ec14188910032030c13e889301ca2852074c1d71115039610b861a817701bc03688a5050e223c02f810d11120a2444b828311220b640f0827d11261c5400f80d700fe004c081802d0bfe180451385ef0c6608ac0b083db0a9602ea057c06d114a043c294406d80de02bc449827704f2224444780e50bfe01b4291817880db03942ff806f015e224c13c888f00be043444482771122078400f807f00260ba42ee80e9113600ec464806d0fc903a603780af112609e4447805f003e0434444807f0026039417485dd01ce227c06b802d16a90396086888900de02bc449827b112e09dc44882d904f2223c0f0801f01ae004c081802d144e17bc11581610a96153405dc48d074e2272057c06f01ae043c01680af111e02ec44d84c102560d9a05dc10d111201bc057888f050a225c13f889105b2007c38a807f002603943f2805b07c602ec31182bd112a0bf417540e580de030c55a40af80de030c00c80af042e23443f28689113502be38a801f00de035c086888900fe00b405788a307ca03943f280e9113603bc291838706c503be074889b0e2a030c0bd80ef111903a638a852502f61d6444640e5803e0434444807f0026039400f810d111201fc009806f01ae043c01680b106d227ca058c5db0bbe148c01c88be815f00b405783d907c6227c11d889a815f017c38a801f00de0434444807f021e004c01680190bc6186450c80af112e02c43f280731116171c2c58a97113d02c600f810d111201fc009806f01ae00b405880e59136149451240b188ca0d9c1b0852306d2176a057c0d7050222440f0803b0162226a00fc06f01ae030c0868889021e004c016801f004a02bc0ce81910336228c445889713d201cc2fe8285114a1f94449888f042e02c444d807b923a11d2037c10d1112043c016807b01d2226c037819d114602c623281c280df009400f80eb00f60364080888b16460394452835f1126162c1ec80b101b601bc44b812f111e0434444807f0416089a080c0e911360394452802d02020f941ec88a3113e08ee232860c8203043444481910416040444e80e5114a02c4012801f01d601ec06c80db025e223c02f807f0026040c016802b0176178c2f98665068e15f4448854b1151082e074889b0202227403d810d111201fc009802d0a4623a41b189ff06d22af41c283871142228c44c889f05a21f92074c0e5114a02c4012801f01d601ec06c80db025e223c0868889002614941f180e88203039445280b1004a007c075807b01b2036c097888f021a222400983df0202226c29280e98416222c0c880e88417036c0398b2306e211d43f2410180f6043c0168101038727c41b3410181ca22941ef8025003e03ac03d80d901b604bc447805f021a222403f801308a227fc451819d091e219405d40e980fe2892072c0b1004a007c075807b01b2036c0378897025e223c02f810d111201fc0878013020600b401585a90b36228c0ce80e5113a0f7424780bb0bca17cc31586430b3e130c16a845101d2090444883470a461622074c54b0a020e742f58319113502c6012801f00f601bc44b812f111e043c01680b1113627cc1c387e51142085c44985fd071902c601280eb00f601bc44b812f111e02c445288d11126255c07440b1805a0434087807b004a007c07580d9025e223c294826101b601bc44b805f111201fc009859b0b52228c0ce85e50c8602c444e80e58aae1022058c319091e0e742a5858880f701bc44b812f111e017c086888900fe004c01280c507a202c40e180e500f6226c10588a514760fe41f98101113d082e44888d111262324074407b81ca04bc44780b1038622441e880c500de225c02f810d111201fc00983f507de0fdc451889d114a067424785e50c86170c03d80e985de1f92072c12f111e02c40e18891021a222408780e511360fd41f783f71146129444e88a5033a123c2a6820b0e690396072889f025e223c05881c311220f4402f810d111201fc00980e9114a0fe41f98101914622740ce848f017618ac52d40e983c20f4408688890026006401d85250c0e0d1c31c819d0476228c18c83f11139039605881c311220f44062806f112e04bc447810d1112004c01283e914760fac44d88a5114614940ce8346816301bc44b812f111e0434444810f01ce02c444f88a507d20fac1f3889b1146129444e8525091e03a43f280e501c6224c44588a106ea)))) (q (q (q (ReplayFast.packedGroup 6 0x293c31b8a19017605e444740bb8176088444d805700921f9444f8073113a293c318863b001e03ac19a813314b2158c58a88a5010e09bc2a685c111121a340ad86c0817701cc44e889b113e02ec068ca3d111d02ee110805700921f945278637143218c451381e104d60254346821914da225445282e1034e09ec52240739136227c1ea80490fca0dcc073800f00ae016c075808b14b2223c05d8191112209ac20b8219055629b444a827b114a225c17080728177003c075808b14b2223c44d80490fca02ec452827d01be036205dc3d500921f94073805b04e603e410a8219111a225418583051116225c0ca803b112201ce136860109d900ee13b8698801f226c06b803b055629541e8805700921f94074888f0206222c07180d1113e003c45283f907e602ec451889d1466020c34b814f112e0c1444a400f80921f9413980f9042a08644468895049e0c1444882e1001e1a3403940d180921f94081888b01c60f4406b80d10196016c00980eb008229cc1f38875114a228c44e8197010618cc5198b4309ce1144350410385f6035c06880cb00921f94075830b0612225444b821904e2082430186070c4618e405d88a501f2227c53988a303460bb207cc0490fca039c30a40bb80921f9402083f30176227a074ca550b4a124429888a500ae01243f280e9113e06cc2d540e987a2035c06880cb01d629cc1f388a301f2227201dc0d700760a9c06b80490fca169c12a888d042a0874447889513aa06c201dc057113601243f280e9113e00ec55983f3113a293c31c85d10206024a01dc3d1113601243f2805701d2227c07383730b7e299c452803b111e04dc44e83f11146003c3318890826f0f4444d805700921f94074889f06e6039c53385bf114a00ec447839103660fea074c05707a2035c06880cb01d6010453983e7114a0a9c45180e91139040e01b8aaf111903a612180f9111e03a4446836d1122153433d40f986322b0402487e509ba0d5c31a86230206221c09b813d01f1040e1778103057e09d444b40e984861c4c0ee85ff144e069c2d382511121024e1b984ba80df024c44b405780de223c291805714da2294292889b01d22c240b5889f0c0a0dfc1f482a5021a26ea0b5c05702d6064613b82aa82d7015c53688a500de223c292889b0a4603a4584889d00921f94448816b11322af406b82aa82d715341fe83df00720de41d783370a1a1512074c36900de223c02b8a6d114a09cc0758069070a0e0444f889902d629740748891114602040c840e981d601a452e889100921f94450852301d2082c47440e9913e03ac38184d709c203a20b5c3f507de228c44e80830321015e02b8ab3054e09ec2d6415382a203e644a830b1115015e037888f0a4601243f2805b01d60a7c0b5889f01ce03e40a9889b00d20e0444c803900ae2244040826b03c2064445183f501b2021c014808b11120d9c44e846507a60c5c196888683230e0444c88a106d201243f2879b05a1015e1c080690092004c075824f14ba015c1ac835b0c8e27ba0a9c06f111e0a7c0b5889f02a601240c887e481f301bc447829f02d6227c02487e501f2226c0a98191836a16ba07cc52301d603e41fa87f107ee229207cc06901f203620b5c52301d60104452852511360fa4343838501f300a41b1406f8a4609e45a48b4b00de227c56082a704260972037c5231696224407580f9114a09e45b7806f113601243f2800f02a6228a07cc27916de032c033860a80df09e402487e505d601ba049c309111501e64b6888680eb01d458c872480e7101444e404988a6012451c889e809303dc039888b00f2065c0c888a31112119444d8049113a0fc40b5849b0b1e0e8203cc073111603ac03c889301f2256c04981c7036e229445183f111e1024e039888b113a0124049889a836f12e403c889315c6226403981b707fa076c1c384db06462284277895d06ee1cac4a7888e83b701e44498ae3113201cc18e888a838f0fcc13e895681ef004c22a409380f2224c07c896080f303dc44d838700f2024c03b80c508c600744f940f781ee18a444c41b780e6222c27088a081ef0c541b5807311160f5431380e71142138407b806100e6222c00980eb025a0aec2288897069e0c0431a8a330bf6188c31981c70eb601fc0b989188203011c03b40dd87aa0dac540406d91360314447806d111a037445286610fca06dc03c406d84ca018407383d10c9622941f983f9113a228c041831906e201b43198a3309ba0d3a036c1970342222c443807302021f9443f86370c7228642e8806c81bb0a2c13380dd0fc905d645283f3113a0fe445183710632020c0ed806101ce0f4410181e303d222344488263048a0bbc2f1863302ea184451981df069e0d442a7845b08b21174293888705ae25ba177c1a1034625c2175c2eb07ee0b4e22f82d285d70bac0758b6e85d703f40d8c88b029e225415e81b085d32d14446427f806e036c0a880711116086c07e889284c31a74594423b84ca1734300805e84670c6c38a84070b16121c45242278ba22c244748451097a228c105c4651651070e1ba837b11360dfc44c419b89f61482097c03704d21c5423a8071111e172c0338609025d0586448819504d904be075826903be11d44488881111d02d62978abd076e16242a083270aca1482020c16101f61f9409788930082) (ReplayFast.packedGroup 6 0x226c041889d07de2af2020c05711220224003889f0006226c034800f01d601040368363164203641b0889705060032036c0410006226c1f7889d010601bc1b2852300d901be228800f0016223c132871500921f9402d803b0006226c1f7889d010617943338007113e0fd445186911141015e003889f0076000c44d800f0016223c13280490fca085c38a805b01020d1c5a386330a4619942e6803311320c6c0208b090cfe2274452854d0b1615e2020c0490fca003c005888f06d208ea019c03906f212ea003c0410006226c1f4806900921f94007800b111e085c075803300de015c5908891000e291c31e40078066000c44d83e900f6148c1b18313000e227445280eb00d201bc02b8b211122153401d8675073101ee003889d114a000c44d83e901d601a4019806f00ae2c84448854d0016223c0f0803b001e099402487e5042e004c04a85ff144e18ec11582d508320ea41cd848d02b603ba037c007113a020c036800f0016223c1328715000e227404180490fca00ec001889b07d2085c058852303862282036c03b001e002c447826500921f9410b87151449015e44b81a3032a228c4ec888a8067000c01940078006226c02b80031136148c1c2806d112e000c44d89ed0076003c38a800b111e09942288007110e118c19183e913e501b6001889b07d201a402487e5001e002c447821701d62c8444883851612148c07c80951132288c01c85cb06aa0dec4504057870a2c2201dc0490fca2ca4001889b002603ac096846511460f5c1f2803b113d00de292803a8007000c44f803700770104452403780921f94007800b111e099410b871500f5000e1a5800f0016223c13280490fca085c38a80eb0cc201b41b983d5114a00dc448808905060364032888700761a7c02d86330bbe1804001403b833e015c44b40378016223c02487e5001e085c33088a5069601b401b8897051200ec02b88871576021c444819d016d015e0d080b68077002c44781e101020f5402487e5001e099410b871500b6286a01bc00b111e078404083d500921f940078265042e1c5402d8a1b07aa01243f28373001e002c4478265042e004c075819f110e08143038a230b960d54002812d08a22b2a005c00b050e0a142d64033870a226a005c067001e1c5402487e500b603ac005889f145622740418037113600cc1ed83190436087c020888d112a22945a282b9057a09a42918897110e067c3198a33123a0d4201bc00b113e019c07583e901b200a42998385158d00ce005889f00ce003c02487e501d600cc45183eb110203644488041114a153401b8369025e22345a2867d0d6100de02487e5123a1aaa019c0490fca24741ed80830016227c007871500921f9402088a504d20bbc2e285df0a4600dc174400b801e01243f2803b11360f5402b85230a622294134858b001600cc10d888d053a15ea019c71500921f940498033000a00e401b86811132223431b851f03c6186410082430535002e2c583d500921f941b987150b961744317864d0015015e01d889b001e0a2c02487e501d62d1444680370436024c2e786190fe6083c0ba8b6e807714cc169853301d60fdc5b7400f80921f94449800f00de227c01d888f04f214cc175403b80de227c449800f00d203ac05d803b07b20f4c452889d04fa022c06c403b815e00ec448826b010201243f2806f113e039c449805700b603b2057c03b00921f940578219112a224c55382e0817700ec44881e104d601243f280af04322254037889f01ce224c007805b01ae0f441fa83ef07ee228c44e88a501761ffc0d08886817702042f186111496069a01dc0490fca02bc10a803b111902be037889f01ce224c007806900ae03ac05788950176297401d83d107ea0fbc1fb888d1146227445281dd01061c4c1398a1901be1a3a05dc0af112a01bc44f80e71126003c034805700921f9402d80eb1122020413580950c02286406880bb01b20f441fa85e31146037e3ff8591110d02ee448808b0d5e02ec44e40d19122020407380490fca016c13e827b114a225c17084c4817714ac2978563114a153435840af809205ea01dc03b112501be449800f07d20e1402088a501d601a452e889104de043430283a900ae169c1da83bb113a22641ef854d062e0e6432086650af9003e02b889b001e01bc02088a501a202bc44780bb0832043406f80e3054e0ea41f180490fca09dc44885a7076a0eec44e88990a9a0dbc1cc8a5f06a1038e18c8315113a03e444c40bb8712226418a80490fca22841b480bb0432054a06fc419021a276a057c0d100de0104452800f009203ac033827916de296452e867d162a021c0458891111222742a686c105b2225c56482bf015d0346068806f001e226c02487e501be227407c889906de226c007806f01be227407c8899062a010445283e300ae01243f2805b06a202ec519839701d20aac44b888b04ee038c0b040f987120ecc20c40e980de01243f280eb042a0a94178888c81bf226c0378041114a0f8c02b831900e60d443188a2705560a9413b8243112207840d340bb87c621bc43981e1111a0db44484073809224743f2406f801e226c02b80eb113e01cc44e80bb1122022452e8a59111e0644032888700921f94037868d04e2225c18283090f8d01be0c9819f00dd02ee44d805700921f9444f8073113a)) (q (ReplayFast.packedGroup 6 0x33c15180cd00d20194031802103a205cc08682af0302061c09788610fce206442d88290472115c16a859c825f025c033812f027e257c10a8968825f019c0328905042a2422092c09700fa020c16586b7051e02fc06782a3006a019403180150042080436c81f3107a241409f895e821b033405f81d1056a147440f4101855e020a07dc06900ce018c42983e11099037e03280630492204c09a87fa81bb019c031888510a1036e03380630436084442840b38b6e1bfa04bc07d0b761aca041c07d0b6e168c405407d8f4a1b242d982cf0d9901d610d885080df04440c4400380060402035c59b00c3125c1f8885c80bb1b2c41d40478f1216ec3f04003812e0abc02389e101862d1407d80db018a02f404b8a2d008627f4520806f024a0e2c1b481e300d6018c03a853f0a7a14b40bd89c50586054c2cd812f13720ca418980d102e6000c17a84d28007090c298852d0a461354008800304a601f402e8061128e04e44c0406180c226bc4db89a30b160372030c1a1010604e44a8806112a9020e4cc806113290176059813912a5000e1e3825b0aba1ab416a82df02b6000c06f8083021a01744da8061135504364d2899b00c309a403040df934e26cc2f4893280bb01741d580df0fb226c4134810c81bf18c451985ef0c92057406f8934800726244c2898f1316263449783ab0005037606e8631146617543248add0ca6233204bc1e3008e025c0a6417b88d605aa040c28f052e1d4203ec08100fa020c46041798ee61e3c3be87670e1e045c1c981c082eb26e4226409785660ae404b416b8fbe246a086c9ab126226c44c4807f0219018603083e31469058640481558f2a16b20a9c59b028f10dc21a803080df011c0f189e1017a030c5a2806f057a14b41598147100e04ba037c04713c2030c5a2853f00dd026e1948b1a80df01bc15c804713c2030c5a280978a6216b2037c04713c2030c5a280c1017a29dc0f1806300de14b415982c30212166c01880d1086a061404d878502e101be02389e101862d142988075008e27840618b450a4603ec06d804313fa29dc1c5836900c614f44e2824305660584189880716360344215832902e6062c258831102aa025c1d6806f0762248204bc0970022248c0a9816a82ab22bc45a88a702aa22b20b5c5d70bb228cc32683510806247c27088fa82c3011c4f080c3168a02f40f1852d025d056e092819311fe0684494415586061daa0a9c3d507b20f4c4d4414f8e761c7c1498728829b23ac1074147820e28b4096414189e206ac274413d8886279a09bc4f70aea0a82002c5af09d60014274404f8782013a099c1e104d608a203ac38712ba14cc01780750186083a097c063008a128a086c3d90db901c65b382f3059a01c206ac0c501aa0742081c4c70b5d03fe11881ee81fb0bdc2fb40f9867a151a07bc57f15d503c612481470fed03be1078b4b04f2095a076c5990256044a075c2c3050a0b12074c8df03a213aa073c5ab0b5e2b3c00288bc81cb16ec3b040e3888e1272070c4d1164902562808094800b03fc00240df87b2231206bc12108f5034601483c8817712bc278409b85be0304061880f0df2042404d40b7895a13a2059c86b0c2e265a058c20d03dd02be27c8870815711fc524400587da0012053c4c70b5502562bf8aeb0ac615a423b40938a021414120408b873e0ef421b812300a6012c32f406d80da091c455407b85860b1414288f4803f0bcc00f40798aca066a039c4cb0b0a16aa038c30f061a20c42d6406f875a245a036c08d048e240c125890c8037006c015812280bf030c558405b81e202aa02bc3cf09560e9c1e3404980a201340c6404184461f6a01dc331087d00e608586ee801b07340fe800c806f012c0534033806600dc4178215127900de10d8211105900ce49c882b042e24da00cc02b00320802009c11d0025007e166830d061e29ec160401383f60ad2008c3070022120c24487aa80230c1c3e1830708fa1eba007c33b11c500362b68520801707ec09082b4801306fc1498945129215344a0400781c205040aa814c800b0a240d44003891e1e82000c01f0006000407e888b009202cc3f24001914201243f2800106fa001444f400181ee000444d84651146228402487e51126001c44782170006036c11d8649000a227c1eb84d90806101c1198b2b0b16226444e88a5006614bc1134005914201243f2800301fe0e32000c893000e223c13280490fca085c07b84510002172c3178a2300e6001401b820700220d4a002c0f708a200042e5862f00e6224c003888f04ca01243f282171446227c1ea834f00220812000c0490fca224c003888f042e03dc228800301b602fc05e80130002228c23088a106ea09fc038888d0072079c34d88988003099402487e5042e000c1f08001032e222c59183710126017c0028acb0c0d000600180db00921f9402d80e5006e227c1b98a8f0002024a003c0490fca0af43418894800701243f28b2901ee000c44b80490fca09844504003800e000c44d819f034601e2003c007113e00ec007800b111e099402487e5042e1c54006889900720de401985df0b960024544400d80ae22440448007113e00ec001889b00d2003c005888f04ca01243f282170e2a016c075831b008218cc041889d07de2c8406c8897050601b4291800d03720da44f6406d8006) (ReplayFast.packedGroup 6 0x2ae3b987630ece02ac3be420b81861d22010c341004102de256800f1616283419d840f085602dc0a084f1146227ac1e3400b83fa0cfc005420989f22db2066c773019a1d9a0cdc19b0245010639f87730ede01043a94207903e16e2102c0e70196070a005cb63001600320a5cb590295047e45c811e827b0c7c09e408b8956022a05ac3f70169003650e800c840714bc23641ef937e16e20f4c05306910786005851283bf166c19084430685077609d819883b70f2c2dc41d7957216e20e6c4f1002101be2d2859b14ca01ba0e4c70b0b35052e26380730b56161c0a541c7890a166a0e2c47909061eb20e1cab915e6298a047c1e502a50006047800081c7129c071411f896a047c19c8af5089210b408241c18ade2b52031c61f0cf2018a000c117000106f62b589be837716dc3934147898e029c253814715de1272071c599098e038c05341b9960e2d420dbc5b70ea906d612e825901e600da0d9c879153216041d041a39696068a0cac2f50f0a2d2c0ca41b194ca048a0bcc5b30b6e05e20d5cb45059106a603885b8834f0ae40f741a582fe16b414382c8804715b401141a3841e09e412c41a196961e542af419f82560b220cec10509fa04c20cdca0714c905ae17c816a805f00bc00e8200833303ec2cd4197803210e2068c01d01a10656164819382920b8a0c7c121032500fe01f818e821304240b74193823600c20c8c5b30b6e1e1a0c6c1490591061e4208848807300e42cd413f886204e2036c06d027e1f9a0bfc4110b5905ee33686690aa105d62bf85b082e7203c0b8816b899a16ba02cc0590319056e2c0815a82bf0aac12b4005800a16aa0aec0330591056e0a5810d01b203d4574415380360ad206fc4b101bd005600a817482a300540a94147802a051a002c0150009053600a816a801b00540064039802a00e20a5c01505b904ee00a83b8827300542814135802a1a6a099c015039904c600a87f4825f00542054129802a134a068c01501a1049600a8596821b00540e44105802a272a06cc01501b1040600a89bc8063005401840fb802a26e2073c0150992039a078c5070fbd037e00a880c81bb131c465881d0941036e111824c819f2b6c25040cd8b261682033c4a700cd02fe120890b050216b2059c5671249025e2118117087e0ccc0ac84f50d2a05f432a864f0cb206f40dd86710cee196c30e85f90a221254249817f03e60e5425c85c9044a018a048ca63099214bc2334071802a01c2041c159011e22da015c02b0dd101fe42e8061156d01f62cd8069802a1422033c015098e2d6400280a680cb160c2d640638b5e16ac173857305b616542a94059834a063a01fc015023a206a01ac107025900ce41a812c804707f412f4015802a0b34163402189522c0a00ac097010601f406780cd017e019403180150042008c01f8033006a0abc0a181d1147e016414b80df0402019c034853f103e1bec41980dc80d300cc0418097006a0abc0318065028601f40678a3f00b20a5c05940678066020c04b8035055e033c0328063028628fc02c8067029a085c09888e480b3019403188610ff2239a01ac033012e018c01a884501b620444304035806a025c10b8811025d00d60198097019e019c42b8959147e036c4b44033812e033c01980f1147e00d4097821704361b5a01ac0cf0066025c0788a3f00ce019403180351032205c1088814806b033c0198097019a03c40808a3f017e07440c3818102e600fc03e806900ce018c02c80351096213441387e90dae0a54146807f033202442e9866b07aa03ec272884e806b033c0198097019a03c40808a3f017e07440c3818102e601a4031810d0422216c4148457020a0664031806910b6025c04182cb006a04a42ce84df0bce17b416a8473144e17bc31c815f0c42123443186ed0dce152c3f3813310a904360678033012e03340788101147e02fc0e88181007e01f40348063107e20f44128457052a0a3403f8199020a28a41f083d5108e13944214101812e033c03280631072043451f810104222362086c14b027e085446940f18066020c0678065055e28fc0788101029604fc46b410180ca018c46a40f18106025c157803f019a02fc01981d1096201f414b80f1059e1bfa078c07d012e0a5c23c848312022bec37240df812e01f4147829716021aea019c08300ca018c01982af01e2037a019c811012e019c0328063006623e40a8813b10ee084440b403f812e01f406680bf00ce018c37a81d7038a00fc06f8101102200ca01fc07d0dea071406680bf03ae025c0328063007d008e04b8083059600d406680bf00ca018c01181d70d8a1b4401fc8370286215c08082151275008e408810d012e020c165803500fa033405f806900ca018c0118015024a04e40ad81d109621b6c14b881910b6115c09a86d310022c9c0c384e50fda217c2d389c9007e15b41a2885882b7025c031812501060b2c01a807d00ca1b6c14b887a8273025c031812501060b2c01a807d02722182092c097010604940a6813102b604bc15788e682b7025c04182cb006a04e403e414d80ce019447e890e824b025c04182cb006a01f40928139852e1b6a092c13f0296020c032812f055e235a086c09701060b2c03e80cf017e019403182a30d6e0a3c47c810d105e23dc09f8946821b049404b807d01060b2c35b828f017e))) (q (q (ReplayFast.packedGroup 6 0x2007c2350b720004049859900ca08d4033816b095e03a42658033016603f41c18015001e00ac15a802f0289003e049800100ce05ac11a84af01d2132c0328599006602cc07e8383002a003c2a440158ad6005402d8063804a00a421c405b825e06fc09280ba806700040de8542800715ac07c4001846a16e400082b503e20acc1658b0100ca024c03b81b7046a019c00180bf0321000e15a81f503f62c0421681dd095a02f422780c107120782000c09b000600040498067032e01940498077036e000c0008235056e001e16580bf012d000e11a85b900ca024c03b81b7000215c45894001813608d402d82b5017e1c3411a8067000201940498077036e16640b5803300ce08d403182cb030e000c003405b80ee01cc0498235085610b425687eb00b6041405e822a80b712b402d809301ae1fac216806700ee01940db8599046a06ac05881dd038f1b540bb41ab854a044e434811280ef057411a80770b71065e017819680ff05ac0338599046a01fc2b085630b4a160c07481ab056901de03b8542835716a40d54077846a024c2cc816b0066019c03281c7056a1c340ec81a505ee151c05f8193020201dc02fc05f09dd076603f8a9883ab02fc03a41c78fd6151a0dbc91500c222ca0c8c0cd02fa089406a81d9169d02962b9853110920b2c0bc804704361f8c2dd80a482f316dc01e86930cde1d042d986f703222d6c3934063807a05e43a08693097206dc37b822300c5064e365817681d716640c380eb041d025e06e8097019a089427a80d482271d0412440938126044c0c9859b0a021e0c58d82b5028a026a0e2c2f705910516033816b01fa01cc4e083a70402005c026805504a1004600881d500ea05140e2893b128609144a341138136064c04982b5022607c42cd84f3046a019c15982cb017e071a089cb1b0f060acc58284010896015408941c7819a05f411281d90a21025e0d680cd02fa089421080d5029e07642878b5b0786025c3a341c58e3a16dc38f41138a5216ac2d6811305f227bc26a41938126150a0a1c0b90f2903ee40485ac80b7016c22284f081ef06ec0a740bf8ed616ec0e2409b846a16e2049c59b0a2e0ad203bc4b902f20002032c0650f160bd403b84850b5d01de03282f50566064c16482630329019615a81e5017e019415a825303f6079404482350126166407d81c7022e15fc07b81d50022026c018810f0286000c03b83870a75071e032815d9602150a049c065045e2c042cd80930a85044e2d681ad02250196032819505ea1e2c0a482c9069a14040e3817480cb08f423b80650b320ad40f28b2f1406034c0ae406591de01940f6426b8a0215fc4f8853a84d31ee43da817b82f62d3a01dc76900761dd2133c7690f220e4c3bf426583fa150a0c4c049031104de3d887bb0f6e1e7c09b87b884c31cbc399872d084a1cc2047c08f017d07a60f48705056908c621784cf129616bc144858901c20fcc23742298016151a0ddc5b30375026621384fb0b35013e2b681fd0a7a259c24587ef017e09741148099009d045e4e08230812f10ec08b843d0caa19c45a781f30d7a1d3404b873c82a708e45978152848f0994130824684cb1d443b0871b0fc61e4c3ea822302b20a3c4964261852216ec38887570f2209843bf4263817216b20a7c2a50e3e1ce43918707029e1cdc130c22302b224b2010c1fd04c10056010801481f303e4290425f84be1cea130c0f900f10506520814113c1097e2dd8728800300042dd817c84b713ec2a14255871e220c0604251825e0f1a118c5690a02245403580f6837f04bc4f24157803a006c0ab40e581ca1d5a0bec7930e361f2c0df817c83b319cc32b85bb0462094205bc00f095e0cec05b821303b107be2b781ee81ab1e4438c875f0fa621b43dc405f81aa017c45842318e22045c3ba41778dfa1a9c36186bf0dbe05dc37940e381c62d640a842258f8a08c423887b4801302f406482a90011073625881cd09d62c1c266822484a31de45a9877480031d0c388876900021dd2127ca1d026508f62f0823d0b5909363eb87dd0f661f3c21d40098192032c35386cf0d7e1bf438085890011092e11c8a0300c906be23082bb0b5d06b60b681af035909263a882478b761d0a10ac5b70429055e28586e280d301a4018858d0aba15842c18238828f2d640a3404180821dc2066c5b30b6e055c06681908487040c0b584c7014e129c17b8aef019d06de2d981b6847716cc2db84790eed01f6213811b024201f2119c567137d07160e287ca84631ed43e8875d0e2e21b43c4422b883203020a0c41509e103060a081d109e102a602c80a9018205c2114c4ff04b10766207856703b105f63dd871b0faa05f43b042278fae11f43da41e7884e2db40f38a92844b05c45a8421f82320474099859a842f298c1f681c2827f07e427c86e1027e00c2089c2bb0225064e15d819280eb01d44708845042e257a03ac96900ea256210ec05303610076016801d0245072608a81c884372d845a74219895a14742d341f7831e0aca07ac2b1056601444ef40a5814a282437e8070814b0ab43c8401585320f341a084b30ad60ce4363804d002a07dc05280c501ea0e9c1e240dd82d6129c10c84c7014e033c1f983a301ba00b40b4421985ea040a10ac48909061db2109ca13014a104c2784211810a02f406482ab04b5) (ReplayFast.packedGroup 6 0x16dc020400f80020ac416582b515ea20140078693007a097a007c6510cba0724130400d810a01d400640098a0202cc01040038aca000a003c13302a1000e4a680688003000c172807100021c242dc40038002000c003800900172bc45b386a508c202e2004c5b9000e000c000853114c5001e003801100120abc07a82c48013000400182350016001c0fa81fb03fa003c00885b9046a201c0b584c901fa270404780dd0012021405e82ab0c5a03a2008c001000e004415782c105e6076a008c001046a076a005c01f0b72002c0008003000e00640088a63157213243e482bb0405002e0008003000e004400f81ff09f214f409f81b1010e021405e80c703a2002c24081270d45002e0038003000207fc09f894d002213e40d8801f0f3a10bc0de86cb0015004610484271522048402a8afe800f20142dc80010006001c2cc8090800f000c0008007127e166c40285b90006161c00084c9056206bc236835d0169003e280857f127d003643486a8800f000c0008209000e004458040078002000c3ce842f086605bc29e820909f2201415a801b001e048c10e800d047e005c29085a505620b2c00380e70901001e1528043007a1a4c32885b70b6602aa001c003000e078c5088154800f001c00180150036058200ac8050006000415b82b903ad001e001800116da109c0f5814301f5000e01782650a86001c018801b002a00bc4028061000215b41188109006e000c011803b04ba028404f8133025600ca011c01b0046012c0508867033e04ca01bc56d003600dc0da803b90ce09dc3a440378036008c025803710ce082a018c001100a076a00ac02f100a0184000800700fa0052017c007000200bc02882af058a079c07a402f805e007c00085b90992085c02f402f800e150c0008099001d002601880090299001e0ae8235000e000401785b902d6132425780e8805f000411a85b91572132417b82b302a60aec234846d00fe03840e1400b82ee0674098800981da04ac0b682f90591001e15a85430002145c5b640018002065417a878b02920b2429886eb090a23b2000c0010012002c0038051055e06c407a852d0589001e40280070b71007640285b8800f001c005801d0a62029a00ec0010012002c003801d005d00362b5800c800f001c402800b0002002400d803b00b601142b78a7f04ba028404f81230556041c0e24045900a16e44028009017e0004004800b000e00ec40289bf0ad605ac01a82c50596006c02d8b0d008a029c25784c7019e0e440bc88cb0216097c124804703e60292022c2a502f2010e123814e8077007404589e704d5001e402800b0002002400e800705620ae401d85b901ba16b44f380b88077140404a806b02e900be4f388ec804314040db859a800f201400385b8802315b4006c4f9043a1482003c0010012003400382b105962014005811501ba013c05f80cd0842011c0be80d50b7600ea006c007100a002c08b85b8800f201400580010012006c00680110b72006c006801d02d6037401a89e7058a1e740034011836e09aa006c23914060032005c0090002002c02882af024603d4085807a80170004004801b100a002c008856f0346150c010800300b6166453f802f04ba041c04f803395460b22008c0010012006c0b08805054a002c000800900360074019823f00a600442a18043008a2dac2b5833d13c228e4062805680a7090c4df856b02ad00ce00580010012007404589e704b6166a005c0010012006c0058033041e03bc06180368067002c0008009003600cc02d80530a85012e12c82570ada012c0cd405b90ce0904006c00d0591014e2b681b48067000400ac543001f13ec10e807880170004004801b02c2000405688050012002c0858107059223bc15280bf0225002e2a180010012048c0298045100a0a9400d801d002a08fc008816b00ce05a40ea80f6801300240e0800100160344004811b001e0abc0fa805b03ed003e40285b90002002c0688121023600244028061027210a409d8199041a03fc1d280b102121104589800f122200cc11d80e500ee16ec38887290efe099c0ac806480ef1f8c39d871b0faa1ea40ac839300cb11cc49540618112021405e80c902bd016e063812d0d4a0172017c56f14fe097419780f30556034c17b81ca801b034c01a400b800200242a18121023608a412781fd0016003405781de8013007c2dc8001024200bc00480b70a9100260008009005e0484256879700ce0004068801f02d603a426583a1015a003c0d682a5116602541df8033047601843a187890e221da4394875700b61dfa030c0e5008e16ec3a8873b0e361f543d4805b83e6020a019c0750376097a017c0010012034425680670242046c3ce813d002a00bc109856b0d8d00be00080ad0236002406880670f3a04f400a823d09f2007c29e8219016206ac0e3818e801300242a1400f82822daa004c1bd095a007c0b580e909960c94000811b025a019c090800f005e04f42158061002a08f40d282f7095a03a42a3825509ca04043658008805f166c58884fb02660cfc0e3400f800202b4256801f02d603a42658325023604b40338121001e166409e842b002a08f40d282f7005e0abc5088186805f12b415288690a8e1d0412a8177020100564a6810500f1003e00f859b09f6064c099400180ca1e1411a800f03de)) (q (ReplayFast.packedGroup 5 0xc25b80090f7a276c00f4003800a00040038003001200940638b4d001e04b43524003801a001c00280030002002400782cd05e6002c160400f81121ef42d28210801b001c00280030002002400b8029017a032c45c8a1d00c607a44f0841b0b361524295838e801300140d44007803e16e4002c003000a0bd43c587090b5a14c40c64005800a270400381fb03ea038c0008005000601cc0b580fd0252073c02e400780020014001807301fa05ac402806100ce04a2002c005000601cc07e816b0002001c0048019001a021c0b8812f029500362588049013a080401380d88013000440f8003000a001c25882b1056a046408e800d001215242078ace801b2d6409d800e801300040b582b5006a046457a881f000600140038567047a007c463807301fa05cc04e8a5701b2018c2cd80090a5a0032004c08500da1d12003c81f000e00442b84007903e2bd42b880fd0a0215fc004859b14c6029c0158238800b000440f851d00020ad440f85650ada08f400184f90162007c0de878100de1e7408f807301fa001402e8038800b019c0b98063021a06e406f4003800200140f88003000e0b9417a878b02ce1e140ca807102ca08840f28709033a04d40b187fd0026053419580a30b5a15cc00a82150f8205ec1134015802a09a400d85bd0f121dfc0e98768803709343d340158b6a1d3c35c85b70eca074c3bd40078a86001c3788000800f150c00281fd003e16e400281f903fa00043c080030962207c0b585190b3601bc00382af040a00d40754007802a1f340034003800a000400182e50f1606540b2819d0a85000e00080050006150a00ac18900b20134054400380221e040fe81f90aca13ec4a6801f000605440d0859b005a046408782c90222092c17c87a3096e06ca008c4b1103e08cc2b485650032004408e82af0402271401380e7109100460b584b10f9a06240b984c7014e160c0ad400580020ad4002878b030206140c18785032a004411682f502fd0046172823701e200fa002c543000200142b68805040d001600e80050a85003e053810302a215540d340058002207c2588565040a000440f8565047a05ac25882b5023a04641588af5025a069417b82b90f7e051c008800f09960012008c0630a2a166a007c001103e15940b582b5023204b40d282f70b1216ac25c811d047a0ac415c87bf028e05c437884b115ea087c099810d083e062c0e6808d001e000440f8565056a04740b58119025a069417b823d05620ae43df81470de22bd44028011026e072407286550c2619dc00a87930f1a1e441338b5e802b16ec040875101b61f8a008c2cb007a1a4c33c86510392) (ReplayFast.packedGroup 0 0x15680050002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18418 : (runProg 6 (evenMask 217) (s18418,get4 s18418 0) p18418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h90 h91 h94 h108 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s18418 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6737,(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z913 u84 84),Z2047,Z3501⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z6875,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u71 Z1169 71),(R u12 Z2257 12),Z3818⟩,⟨⟨(R u71 Z370 71),Z7202,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1614,(R u121 Z2544 121),(R Z4724 u120 120)⟩,⟨⟨Z679,(R Z7693 u108 108),Z679,Z679⟩,(R u116 Z1847 116),(R u127 Z2865 127),Z5632⟩⟩,⟨⟨⟨(R u65 Z26 65),Z6759,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1023,(R u57 Z2086 57),Z3596⟩,⟨⟨Z292,(R Z6897 u108 108),Z292,Z292⟩,Z1222,(R Z2345 u125 125),Z3939⟩,⟨⟨(R u90 Z486 90),Z7278,(R u90 Z486 90),(R u90 Z486 90)⟩,(R u65 Z1695 65),(R Z2611 u122 122),(R Z5111 u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z7808 u108 108),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1919,(R (R Z3095 u52 52) u58 58),Z5717⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6800,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1075,Z2169,Z3668⟩,⟨⟨(R u71 Z320 71),Z6976,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R Z2426 u63 63),Z4408⟩,⟨⟨(R u12 Z556 12),Z7423,(R u12 Z556 12),(R u12 Z556 12)⟩,Z1755,(R (R u116 Z2713 116) u120 120),(R Z5244 u120 120)⟩,⟨(R u12 Z771 12),Z1968,Z3319,(R Z5799 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6835 u108 108),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1129,Z2228,Z3738⟩,⟨⟨(R u7 Z338 7),Z7072,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2472,Z4554⟩,⟨⟨Z625,Z7547,Z625,Z625⟩,Z1813,(R Z2770 u125 125),(R Z5584 u120 120)⟩,⟨(R u1 Z823 1),(R u7 Z1995 7),Z3386,(R Z5860 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z6741,(R u1 Z13 1),(R u1 Z13 1)⟩,(R Z942 u27 27),Z2057,Z3517⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z6885,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u71 Z1175 71),(R u12 Z2261 12),Z3824⟩,⟨⟨(R u65 Z418 65),Z7216,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1640,(R u121 Z2551 121),Z4926⟩,⟨⟨(R Z701 u94 94),(R Z7714 u108 108),(R Z701 u94 94),(R Z701 u94 94)⟩,(R u116 Z1856 116),(R Z2874 u120 120),Z5641⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6768,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1046,(R u121 Z2115 121),Z3620⟩,⟨⟨Z296,Z6903,Z296,Z296⟩,(R Z1232 u120 120),(R u126 Z2380 126),(R Z4124 u84 84)⟩,⟨⟨(R Z519 u27 27),Z7304,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u65 Z1703 65),(R u116 Z2640 116),(R Z5125 u84 84)⟩,⟨⟨(R u71 Z739 71),Z7822,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1924,(R u127 Z3257 127),(R Z5750 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6806,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1082,(R (R Z2185 u108 108) u122 122),Z3691⟩,⟨⟨(R u71 Z325 71),Z7017,(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u127 Z2433 127),(R Z4458 u120 120)⟩,⟨⟨(R u12 Z560 12),Z7443,(R u12 Z560 12),(R u12 Z560 12)⟩,Z1763,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R Z5282 u120 120)⟩,⟨Z788,Z1973,Z3328,(R Z5811 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6843,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1139 7),(R (R Z2238 u108 108) u123 123),Z3757⟩,⟨⟨(R u7 Z342 7),Z7145,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1574 u27 27),(R (R Z2501 u108 108) u128 128),Z4594⟩,⟨⟨Z646,(R Z7584 u108 108),Z646,Z646⟩,Z1818,(R u126 Z2807 126),Z5606⟩,⟨(R u65 Z849 65),(R u71 Z2010 71),Z3425,Z6718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6745,(R u1 Z17 1),(R u1 Z17 1)⟩,Z971,Z2069,Z3524⟩,⟨⟨Z268,Z6889,Z268,Z268⟩,Z1195,(R (R Z2316 u46 46) u61 61),Z3854⟩,⟨⟨(R u65 Z431 65),Z7250,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1658 u94 94) u128 128),(R (R (R Z2582 u52 52) u54 54) u58 58),Z4989⟩,⟨⟨(R u7 Z707 7),(R Z7744 u108 108),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1871,(R u57 Z2941 57),Z5648⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6783,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1056,(R u121 Z2123 121),Z3644⟩,⟨⟨(R u7 Z306 7),Z6909,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R u126 Z2390 126),(R Z4176 u84 84)⟩,⟨⟨(R u12 Z548 12),(R Z7379 u108 108),(R u12 Z548 12),(R u12 Z548 12)⟩,Z1729,(R u116 Z2646 116),(R Z5149 u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z7829 u108 108),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1937,(R u127 (R (R Z3263 u123 123) u125 125) 127),Z5766⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6814 u108 108),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1106,Z2189,Z3708⟩,⟨⟨(R u71 Z329 71),Z7038,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u91 Z1427 91),(R u127 Z2444 127),Z4474⟩,⟨⟨(R u12 Z564 12),(R Z7470 u108 108),(R u12 Z564 12),(R u12 Z564 12)⟩,Z1788,(R (R Z2740 u54 54) u61 61),(R Z5310 u120 120)⟩,⟨(R Z805 u76 76),Z1977,Z3359,Z5826⟩⟩,⟨⟨⟨Z164,(R Z6859 u108 108),Z164,Z164⟩,(R u7 Z1146 7),(R u12 Z2246 12),Z3780⟩,⟨⟨(R u71 Z362 71),Z7158,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u91 Z1580 91),(R (R Z2506 u108 108) u128 128),Z4614⟩,⟨⟨Z651,(R Z7608 u108 108),Z651,Z651⟩,Z1823,(R Z2821 u120 120),Z5613⟩,⟨Z864,(R u71 Z2018 71),Z3445,Z6724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6753,(R u65 Z21 65),(R u65 Z21 65)⟩,Z978,(R Z2079 u120 120),Z3550⟩,⟨⟨Z285,Z6893,Z285,Z285⟩,Z1203,Z2334,Z3868⟩,⟨⟨(R u90 Z472 90),Z7267,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u1 Z1672 1),Z2593,Z5052⟩,⟨⟨(R u7 Z716 7),(R Z7765 u108 108),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1894,(R u121 Z2961 121),Z5682⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6793,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1070,Z2131,Z3651⟩,⟨⟨(R u7 Z316 7),Z6920,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u91 Z1372 91),Z2401,Z4218⟩,⟨⟨(R u12 Z552 12),Z7400,(R u12 Z552 12),(R u12 Z552 12)⟩,Z1746,Z2655,(R Z5188 u84 84)⟩,⟨Z758,Z1961,(R u64 (R u62 Z3278 62) 64),Z5784⟩⟩,⟨⟨⟨Z88,Z6831,Z88,Z88⟩,(R Z1124 u94 94),Z2200,Z3715⟩,⟨⟨(R u71 Z333 71),Z7043,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1461,Z2459,Z4490⟩,⟨⟨Z609,(R Z7497 u108 108),Z609,Z609⟩,Z1792,Z2758,(R Z5556 u120 120)⟩,⟨(R Z810 u76 76),(R u7 Z1987 7),Z3380,(R Z5844 u120 120)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z6865 u108 108),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,(R u71 Z1161 71),(R u12 Z2252 12),Z3803⟩,⟨⟨(R u71 Z366 71),Z7192,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u127 (R u91 Z1598 91) 127),(R u121 Z2535 121),Z4666⟩,⟨⟨Z657,(R Z7639 u108 108),Z657,Z657⟩,Z1831,(R Z2849 u63 63),Z5623⟩,⟨(R u90 Z899 90),(R u71 Z2023 71),Z3458,Z6732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6738,(R u1 Z6 1),(R u1 Z6 1)⟩,Z917,Z2052,Z3503⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6878 u108 108),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u71 Z1171 71),(R u12 Z2258 12),Z3821⟩,⟨⟨Z387,Z7203,Z387,Z387⟩,Z1623,(R u121 Z2547 121),(R Z4908 u84 84)⟩,⟨⟨Z683,Z7705,Z683,Z683⟩,Z1848,(R u127 Z2866 127),(R Z5635 u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z6760 u108 108),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1032,(R u57 Z2089 57),Z3610⟩,⟨⟨Z293,Z6898,Z293,Z293⟩,(R Z1229 u84 84),(R Z2346 u125 125),Z4072⟩,⟨⟨(R Z488 u76 76),(R Z7283 u108 108),(R Z488 u76 76),(R Z488 u76 76)⟩,(R u65 Z1698 65),Z2613,(R Z5113 u84 84)⟩,⟨⟨(R u7 Z725 7),(R Z7812 u108 108),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1920,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R Z5722 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6801,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,Z2171,Z3670⟩,⟨⟨(R u71 Z321 71),(R Z6978 u108 108),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),(R Z2427 u63 63),Z4416⟩,⟨⟨(R u12 Z557 12),(R Z7430 u108 108),(R u12 Z557 12),(R u12 Z557 12)⟩,Z1760,(R (R u116 (R Z2714 u84 84) 116) u120 120),Z5245⟩,⟨Z773,Z1969,Z3321,Z5800⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6838,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1132 7),Z2230,Z3739⟩,⟨⟨(R u7 Z339 7),(R Z7078 u108 108),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2482,Z4562⟩,⟨⟨Z628,(R Z7548 u108 108),Z628,Z628⟩,Z1814,(R Z2771 u125 125),(R Z5595 u120 120)⟩,⟨(R u65 Z840 65),(R u7 Z1996 7),Z3388,(R Z5869 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6742,(R u1 Z14 1),(R u1 Z14 1)⟩,(R Z943 u27 27),Z2058,Z3519⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z6886,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1182,(R u12 Z2262 12),Z3825⟩,⟨⟨(R u65 Z422 65),(R Z7223 u108 108),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1649,Z2556,Z4927⟩,⟨⟨(R Z702 u94 94),(R Z7719 u108 108),(R Z702 u94 94),(R Z702 u94 94)⟩,(R u116 Z1860 116),Z2888,(R Z5644 u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6779,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1049,(R u121 Z2117 121),Z3633⟩,⟨⟨Z297,Z6905,Z297,Z297⟩,(R (R Z1233 u84 84) u120 120),(R u126 Z2382 126),(R Z4144 u84 84)⟩,⟨⟨(R u91 Z535 91),Z7326,(R u91 Z535 91),(R u91 Z535 91)⟩,(R u65 Z1704 65),(R u116 Z2642 116),(R Z5131 u84 84)⟩,⟨⟨(R u71 Z740 71),(R Z7823 u108 108),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1925,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z5754⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6807,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1088,(R (R Z2186 u108 108) u122 122),Z3694⟩,⟨⟨(R u71 Z326 71),(R Z7018 u108 108),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1394,(R u127 Z2435 127),(R Z4460 u120 120)⟩,⟨⟨(R u12 Z561 12),(R Z7449 u108 108),(R u12 Z561 12),(R u12 Z561 12)⟩,Z1765,Z2719,Z5283⟩,⟨Z798,Z1974,Z3351,(R Z5814 u120 120)⟩⟩,⟨⟨⟨Z141,(R Z6844 u108 108),Z141,Z141⟩,(R u7 Z1141 7),(R (R Z2239 u108 108) u123 123),Z3763⟩,⟨⟨(R u7 Z343 7),(R Z7148 u108 108),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1577 u63 63),(R (R Z2503 u108 108) u128 128),Z4598⟩,⟨⟨Z647,Z7590,Z647,Z647⟩,Z1819,(R u126 Z2815 126),Z5608⟩,⟨(R u65 Z853 65),(R u71 Z2012 71),Z3427,Z6719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6749,(R u1 Z18 1),(R u1 Z18 1)⟩,Z972,Z2071,Z3531⟩,⟨⟨Z269,Z6890,Z269,Z269⟩,Z1197,(R (R Z2318 u46 46) u61 61),Z3859⟩,⟨⟨(R Z436 u89 89),(R Z7253 u108 108),(R Z436 u89 89),(R Z436 u89 89)⟩,Z1659,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5026 u120 120)⟩,⟨⟨(R u7 Z710 7),Z7749,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1879,(R u57 Z2945 57),(R Z5650 u120 120)⟩⟩,⟨⟨⟨Z35,Z6785,Z35,Z35⟩,Z1058,(R u121 Z2125 121),Z3645⟩,⟨⟨(R u7 Z309 7),Z6912,(R u7 Z309 7),(R u7 Z309 7)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R u126 Z2391 126),(R (R Z4178 u84 84) u120 120)⟩,⟨⟨(R u12 Z549 12),(R Z7384 u108 108),(R u12 Z549 12),(R u12 Z549 12)⟩,Z1732,(R u116 Z2649 116),(R Z5153 u84 84)⟩,⟨⟨(R u71 Z748 71),(R Z7837 u108 108),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1951,(R u64 (R u62 Z3275 62) 64),Z5772⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6815,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1109,Z2194,Z3710⟩,⟨⟨(R u71 Z330 71),Z7039,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u90 Z1433 90),(R u127 Z2446 127),Z4478⟩,⟨⟨(R u12 Z565 12),(R Z7479 u108 108),(R u12 Z565 12),(R u12 Z565 12)⟩,Z1789,(R (R Z2741 u54 54) u61 61),Z5511⟩,⟨(R Z806 u76 76),(R u7 Z1981 7),Z3372,Z5833⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z6860,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u7 Z1148 7),Z2247,Z3782⟩,⟨⟨(R u71 Z363 71),(R Z7163 u108 108),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u127 (R u91 Z1586 91) 127),Z2507,Z4644⟩,⟨⟨Z652,Z7613,Z652,Z652⟩,Z1825,Z2825,(R Z5614 u120 120)⟩,⟨Z877,(R u71 Z2019 71),Z3446,Z6726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6754,(R u65 Z22 65),(R u65 Z22 65)⟩,Z982,(R Z2080 u120 120),Z3551⟩,⟨⟨Z287,Z6894,Z287,Z287⟩,Z1205,Z2336,Z3875⟩,⟨⟨(R u90 Z476 90),(R Z7268 u108 108),(R u90 Z476 90),(R u90 Z476 90)⟩,(R u65 Z1689 65),(R u116 Z2598 116),(R Z5054 u120 120)⟩,⟨⟨(R u7 Z719 7),(R Z7799 u108 108),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1895,(R (R (R (R u121 (R Z2964 u89 89) 121) u122 122) u123 123) u125 125),Z5689⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6794,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1072,(R (R Z2157 u46 46) u58 58),Z3663⟩,⟨⟨(R u7 Z317 7),(R Z6928 u108 108),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u91 Z1373 91),Z2408,(R Z4242 u120 120)⟩,⟨⟨(R u12 Z553 12),(R Z7407 u108 108),(R u12 Z553 12),(R u12 Z553 12)⟩,Z1749,(R Z2665 u123 123),(R (R Z5190 u84 84) u120 120)⟩,⟨(R u12 Z759 12),Z1962,(R u64 (R u62 Z3279 62) 64),(R Z5786 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6832,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1126 u94 94),Z2206,Z3733⟩,⟨⟨Z334,Z7046,Z334,Z334⟩,(R (R Z1469 u30 30) u61 61),Z2461,(R Z4502 u120 120)⟩,⟨⟨Z615,(R Z7508 u108 108),Z615,Z615⟩,Z1796,Z2761,(R Z5569 u120 120)⟩,⟨Z811,(R u7 Z1990 7),Z3382,(R Z5847 u120 120)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z6866,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,(R u71 Z1163 71),Z2253,Z3806⟩,⟨⟨(R u71 Z367 71),Z7195,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1606,(R u121 Z2538 121),(R Z4698 u120 120)⟩,⟨⟨Z663,(R Z7663 u108 108),Z663,Z663⟩,Z1833,(R Z2850 u63 63),Z5625⟩,⟨(R u90 Z907 90),Z2024,Z3472,Z6733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6739,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z938 u27 27),Z2053,Z3505⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6880 u108 108),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u71 Z1172 71),Z2259,Z3822⟩,⟨⟨(R u1 Z398 1),Z7204,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1637,(R u121 Z2548 121),(R Z4914 u84 84)⟩,⟨⟨Z685,(R Z7708 u108 108),Z685,Z685⟩,(R u116 Z1850 116),(R u127 Z2868 127),Z5636⟩⟩,⟨⟨⟨(R u65 Z28 65),Z6765,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1038,(R u57 Z2095 57),Z3611⟩,⟨⟨Z294,Z6900,Z294,Z294⟩,(R (R Z1230 u84 84) u120 120),(R Z2347 u125 125),Z4096⟩,⟨⟨Z493,(R Z7287 u108 108),Z493,Z493⟩,(R u65 Z1700 65),Z2632,(R Z5120 u84 84)⟩,⟨⟨(R u71 Z733 71),(R Z7814 u108 108),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1922,(R u126 Z3207 126),(R Z5735 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6802 u108 108),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1077,Z2180,Z3689⟩,⟨⟨(R u71 Z322 71),(R Z6988 u108 108),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2428,Z4422⟩,⟨⟨(R u12 Z558 12),Z7438,(R u12 Z558 12),(R u12 Z558 12)⟩,Z1761,(R (R u116 (R Z2715 u84 84) 116) u120 120),Z5268⟩,⟨(R u12 Z777 12),Z1971,Z3322,Z5805⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6840,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1135 7),Z2233,Z3754⟩,⟨⟨(R u7 Z340 7),(R Z7103 u108 108),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2489,(R Z4578 u120 120)⟩,⟨⟨Z631,(R Z7557 u108 108),Z631,Z631⟩,Z1815,(R u126 Z2803 126),Z5601⟩,⟨(R u65 Z843 65),(R u7 Z1997 7),Z3390,Z6713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6743,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z958 91),Z2061,Z3521⟩,⟨⟨Z247,Z6887,Z247,Z247⟩,Z1187,Z2295,Z3830⟩,⟨⟨(R u65 Z424 65),Z7227,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1654 u94 94) u128 128),Z2560,Z4931⟩,⟨⟨(R Z703 u94 94),(R Z7723 u108 108),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u116 Z1863 116),(R u57 Z2939 57),Z5645⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6780,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1051,(R u121 Z2119 121),Z3635⟩,⟨⟨Z298,Z6906,Z298,Z298⟩,(R (R Z1234 u84 84) u120 120),(R u126 Z2386 126),(R Z4154 u84 84)⟩,⟨⟨(R Z541 u76 76),Z7332,(R Z541 u76 76),(R Z541 u76 76)⟩,Z1723,(R u116 Z2643 116),(R Z5138 u84 84)⟩,⟨⟨(R u71 Z742 71),Z7824,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1928,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z5758 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6811,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1100 u30 30) u54 54),(R Z2187 u122 122),Z3696⟩,⟨⟨(R u71 Z327 71),Z7024,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u91 (R u90 Z1421 90) 91),(R u127 Z2437 127),Z4462⟩,⟨⟨(R u12 Z562 12),Z7461,(R u12 Z562 12),(R u12 Z562 12)⟩,Z1771,Z2735,Z5290⟩,⟨Z799,Z1975,Z3353,(R Z5820 u120 120)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z6856,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u7 Z1143 7),(R (R Z2240 u108 108) u123 123),Z3775⟩,⟨⟨(R u7 Z344 7),Z7153,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1578 u27 27) u63 63),(R Z2504 u128 128),(R Z4610 u120 120)⟩,⟨⟨Z649,(R Z7593 u108 108),Z649,Z649⟩,Z1820,(R u126 Z2816 126),Z5610⟩,⟨(R u65 Z856 65),(R u71 Z2013 71),Z3430,Z6720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6750,(R u65 Z19 65),(R u65 Z19 65)⟩,Z973,Z2074,Z3545⟩,⟨⟨Z270,Z6891,Z270,Z270⟩,Z1199,(R (R Z2320 u46 46) u61 61),Z3861⟩,⟨⟨Z440,Z7265,Z440,Z440⟩,(R u1 Z1663 1),(R u116 Z2587 116),(R Z5039 u120 120)⟩,⟨⟨(R u7 Z713 7),(R Z7750 u108 108),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1885,(R u57 Z2946 57),Z5665⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6786,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1064,(R u121 Z2126 121),Z3647⟩,⟨⟨(R u7 Z312 7),(R Z6913 u108 108),(R u7 Z312 7),(R u7 Z312 7)⟩,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R u126 Z2393 126),(R Z4182 u84 84)⟩,⟨⟨(R u12 Z550 12),(R Z7394 u108 108),(R u12 Z550 12),(R u12 Z550 12)⟩,Z1734,Z2651,(R Z5168 u84 84)⟩,⟨⟨(R u71 Z749 71),(R Z7845 u108 108),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1953,(R u64 (R u62 Z3276 62) 64),Z5777⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6818,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1115,Z2196,Z3712⟩,⟨⟨(R u71 Z331 71),Z7040,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1447,Z2449,Z4480⟩,⟨⟨(R u12 Z566 12),(R Z7485 u108 108),(R u12 Z566 12),(R u12 Z566 12)⟩,Z1790,Z2749,(R Z5518 u120 120)⟩,⟨(R Z807 u76 76),(R u7 Z1984 7),Z3373,(R Z5835 u120 120)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z6863,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u7 Z1149 7),(R u12 Z2249 12),Z3786⟩,⟨⟨(R u71 Z364 71),(R Z7167 u108 108),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u127 (R u91 Z1592 91) 127),(R u57 Z2512 57),(R Z4662 u120 120)⟩,⟨⟨Z653,(R Z7614 u108 108),Z653,Z653⟩,Z1827,Z2826,Z5615⟩,⟨(R u90 Z895 90),(R u71 Z2021 71),Z3449,(R Z6727 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6756,(R u65 Z23 65),(R u65 Z23 65)⟩,Z984,(R Z2081 u120 120),Z3589⟩,⟨⟨Z288,Z6895,Z288,Z288⟩,Z1207,(R Z2342 u125 125),Z3881⟩,⟨⟨(R u90 Z483 90),Z7273,(R u90 Z483 90),(R u90 Z483 90)⟩,(R u65 Z1692 65),(R u116 Z2599 116),(R Z5060 u84 84)⟩,⟨⟨(R u7 Z720 7),Z7800,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1897,(R u57 Z3020 57),Z5691⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6795,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1073,(R (R Z2159 u46 46) u58 58),Z3665⟩,⟨⟨(R u71 Z318 71),(R Z6942 u108 108),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u91 Z1375 91),Z2423,Z4245⟩,⟨⟨(R u12 Z554 12),Z7412,(R u12 Z554 12),(R u12 Z554 12)⟩,Z1750,(R u116 Z2695 116),Z5233⟩,⟨(R u12 Z769 12),Z1963,(R u64 (R u62 Z3280 62) 64),(R Z5793 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6833,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1127 u94 94),Z2207,Z3735⟩,⟨⟨(R u7 Z336 7),(R Z7049 u108 108),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1470 u30 30) u61 61),(R u64 Z2462 64),Z4518⟩,⟨⟨Z620,Z7516,Z620,Z620⟩,Z1799,(R Z2766 u125 125),Z5575⟩,⟨(R u1 Z814 1),(R u7 Z1992 7),Z3384,Z5848⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6870 u108 108),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u71 Z1165 71),(R u12 Z2255 12),Z3808⟩,⟨⟨(R u71 Z368 71),(R Z7198 u108 108),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1611,(R u121 Z2541 121),Z4716⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z7669 u108 108),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1836,(R Z2851 u63 63),(R Z5629 u120 120)⟩,⟨(R u90 Z908 90),Z2030,Z3498,Z6734⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6740,(R u1 Z12 1),(R u1 Z12 1)⟩,Z940,Z2055,Z3506⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z6884,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u71 Z1174 71),(R u12 Z2260 12),Z3823⟩,⟨⟨(R u65 Z415 65),(R Z7211 u108 108),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1638,(R u121 Z2550 121),(R Z4919 u84 84)⟩,⟨⟨Z689,Z7713,Z689,Z689⟩,(R u116 Z1854 116),(R u127 Z2869 127),(R Z5640 u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6766,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1044,(R u121 Z2112 121),Z3613⟩,⟨⟨Z295,Z6902,Z295,Z295⟩,(R (R Z1231 u84 84) u120 120),(R u126 Z2377 126),Z4116⟩,⟨⟨(R u12 Z500 12),(R Z7303 u108 108),(R u12 Z500 12),(R u12 Z500 12)⟩,(R u65 Z1701 65),(R Z2635 u52 52),(R (R Z5124 u84 84) u120 120)⟩,⟨⟨(R u71 Z736 71),(R Z7819 u108 108),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1923,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z5736⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6803,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1079,(R (R Z2183 u108 108) u122 122),Z3690⟩,⟨⟨(R u71 Z324 71),(R Z7012 u108 108),(R u71 Z324 71),(R u71 Z324 71)⟩,(R (R u91 Z1392 91) u123 123),(R u127 Z2430 127),Z4434⟩,⟨⟨(R u12 Z559 12),(R Z7440 u108 108),(R u12 Z559 12),(R u12 Z559 12)⟩,Z1762,(R (R u116 (R Z2717 u84 84) 116) u120 120),Z5275⟩,⟨Z782,Z1972,Z3326,(R Z5808 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6841,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1137 7),(R (R Z2236 u108 108) u123 123),Z3756⟩,⟨⟨(R u7 Z341 7),(R Z7124 u108 108),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1553,Z2495,Z4582⟩,⟨⟨Z635,Z7583,Z635,Z635⟩,Z1817,(R u126 Z2806 126),(R Z5605 u120 120)⟩,⟨(R u65 Z847 65),(R u71 Z2007 71),Z3424,Z6717⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6744 u108 108),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z966 u84 84),Z2067,Z3522⟩,⟨⟨Z267,Z6888,Z267,Z267⟩,Z1193,Z2310,Z3835⟩,⟨⟨(R u65 Z428 65),(R Z7244 u108 108),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1655 u94 94) u128 128),(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4988 u120 120)⟩,⟨⟨(R Z704 u94 94),(R Z7727 u108 108),(R Z704 u94 94),(R Z704 u94 94)⟩,(R Z1866 u108 108),(R u57 Z2940 57),(R Z5647 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6782,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1053,(R u121 Z2121 121),Z3642⟩,⟨⟨(R u7 Z304 7),Z6907,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u90 Z1328 90),(R u126 Z2388 126),(R Z4172 u84 84)⟩,⟨⟨(R u12 Z547 12),(R Z7349 u108 108),(R u12 Z547 12),(R u12 Z547 12)⟩,Z1726,(R u116 Z2645 116),(R Z5148 u84 84)⟩,⟨⟨(R u71 Z745 71),(R Z7827 u108 108),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1931,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z5759⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6813,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1103,(R (R Z2188 u108 108) u122 122),Z3707⟩,⟨⟨(R u71 Z328 71),(R Z7027 u108 108),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u91 (R u90 Z1424 90) 91),(R u127 Z2439 127),Z4464⟩,⟨⟨(R u12 Z563 12),(R Z7464 u108 108),(R u12 Z563 12),(R u12 Z563 12)⟩,Z1787,Z2738,(R Z5295 u120 120)⟩,⟨Z800,Z1976,Z3357,Z5821⟩⟩,⟨⟨⟨(R u12 Z161 12),Z6858,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u7 Z1145 7),(R Z2241 u123 123),Z3776⟩,⟨⟨(R u71 Z361 71),(R Z7154 u108 108),(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1579 u27 27) u63 63),(R (R Z2505 u108 108) u128 128),(R Z4612 u120 120)⟩,⟨⟨Z650,Z7605,Z650,Z650⟩,Z1822,(R u126 Z2818 126),Z5612⟩,⟨(R Z859 u89 89),(R u71 Z2016 71),Z3443,Z6723⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6751,(R u65 Z20 65),(R u65 Z20 65)⟩,Z976,Z2078,Z3546⟩,⟨⟨Z271,Z6892,Z271,Z271⟩,Z1200,Z2332,Z3866⟩,⟨⟨(R u12 Z453 12),Z7266,(R u12 Z453 12),(R u12 Z453 12)⟩,(R u1 Z1666 1),(R u116 Z2590 116),Z5045⟩,⟨⟨(R u7 Z714 7),(R Z7759 u108 108),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1893,(R (R (R u57 Z2948 57) u58 58) u61 61),Z5670⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6789 u108 108),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1067,(R u121 Z2128 121),Z3649⟩,⟨⟨(R u7 Z314 7),Z6918,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R u90 Z1340 90) u94 94) u122 122),(R u126 Z2394 126),Z4206⟩,⟨⟨(R u12 Z551 12),Z7398,(R u12 Z551 12),(R u12 Z551 12)⟩,Z1735,Z2652,(R Z5170 u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z7850 u108 108),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1956,(R u64 (R u62 Z3277 62) 64),Z5781⟩⟩,⟨⟨⟨Z87,Z6824,Z87,Z87⟩,(R Z1123 u94 94),Z2198,Z3713⟩,⟨⟨(R u71 Z332 71),Z7042,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1458,Z2454,Z4486⟩,⟨⟨Z599,Z7496,Z599,Z599⟩,Z1791,Z2757,Z5519⟩,⟨(R Z809 u76 76),(R u7 Z1986 7),Z3375,Z5841⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z6864,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R u71 Z1158 71),(R u12 Z2251 12),Z3801⟩,⟨⟨(R u71 Z365 71),Z7191,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u127 (R u91 Z1597 91) 127),(R u57 Z2518 57),(R Z4664 u120 120)⟩,⟨⟨Z654,(R Z7623 u108 108),Z654,Z654⟩,Z1829,Z2848,(R Z5622 u120 120)⟩,⟨Z897,(R u71 Z2022 71),Z3454,Z6731⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6757,(R u65 Z25 65),(R u65 Z25 65)⟩,Z987,Z2083,Z3591⟩,⟨⟨Z289,Z6896,Z289,Z289⟩,Z1210,(R Z2344 u125 125),(R Z3903 u84 84)⟩,⟨⟨(R u90 Z485 90),(R Z7274 u108 108),(R u90 Z485 90),(R u90 Z485 90)⟩,(R u65 Z1694 65),(R u116 Z2602 116),(R Z5071 u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z7804 u108 108),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1905,(R u57 Z3021 57),Z5715⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6799,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1074,(R (R Z2161 u46 46) u58 58),Z3666⟩,⟨⟨(R u71 Z319 71),(R Z6955 u108 108),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u91 Z1384 91),(R Z2425 u63 63),Z4248⟩,⟨⟨(R u12 Z555 12),(R Z7419 u108 108),(R u12 Z555 12),(R u12 Z555 12)⟩,Z1752,(R u116 Z2700 116),Z5237⟩,⟨(R u12 Z770 12),Z1966,Z3318,Z5794⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6834,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1128 u94 94),Z2226,Z3737⟩,⟨⟨(R u7 Z337 7),(R Z7064 u108 108),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1487,Z2463,Z4548⟩,⟨⟨Z621,(R Z7518 u108 108),Z621,Z621⟩,Z1805,(R Z2767 u125 125),Z5582⟩,⟨(R u1 Z817 1),(R u7 Z1993 7),Z3385,(R Z5850 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6874 u108 108),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u71 Z1167 71),Z2256,Z3809⟩,⟨⟨(R u71 Z369 71),Z7199,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1612,(R u121 Z2542 121),(R Z4722 u120 120)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z7690,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1845,(R u127 Z2862 127),Z5630⟩,⟨(R u90 Z910 90),Z2042,Z3500,Z6735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18418 ok18418)
