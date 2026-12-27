import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s41854 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260687) (lf 6494001588452941152268) (lf 90117)) (node (lf 14966579351) (lf 117660226895883) (lf 14966579351) (lf 14966579351)) (node (lf 1532061) (lf 8486313016404165951532) (lf 1532061) (lf 1532061)) (node (lf 69825364451359) (lf 1080987063388209224) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 92918464454789) (lf 3408193) (lf 7010456384819777716246) (lf 92918464454789)) (node (lf 88859811120685952419553286) (lf 1144039658134208523) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1026937276495052932) (lf 819754093060210740) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 1080983771698561114) (lf 15369543845) (lf 15369543845))) (node (node (lf 3288473609) (lf 3162479) (lf 7969849208440028119066) (lf 3288473609)) (node (lf 59926672416805) (lf 8265060165114212745244) (lf 59926672416805) (lf 59926672416805)) (node (lf 114362968211596) (lf 9372026952319524274228) (lf 114362968211596) (lf 114362968211596)) (node (lf 62129856929895) (lf 936845487771353136) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14563844233) (lf 117659019599912) (lf 8191210143922015158310) (lf 14563844233)) (node (lf 12282405043) (lf 837761894499958824) (lf 12282405043) (lf 12282405043)) (node (lf 12544308436063486623812) (lf 1080966172667084858) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 135255098540210) (lf 7674638242969750470664) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 1204359) (lf 3375389) (lf 7305766414088694906892) (lf 1204359)) (node (lf 3422871587) (lf 14362402888) (lf 3422871587) (lf 3422871587)) (node (lf 140200551833775) (lf 8264979109117012951084) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202699612319) (lf 8634031101774372962380) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 81000833945388945089052676) (lf 3162443) (lf 7674638250666331865110) (lf 81000833945388945089052676)) (node (lf 1384489) (lf 8412471988117571960860) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 918833285130944564) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 1144046261109768304) (lf 16577781927) (lf 16577781927))) (node (node (lf 1204243) (lf 3539315) (lf 7010528447911373914144) (lf 1204243)) (node (lf 1433647) (lf 8855419025868775440412) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 1053942375476953142) (lf 13893198023) (lf 13893198023)) (node (lf 140203907735783) (lf 5460866824533992112136) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 120407060603027) (lf 1144006673658003496) (lf 7969849217236121141290) (lf 120407060603027)) (node (lf 99517816152213) (lf 1144006672785145896) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881943) (lf 1080981570796257338) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781943) (lf 7969885227341442498568) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483134469) (lf 3260711) (lf 6272586620770541846548) (lf 2483134469)) (node (lf 55528357437477) (lf 1080976068271767563) (lf 55528357437477) (lf 55528357437477)) (node (lf 5033746499) (lf 8633995055385167888428) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401054597152) (lf 8634112166567665778764) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 385041) (lf 3539285) (lf 8191327228716233981974) (lf 385041)) (node (lf 11342766217) (lf 963869286773194780) (lf 11342766217) (lf 11342766217)) (node (lf 99740291233317385855918090) (lf 963886880570114100) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1974501) (lf 8855473108646722584676) (lf 1974501) (lf 1974501))) (node (node (lf 46732801187861) (lf 3473791) (lf 8781650066171335786528) (lf 46732801187861)) (node (lf 12819226795) (lf 7822194198753371848744) (lf 12819226795) (lf 12819226795)) (node (lf 101553901283135817486237712) (lf 1026938374999277622) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1974385) (lf 6493947543058389352456) (lf 1974385) (lf 1974385))) (node (node (lf 1279039888305635340) (lf 837768490630152203) (lf 7969885249331675054128) (lf 1279039888305635340)) (node (lf 105015642742935) (lf 1008923975550238760) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 954875276826345544) (lf 1777753) (lf 1777753)) (node (lf 140204310388959) (lf 7453151215494289850380) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 73735) (lf 3309873) (lf 8191093040436098662420) (lf 73735)) (node (lf 125905424130181) (lf 128657222615051) (lf 125905424130181) (lf 125905424130181)) (node (lf 55531042054213) (lf 1144031964640034860) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 8634085149367948017748) (lf 15369789635) (lf 15369789635))) (node (node (lf 1302667) (lf 3490145) (lf 7010528444612839030810) (lf 1302667)) (node (lf 129204227498147) (lf 9371765730346996776988) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921925) (lf 8486484157588052852788) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857656139978) (lf 882786899080019988) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1252030385236402182) (lf 1008892084880637963) (lf 7969930278730879074340) (lf 1252030385236402182)) (node (lf 132503030833297) (lf 8486313014205142695976) (lf 132503030833297) (lf 132503030833297)) (node (lf 5704933395) (lf 8634103147273783115830) (lf 5704933395) (lf 5704933395)) (node (lf 974947) (lf 8191093033839028895752) (lf 974947) (lf 974947))) (node (node (lf 4228128799) (lf 837769590141796363) (lf 8781623061066245931070) (lf 4228128799)) (node (lf 11585104751532957909034) (lf 8486529186987256873000) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696389844703002650) (lf 1144030862041055304) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3350935) (lf 7453178237092054122508) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3227925) (lf 7305676342096147333132) (lf 155659)) (node (lf 6509830173) (lf 1053944576715079738) (lf 6509830173) (lf 6509830173)) (node (lf 102266662387868) (lf 6863008545114027376684) (lf 102266662387868) (lf 102266662387868)) (node (lf 12913288357382577569822) (lf 1080989262411497544) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 1138699) (lf 3178821) (lf 7674566193072293806102) (lf 1138699)) (node (lf 127004935774371) (lf 1144042956669141003) (lf 127004935774371) (lf 127004935774371)) (node (lf 12027628456416746422278) (lf 8043600170231632674868) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 65428391780423) (lf 1053965472469172320) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 5436219409) (lf 3342703) (lf 7674737332057157451802) (lf 5436219409)) (node (lf 11068532857727317475340) (lf 963886878959501340) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6376005711) (lf 8264979114614571089974) (lf 6376005711) (lf 6376005711)) (node (lf 62129856897071) (lf 972881980969123902) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 118757994446996) (lf 1026913083077722152) (lf 7969876236634862157862) (lf 118757994446996)) (node (lf 12550856883) (lf 8633913988392851816488) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530437) (lf 8043699252721969889338) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 7231979435594699227144) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335435) (lf 3490077) (lf 8191210129628363997196) (lf 1335435)) (node (lf 11476967587) (lf 125353386082376) (lf 11476967587) (lf 11476967587)) (node (lf 1144019321196298398) (lf 954857684640268332) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9371954918371161129118) (lf 1026938376475672652) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 112710479126669) (lf 3391821) (lf 7969849206241004863510) (lf 112710479126669)) (node (lf 3288670247) (lf 9371702679952213475356) (lf 3288670247) (lf 3288670247)) (node (lf 44535120453641) (lf 1008905279020531764) (lf 44535120453641) (lf 44535120453641)) (node (lf 127008828350631) (lf 9371999951612480929882) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10134659219) (lf 3219847) (lf 7674638256163890004000) (lf 10134659219)) (node (lf 7449485359) (lf 8486529180390187106332) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 8265060179407863906358) (lf 16040714439) (lf 16040714439)) (node (lf 140203773485287) (lf 6272523563778688778248) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 120409073868947) (lf 94567328710700) (lf 8781587021274110623786) (lf 120409073868947)) (node (lf 3691405351) (lf 8412634124301227360296) (lf 3691405351) (lf 3691405351)) (node (lf 122609976631447) (lf 8855419042361449857082) (lf 122609976631447) (lf 122609976631447)) (node (lf 1040507) (lf 8781587002582412951560) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630814725) (lf 3195179) (lf 7674539170375017906196) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 981901273039798283) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161584323) (lf 8265096202707324796972) (lf 14161584323) (lf 14161584323)) (node (lf 123709622460577) (lf 981902380738756692) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 385035) (lf 3440987) (lf 6493974574551758274586) (lf 385035)) (node (lf 11879653513) (lf 8633886960198017777692) (lf 11879653513) (lf 11879653513)) (node (lf 129206509478091) (lf 8486457135990288580660) (lf 129206509478091) (lf 129206509478091)) (node (lf 131956832239784) (lf 9372026978707803340900) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 14295408787) (lf 756690501989793803) (lf 8191102056431446442020) (lf 14295408787)) (node (lf 16040583343) (lf 8412490009113151242280) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353741) (lf 1144031965311123510) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722499121) (lf 6493974564656153624584) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88521223397517) (lf 918833285130780683) (lf 7674728344649111994430) (lf 88521223397517)) (node (lf 855784546461073558) (lf 1080981569588297768) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564384981) (lf 1026932871938015304) (lf 14564384981) (lf 14564384981)) (node (lf 140204243271902) (lf 8781316788803793485836) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1122439) (lf 3522869) (lf 7674638249566820237332) (lf 1122439)) (node (lf 6641602578041397330052) (lf 139652339056651) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926090784102505085681668) (lf 8412724198492798189612) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 8634103163766457532500) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433735) (lf 3424613) (lf 7674611231267590848538) (lf 1433735)) (node (lf 129205167022243) (lf 8855274910680699322396) (lf 129205167022243) (lf 129205167022243)) (node (lf 12249124497688531386436) (lf 8412724202890844700724) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1071985919098699946) (lf 765699905435287584) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14429905047) (lf 1053928084040663068) (lf 7674611237864660615206) (lf 14429905047)) (node (lf 8855234388183685070992) (lf 6863008542915004121128) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698586323) (lf 8855473083357955145782) (lf 14698586323) (lf 14698586323)) (node (lf 1007699) (lf 7231871349203642138632) (lf 1007699) (lf 1007699))) (node (node (lf 6375596059) (lf 954863182198259723) (lf 8781541999571487998020) (lf 6375596059)) (node (lf 12819325107) (lf 8634112146776456478760) (lf 12819325107) (lf 12819325107)) (node (lf 122610245066907) (lf 126458199326792) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 6051252709085342334988) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548883) (lf 3277079) (lf 8781415867995595816972) (lf 548883)) (node (lf 15100813469) (lf 112155286896647) (lf 15100813469) (lf 15100813469)) (node (lf 8523341879) (lf 8043600165833586163756) (lf 8523341879) (lf 8523341879)) (node (lf 123710025195679) (lf 1144040757645852744) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 614411) (lf 3211591) (lf 7305658333195195957270) (lf 614411)) (node (lf 100617059360931) (lf 6641584557038233780252) (lf 100617059360931) (lf 100617059360931)) (node (lf 12027736546106338197510) (lf 8633895980591412068404) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13208400242012121219110) (lf 1053967671492427876) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 14026940557) (lf 3457393) (lf 6125057710773940551712) (lf 14026940557)) (node (lf 11611234469) (lf 981902376980660252) (lf 11611234469) (lf 11611234469)) (node (lf 7449731147) (lf 8855274924974350483510) (lf 7449731147) (lf 7449731147)) (node (lf 110620845065368920025317422) (lf 936856482484977732) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269787) (lf 1035920282600914984) (lf 8191246172719034187814) (lf 1269787)) (node (lf 12550824083) (lf 954855485617012776) (lf 12550824083) (lf 12550824083)) (node (lf 118761551708308) (lf 963886880972767290) (lf 118761551708308) (lf 118761551708308)) (node (lf 2089207) (lf 8191210127429340741640) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1597603) (lf 3244321) (lf 8191246158425383026700) (lf 1597603)) (node (lf 12013854883) (lf 128651921014856) (lf 12013854883) (lf 12013854883)) (node (lf 516145) (lf 1026915279751938092) (lf 516145) (lf 516145)) (node (lf 53332690018385) (lf 8412724216084984234060) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112711552966797) (lf 3211601) (lf 7674728322658879438870) (lf 112711552966797)) (node (lf 26940786647049) (lf 7822194192156302082076) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166948361) (lf 1080962874132201524) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805189808295) (lf 9371972933313251541088) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403111059) (lf 3441021) (lf 7305766425083811184672) (lf 10403111059)) (node (lf 4228243495) (lf 8634112140179386712092) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192783) (lf 8043735279319965663286) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773452495) (lf 5903633718300100444168) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 8043618171440365453450) (lf 981879282806915083) (lf 7674701315354766327856) (lf 8043618171440365453450)) (node (lf 3691307031) (lf 8043735271623384268840) (lf 3691307031) (lf 3691307031)) (node (lf 135804653068439) (lf 8855446063959214129210) (lf 135804653068439) (lf 135804653068439)) (node (lf 1007725) (lf 5903624713299868942348) (lf 1007725) (lf 1007725)))) (node (node (node (lf 13221568645) (lf 3326251) (lf 6493974571253223391252) (lf 13221568645)) (node (lf 125905424130211) (lf 119861129461771) (lf 125905424130211) (lf 125905424130211)) (node (lf 15235342531) (lf 8855392013067104190508) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976446263456) (lf 1053959974776815700) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 647199) (lf 3162463) (lf 7453205266386399789082) (lf 647199)) (node (lf 32438613270563) (lf 819740898920677404) (lf 32438613270563) (lf 32438613270563)) (node (lf 129207314800843) (lf 981902378591273012) (lf 129207314800843) (lf 129207314800843)) (node (lf 109412288176133265261609002) (lf 855758703843328008) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 12147925125) (lf 819740897712504843) (lf 8191147092427720228900) (lf 12147925125)) (node (lf 3288703017) (lf 9371720700947792756776) (lf 3288703017) (lf 3288703017)) (node (lf 1080987069898670284) (lf 8634058111277509328950) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1657386792661942320) (lf 7674566185375712411656) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 88521223348365) (lf 981883680853491723) (lf 7674737351848366751806) (lf 88521223348365)) (node (lf 1107989974220062870) (lf 8486484150990983086120) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272277) (lf 1144026463994478664) (lf 15101272277) (lf 15101272277)) (node (lf 1148553160883421374) (lf 5903651734897633214476) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1122313) (lf 3359035) (lf 7305793440084505690132) (lf 1122313)) (node (lf 8412526040113556504708) (lf 1144034160575987723) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182403) (lf 8634103141776224976940) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 8855473099850629562452) (lf 1876069) (lf 1876069))) (node (node (lf 1695919) (lf 3359079) (lf 7010555466210603302938) (lf 1695919)) (node (lf 8633913990596238000266) (lf 117658213744668) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724082885) (lf 9371954894725486215220) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742765) (lf 792723702625468452) (lf 7315742765) (lf 7315742765))) (node (node (lf 10805764245) (lf 810740295393411083) (lf 7453277330577507614758) (lf 10805764245)) (node (lf 1466419) (lf 963870387090145320) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 9372026953419035902006) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 8191102041038283653128) (lf 679987) (lf 679987))) (node (node (lf 10805829787) (lf 1008906378532012043) (lf 7969930297422576746566) (lf 10805829787)) (node (lf 12550824091) (lf 9371999924124690235432) (lf 12550824091) (lf 12550824091)) (node (lf 122060489244826) (lf 1008926169741606984) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178765) (lf 7010483400919983849484) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3244315) (lf 7969786150348663422988) (lf 1138821)) (node (lf 1335331) (lf 116553870278663) (lf 1335331) (lf 1335331)) (node (lf 105015911309471) (lf 9371765739143089799212) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245099727) (lf 963886882180726860) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1663115) (lf 3342663) (lf 7010528442413815775254) (lf 1663115)) (node (lf 8486285992611741450374) (lf 7527028272577902870556) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035941177349128326) (lf 963872586918740020) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577847527) (lf 1080990368768327782) (lf 16577847527) (lf 16577847527))) (node (node (lf 11879587985) (lf 3359091) (lf 7010510433512864399392) (lf 11879587985)) (node (lf 97318390243469) (lf 1080981568782991388) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 981884780365283382) (lf 14027448523) (lf 14027448523)) (node (lf 132507192090855) (lf 972891876976427088) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 85231410240267290920763402) (lf 1080956278606266408) (lf 7969786166841337839658) (lf 85231410240267290920763402)) (node (lf 3557072917) (lf 1026913080728682536) (lf 3557072917) (lf 3557072917)) (node (lf 122610110882003) (lf 8855392020763685584954) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783975) (lf 7969876220142187741192) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 8781650055176219508748) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 117661435002891) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175926021586976) (lf 1144008871808401452) (lf 175926021586976) (lf 175926021586976)) (node (lf 1585320401457315920) (lf 8486529206778466173004) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7527046286980976582794) (lf 3391829) (lf 7969885235038023893014) (lf 7527046286980976582794)) (node (lf 92919941079177) (lf 8633850931400998748188) (lf 92919941079177) (lf 92919941079177)) (node (lf 58829979623499) (lf 8412634130898297126964) (lf 58829979623499) (lf 58829979623499)) (node (lf 15504023721) (lf 8855491120846208843872) (lf 15504023721) (lf 15504023721))) (node (node (lf 14161240211) (lf 3359103) (lf 8781505950983259668512) (lf 14161240211)) (node (lf 11879702695) (lf 9372026939125384740892) (lf 11879702695) (lf 11879702695)) (node (lf 62127843418129) (lf 8634031089679745056822) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855513644349823500462) (lf 7305586267904576503816) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143888236557) (lf 1080958476085461003) (lf 7305793455477668479024) (lf 18143888236557)) (node (lf 65425170161703) (lf 8634031081983163662376) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798002144061571222) (lf 9371972912422530613306) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14093884496544902529118) (lf 6493920523659648335884) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074183301) (lf 3506477) (lf 7674566191972782178324) (lf 11074183301)) (node (lf 95119098552453) (lf 125358687969380) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 1026938374328188972) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 8486484175180238897236) (lf 7181475939) (lf 7181475939))) (node (node (lf 1187975) (lf 3375457) (lf 7010510430214329516058) (lf 1187975)) (node (lf 90068884478223274941366282) (lf 8264961085922410414108) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478226456714) (lf 1053959972629332020) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411962059) (lf 855760903269236748) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7822230220957683957892) (lf 918820090991050763) (lf 8781505953182282924068) (lf 7822230220957683957892)) (node (lf 7583703057) (lf 963869287578501160) (lf 7583703057) (lf 7583703057)) (node (lf 1080987069898653840) (lf 8486511180285328752694) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507191877809) (lf 7231862342004387381256) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 720662262378037388) (lf 1053941275965161483) (lf 7969930293024530235454) (lf 720662262378037388)) (node (lf 434217) (lf 8486511172588747358248) (lf 434217) (lf 434217)) (node (lf 1794139) (lf 1026937269984591944) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 6493947545257412608012) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760605864921497911300) (lf 3506491) (lf 7674755343157132083220) (lf 79791760605864921497911300)) (node (lf 56628540203047) (lf 1144037459110920203) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377182341) (lf 8855473077860397006892) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076771388835266596) (lf 9372026969911710318676) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 2214731789) (lf 3391851) (lf 8191147086930162090010) (lf 2214731789)) (node (lf 26941055131661) (lf 1035913683047874588) (lf 26941055131661) (lf 26941055131661)) (node (lf 114362968260804) (lf 9371972909123995729972) (lf 114362968260804) (lf 114362968260804)) (node (lf 7315693645) (lf 882798993707925546) (lf 7315693645) (lf 7315693645))) (node (node (lf 14563942551) (lf 92368037019688) (lf 7231979452087373643814) (lf 14563942551)) (node (lf 3557187603) (lf 8486322021404397453352) (lf 3557187603) (lf 3557187603)) (node (lf 8043744303020015894674) (lf 981886979388538938) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023603) (lf 7010555456314998652936) (lf 2023603) (lf 2023603))) (node (node (lf 10671579287) (lf 1080963973643681803) (lf 8191327260602071187536) (lf 10671579287)) (node (lf 102816351084699) (lf 963869287846936620) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 1080983764853276744) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 8781370831999322030092) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155653) (lf 3293455) (lf 7010510422517748121612) (lf 155653)) (node (lf 14966841503) (lf 981886979388424203) (lf 14966841503) (lf 14966841503)) (node (lf 1482925) (lf 8633886968994110799916) (lf 1482925) (lf 1482925)) (node (lf 12913153249393756454942) (lf 1144037459110920264) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 11342520453) (lf 3473729) (lf 7010483406417541988374) (lf 11342520453)) (node (lf 88859811120685952352403462) (lf 1080990363466727526) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 7527091336166825705524) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909249589412) (lf 1144034166481862746) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 5435957257) (lf 3260783) (lf 8191210137324945391642) (lf 5435957257)) (node (lf 11068262641749675245580) (lf 8412634117704157593628) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1695823) (lf 837769591081353270) (lf 1695823) (lf 1695823)) (node (lf 69826572574827) (lf 1071953476190060592) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14563942537) (lf 981877083783626763) (lf 8781505954281794551846) (lf 14563942537)) (node (lf 12550840499) (lf 7822257249148155150376) (lf 12550840499) (lf 12550840499)) (node (lf 12544308436063486623764) (lf 1144016568389795898) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958565) (lf 7969786148149640167432) (lf 958565) (lf 958565)))) (node (node (node (lf 1335431) (lf 3391773) (lf 7453340366678639755276) (lf 1335431)) (node (lf 6644097059) (lf 119856096297032) (lf 6644097059) (lf 6644097059)) (node (lf 140200551833759) (lf 8633913990591875072044) (lf 140200551833759) (lf 140200551833759)) (node (lf 9371954918371161194702) (lf 8855392030659290234956) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 81000834017446539126980612) (lf 3195211) (lf 7969786155846221561878) (lf 81000834017446539126980612)) (node (lf 26940786663461) (lf 8486258964412544385052) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166964805) (lf 954862082686779444) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 8486529214475047567450) (lf 15503777959) (lf 15503777959))) (node (node (lf 1543675923) (lf 3252619) (lf 7010555469509138186272) (lf 1543675923)) (node (lf 3288719403) (lf 8412724189696705167388) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 1080963973643829302) (lf 14966972619) (lf 14966972619)) (node (lf 132507192058031) (lf 5682227753418909384712) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 120409073885339) (lf 810742494416699403) (lf 8781505956480817807402) (lf 120409073885339)) (node (lf 12148056213) (lf 7822338313941447966760) (lf 12148056213) (lf 12148056213)) (node (lf 135804250415303) (lf 1144031965579558970) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 8191246156226359771144) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 7010456383720266088468) (lf 4630618117)) (node (lf 55528894308389) (lf 117661972357204) (lf 55528894308389) (lf 55528894308389)) (node (lf 5570617411) (lf 8855355984270085161004) (lf 5570617411) (lf 5570617411)) (node (lf 123710025179345) (lf 8855473095452583051340) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 647185) (lf 3277145) (lf 6051252716781923729434) (lf 647185)) (node (lf 97318121808009) (lf 8264952078723155656732) (lf 97318121808009) (lf 97318121808009)) (node (lf 99740291233317385788735498) (lf 8043735278220454035508) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175112361) (lf 9371981942711529554020) (lf 16175112361) (lf 16175112361))) (node (node (lf 10182836931262867980292) (lf 3506559) (lf 6494001601647080685604) (lf 10182836931262867980292)) (node (lf 16040452267) (lf 963864889531924520) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461298454544) (lf 1035945574254034998) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856946257) (lf 7674539163777948139528) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1279038238836817932) (lf 98960878764039) (lf 8781650074967428808752) (lf 1279038238836817932)) (node (lf 135802505322663) (lf 1026938374059753512) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332425) (lf 117661435002952) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310388927) (lf 7674512144379207122956) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 188423) (lf 3391797) (lf 6494019607249497178132) (lf 188423)) (node (lf 125906229502117) (lf 131955757736048) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 8412697176895033917484) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 8855446078252865290324) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433739) (lf 3514795) (lf 7231889373497756303386) (lf 1433739)) (node (lf 129205167038635) (lf 837755297430192156) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 8634058110177997701172) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857656139946) (lf 855766400424722454) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 12282159251) (lf 1026906483658555403) (lf 8191291207615796346916) (lf 12282159251)) (node (lf 132503030800529) (lf 8633886966795087544360) (lf 132503030800529) (lf 132503030800529)) (node (lf 6107586627) (lf 8855464076158700388406) (lf 6107586627) (lf 6107586627)) (node (lf 974931) (lf 6272640657369000624136) (lf 974931) (lf 974931))) (node (node (lf 6375612447) (lf 100064618414134) (lf 7674737355146901635140) (lf 6375612447)) (node (lf 11585104751532957909018) (lf 8634103139577201721384) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696389844702937114) (lf 119861129461832) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3482023) (lf 7674539165976971395084) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286731) (lf 3162391) (lf 7453250294686092181516) (lf 286731)) (node (lf 10625756950164884652048) (lf 1080966172666970123) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1564735) (lf 819749695013699628) (lf 1564735) (lf 1564735)) (node (lf 123710025195735) (lf 1144039658134208584) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 106507) (lf 3195205) (lf 6125057705276382412822) (lf 106507)) (node (lf 100617059377319) (lf 1144046255808168048) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217785703672605851654) (lf 8264961099116549947444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 1080987070233444448) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9731940489) (lf 3375473) (lf 8191246166121964421146) (lf 9731940489)) (node (lf 11068532859376786243596) (lf 8412670146501176623132) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449747535) (lf 8412553067204515938358) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574767) (lf 999903578733396030) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118757323341960) (lf 1026913080728420363) (lf 8191237165519779430438) (lf 118757323341960)) (node (lf 12282388643) (lf 8855274917277769089064) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 8412634134196832010298) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800679) (lf 7305766411889671651336) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597579) (lf 3522845) (lf 8781505939988143390732) (lf 1597579)) (node (lf 12013838499) (lf 125351037042699) (lf 12013838499) (lf 12013838499)) (node (lf 1144019321196232862) (lf 117659287486508) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9371954918370892693662) (lf 1035945575730430028) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 112711552868493) (lf 3457357) (lf 8191210135125922136086) (lf 112711552868493)) (node (lf 26940786663433) (lf 6641602571436743295004) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933166964745) (lf 1026919677798449204) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805726941383) (lf 8486529217773582450784) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10403094675) (lf 3375485) (lf 7969786161343779700768) (lf 10403094675)) (node (lf 3154468903) (lf 8634103132980131954716) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 8412634131997808754742) (lf 16040845519) (lf 16040845519)) (node (lf 131407411994799) (lf 6493884492663606050824) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 6862900449933387776138) (lf 918828887084204043) (lf 7231979457584931782704) (lf 6862900449933387776138)) (node (lf 3691405335) (lf 8633995053186144632872) (lf 3691405335) (lf 3691405335)) (node (lf 118211661586583) (lf 9371927876426256826426) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007723) (lf 8191327221019652587528) (lf 1007723) (lf 1007723)))) (node (node (node (lf 9463472261) (lf 3244331) (lf 6051252713483388846100) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 1035944471588290644) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15235326147) (lf 8412670155297269645356) (lf 15235326147) (lf 15235326147)) (node (lf 123709958062288) (lf 1008923978503028820) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 647179) (lf 3473755) (lf 7010483408616565243930) (lf 647179)) (node (lf 792726454291169416) (lf 8855247889082935050268) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 120410282221763) (lf 8634031088580233429044) (lf 120410282221763) (lf 120410282221763)) (node (lf 1925227) (lf 8855491124144743727206) (lf 1925227) (lf 1925227))) (node (node (lf 117110136283283) (lf 756690508633669660) (lf 7969759141945038684196) (lf 117110136283283)) (node (lf 8781505959783715651750) (lf 8486276985408123666472) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085556881) (lf 8265123229802647207990) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657386792662171728) (lf 7010483398720960593928) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10805813403) (lf 954862082686615563) (lf 7969876249829001691198) (lf 10805813403)) (node (lf 1107989974220161190) (lf 1144031964371599400) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272279) (lf 1035940071326974024) (lf 15101272279) (lf 15101272279)) (node (lf 140204243271870) (lf 6272568601973985820684) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1237127) (lf 3178809) (lf 8781442893991406600212) (lf 1237127)) (node (lf 8412526040113757855906) (lf 1008926169741606923) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681079912863791333380) (lf 8486511174787770613804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772442819) (lf 8855464092651374805076) (lf 15772442819) (lf 15772442819))) (node (node (lf 1695879) (lf 3457381) (lf 7969759136447480545306) (lf 1695879)) (node (lf 6862972516324592599178) (lf 9371783744745506291740) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124497688531386380) (lf 8486511179185817124916) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584194667) (lf 792721503199559712) (lf 7584194667) (lf 7584194667))) (node (node (lf 100615985488019) (lf 1144000075715018763) (lf 7010555472807673069606) (lf 100615985488019)) (node (lf 1080961229026328720) (lf 819747495990444072) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916739) (lf 9371981917422762115126) (lf 14295916739) (lf 14295916739)) (node (lf 1007667) (lf 7305658325498614562824) (lf 1007667) (lf 1007667))) (node (node (lf 4228112407) (lf 117659959091254) (lf 7969930296323065118788) (lf 4228112407)) (node (lf 12819325099) (lf 8855473075661373751336) (lf 12819325099) (lf 12819325099)) (node (lf 122610245001371) (lf 128657222615112) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 6125039685380314759180) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548899) (lf 3293463) (lf 7231916387398939181068) (lf 548899)) (node (lf 123705863938193) (lf 112159246352456) (lf 123705863938193) (lf 123705863938193)) (node (lf 69823216705591) (lf 8412535047308448284716) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862871) (lf 1080992560946430024) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1155211) (lf 3227975) (lf 7674593214670058078230) (lf 1155211)) (node (lf 127005875298467) (lf 6715371533333206204444) (lf 127005875298467) (lf 127005875298467)) (node (lf 118211393151171) (lf 8855256909476329340980) (lf 118211393151171) (lf 118211393151171)) (node (lf 16040911075) (lf 1080989269256700004) (lf 16040911075) (lf 16040911075))) (node (node (lf 10805715081) (lf 3482023) (lf 6493992592248802672672) (lf 10805715081)) (node (lf 95119232770189) (lf 1008923974744932380) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 918834384642572342) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332567638062) (lf 936856482887630916) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 50031738724379) (lf 1053934680841994280) (lf 8191291208715307974694) (lf 50031738724379)) (node (lf 6863008549520194945170) (lf 117659019051048) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 972894631594852500) (lf 8265096210403906191418) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023655) (lf 8781505937789120135176) (lf 2023655) (lf 2023655)))) (node (node (node (lf 7158066364012550996100) (lf 3326241) (lf 8191291194421656813580) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 128652189450312) (lf 15235080355) (lf 15235080355)) (node (lf 516129) (lf 1035922479140896812) (lf 516129) (lf 516129)) (node (lf 53332690018337) (lf 8486511192379956658252) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 6346382602072256233604) (lf 3244369) (lf 7969876227838769135638) (lf 6346382602072256233604)) (node (lf 2751766537) (lf 963864888726618140) (lf 2751766537) (lf 2751766537)) (node (lf 48933703852041) (lf 1144013269854912564) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870067985174806694) (lf 8634112177562782056544) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013723795) (lf 3473789) (lf 7674701306558673305632) (lf 12013723795)) (node (lf 7449468967) (lf 9371981903129110954012) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 8265096208204882935862) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452463) (lf 6493929528659879837704) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8043618172539877081226) (lf 1008900880973791243) (lf 7969849220534656024624) (lf 8043618172539877081226)) (node (lf 7986405399) (lf 8265096200508301541416) (lf 7986405399) (lf 7986405399)) (node (lf 135804116066455) (lf 9371954898024021098554) (lf 135804116066455) (lf 135804116066455)) (node (lf 208915397509228) (lf 6051198665889813790732) (lf 208915397509228) (lf 208915397509228)))) (node (node (node (lf 10000375941) (lf 3375405) (lf 7010483405318030360596) (lf 10000375941)) (node (lf 125905692565667) (lf 123159664713824) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161633475) (lf 9371900847131911159852) (lf 14161633475) (lf 14161633475)) (node (lf 123709555343520) (lf 1080981572541087828) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 647215) (lf 3277151) (lf 7674566195271317061658) (lf 647215)) (node (lf 58827831877675) (lf 7527091322972686172188) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314768067) (lf 1008923976355545140) (lf 129207314768067) (lf 129207314768067)) (node (lf 109412288176133265261412394) (lf 882780302010253320) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 14295408773) (lf 837755296490422283) (lf 7231979450987862016036) (lf 14295408773)) (node (lf 62125695672361) (lf 6715425583125804515368) (lf 62125695672361) (lf 62125695672361)) (node (lf 1008921229322190992) (lf 8855419040162426601526) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1657386792527724592) (lf 6125057697579801018376) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 10805813397) (lf 1026919677798285323) (lf 7969885257028256448574) (lf 10805813397)) (node (lf 450613) (lf 8855419032465845207080) (lf 450613) (lf 450613)) (node (lf 15101272277) (lf 117661971939400) (lf 15101272277) (lf 15101272277)) (node (lf 3162371) (lf 6051225687487578062860) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40134926016521) (lf 3391803) (lf 7674728321559367811092) (lf 40134926016521)) (node (lf 8412526040113757855876) (lf 1026943867054456843) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125908377247941) (lf 8855464070661142249516) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604257418382426180) (lf 9371981933915436531796) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 7600842271574581133446) (lf 3424615) (lf 7231916395095520575514) (lf 7600842271574581133446)) (node (lf 8633913991695749628042) (lf 981870486714122268) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724082829) (lf 8486529193584326639668) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194661) (lf 882795695173042212) (lf 7584194661) (lf 7584194661))) (node (node (lf 10134659209) (lf 819747494782369803) (lf 7674638259462424887334) (lf 10134659209)) (node (lf 3691421747) (lf 8043600163634562908200) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 918836583665827898) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 8781397851398063046664) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805829783) (lf 1026920777309929483) (lf 8191291226307494019142) (lf 10805829783)) (node (lf 12550758555) (lf 9372026945722454507560) (lf 12550758555) (lf 12550758555)) (node (lf 122060489179290) (lf 1026940568519524424) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195149) (lf 7231844329804901122060) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 8191147079233580695564) (lf 1204357)) (node (lf 2617548835) (lf 116557292929096) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866551) (lf 837764093523214380) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202699612375) (lf 8265096220299510841420) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1155085) (lf 3408201) (lf 7010555464011580047382) (lf 1155085)) (node (lf 8486322021408760414342) (lf 7822176177757792567324) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 8043618184630142189620) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 1144040763551629414) (lf 16040911047) (lf 16040911047))) (node (node (lf 14027071633) (lf 3424627) (lf 7231871362397781671968) (lf 14027071633)) (node (lf 11879686285) (lf 1144031963566293020) (lf 11879686285) (lf 11879686285)) (node (lf 14027448519) (lf 1008906378532159542) (lf 14027448519) (lf 14027448519)) (node (lf 140203907735787) (lf 999913474338046032) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 85232590831888008332066826) (lf 1080956278874701864) (lf 8781442906086034505770) (lf 85232590831888008332066826)) (node (lf 11363716796102272647188) (lf 1035920280117641256) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 119311441748167) (lf 9371900854828492554298) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783959) (lf 8191237149027105013768) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 2483101701) (lf 3162407) (lf 7010438369321756573716) (lf 2483101701)) (node (lf 1351717) (lf 1008918473160097803) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 7822338316140471222316) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315872) (lf 8634103159368411021388) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 7527046286980775231620) (lf 3424597) (lf 8191246163922941165590) (lf 7527046286980775231620)) (node (lf 11342766245) (lf 8855211860285916020764) (lf 11342766245) (lf 11342766245)) (node (lf 58829979639883) (lf 8633995059783214399540) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974503) (lf 9371999954911015813216) (lf 1974503) (lf 1974503))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7305793446681575456800) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 6641602578033813061672) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192777) (lf 8855392018564662329398) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762365821102) (lf 7674521149379438624776) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 15944730714125) (lf 1144008872412823596) (lf 7674728336952530599984) (lf 15944730714125)) (node (lf 105015642841255) (lf 8855392010868080934952) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076770979996205891734) (lf 9371981919621785370682) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093884496544902529086) (lf 7010429357724455305228) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13221666949) (lf 3522861) (lf 7231862348601457147924) (lf 13221666949)) (node (lf 125905692598437) (lf 125358687682571) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042021443) (lf 1035945573582946348) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181492323) (lf 9371927890719907987540) (lf 7181492323) (lf 7181492323))) (node (node (lf 1302673) (lf 3408225) (lf 7674593216869081333786) (lf 1302673)) (node (lf 90068884532266470469812234) (lf 8412535038512355262492) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634058123378647646346) (lf 1080981570393604148) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411962027) (lf 882782501033508876) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10256632915856606773254) (lf 954848888546885643) (lf 7969876235535350530084) (lf 10256632915856606773254)) (node (lf 91882494582086001678942224) (lf 8043591156435308150824) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728595) (lf 8855446061760190873654) (lf 1728595) (lf 1728595)) (node (lf 16174948529) (lf 7305649318299359805448) (lf 16174948529) (lf 16174948529))) (node (node (lf 1302559) (lf 1080962874132037643) (lf 8191291221909447508030) (lf 1302559)) (node (lf 171527438237736) (lf 8634085125178692206632) (lf 171527438237736) (lf 171527438237736)) (node (lf 52232909840411) (lf 1035944469373550664) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 7010456379322219577356) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205152082650513412) (lf 3522875) (lf 8191291198819703324692) (lf 9740205152082650513412)) (node (lf 88858040197222780681601030) (lf 1035953267681312868) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026937276964839618) (lf 8855491092258906521644) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13134604257418382180388) (lf 1008926177660502106) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 3288473613) (lf 3441003) (lf 7231979445490303877146) (lf 3288473613)) (node (lf 24741897609229) (lf 1053928081825792028) (lf 24741897609229) (lf 24741897609229)) (node (lf 936861435992506508) (lf 8855473082258443518004) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315693613) (lf 882802292242808880) (lf 7315693613) (lf 7315693613))) (node (node (lf 14563860617) (lf 92368305455144) (lf 7305766428382346068006) (lf 14563860617)) (node (lf 3959873587) (lf 8633895973994342301736) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 1026922976333332538) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 7231916385199915925512) (lf 1859795) (lf 1859795))) (node (node (lf 12819095707) (lf 1144014369366392843) (lf 8781623070961850581072) (lf 12819095707)) (node (lf 855786745484361882) (lf 8043591158634331406380) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701915) (lf 1026943867054456904) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162383) (lf 6272631652368769122316) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 286725) (lf 3326223) (lf 8191102043237306908684) (lf 286725)) (node (lf 1318945) (lf 1026922976333217803) (lf 1318945) (lf 1318945)) (node (lf 1482909) (lf 8855247897879028072492) (lf 1482909) (lf 1482909)) (node (lf 105785658228184424664121374) (lf 1035953265466703944) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 11342585993) (lf 3522881) (lf 7231844335302459260950) (lf 11342585993)) (node (lf 96218610196643) (lf 1144040758250029158) (lf 96218610196643) (lf 96218610196643)) (node (lf 1026937276964839556) (lf 7822239241346715402292) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1892455) (lf 1026943874704900192) (lf 1892455) (lf 1892455))) (node (node (lf 3288604689) (lf 3285391) (lf 8781505947684724785178) (lf 3288604689)) (node (lf 11068532859376786292772) (lf 8633995046589074866204) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465227) (lf 7822257256844736544822) (lf 5436465227) (lf 5436465227)) (node (lf 62129856929871) (lf 882809988421550142) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 87970997764232) (lf 1008898681950502923) (lf 7305793449980110340134) (lf 87970997764232)) (node (lf 12148170915) (lf 963872586113433640) (lf 12148170915) (lf 12148170915)) (node (lf 12544308434414017740820) (lf 7822338323837052616762) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958549) (lf 8191147077034557440008) (lf 958549) (lf 958549)))) (node (node (node (lf 1597575) (lf 3440925) (lf 7674701295563557027852) (lf 1597575)) (node (lf 3422904355) (lf 123151745351691) (lf 3422904355) (lf 3422904355)) (node (lf 860289795624386718) (lf 9371783753541599313964) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8265145767599913156766) (lf 9371900864724097204300) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 95117487743109) (lf 3244363) (lf 7305766419586253045782) (lf 95117487743109)) (node (lf 2751782949) (lf 8633832917002489233436) (lf 2751782949) (lf 2751782949)) (node (lf 40136939708425) (lf 117659824357428) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526599) (lf 8855464095949909688410) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1812111379) (lf 3449251) (lf 7231916398394055458848) (lf 1812111379)) (node (lf 3288719399) (lf 8634085118581622439964) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 1144014369366540342) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735759) (lf 5903588682303826657288) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 120407194820755) (lf 819749693805658123) (lf 7674728333653995716650) (lf 120407194820755)) (node (lf 99517749035156) (lf 963882481718231080) (lf 99517749035156) (lf 99517749035156)) (node (lf 119311441649815) (lf 8412697184591615311930) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023641) (lf 7969930263337716285448) (lf 2023641) (lf 2023641)))) (node (node (node (lf 2483200005) (lf 3326247) (lf 7231817312605183361044) (lf 2483200005)) (node (lf 55528894341157) (lf 117661971939339) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 9371864818334892130348) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179297) (lf 8855491109851092566092) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 90119) (lf 3359067) (lf 6125039693076896153626) (lf 90119)) (node (lf 11879653541) (lf 8412526031313100505116) (lf 11879653541) (lf 11879653541)) (node (lf 113813212455107) (lf 8265096207105371308084) (lf 113813212455107) (lf 113813212455107)) (node (lf 1876137) (lf 8855491123045232099428) (lf 1876137) (lf 1876137))) (node (node (lf 10182981046450943836164) (lf 3539327) (lf 7010510435711887654948) (lf 10182981046450943836164)) (node (lf 12819226791) (lf 8043555127638289121320) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573325) (lf 1053959972763549750) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946225) (lf 6051252706886319079432) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1279039888305586188) (lf 98965106786356) (lf 7305793463174249873470) (lf 1279039888305586188)) (node (lf 135802505322647) (lf 1035945573314510888) (lf 135802505322647) (lf 135802505322647)) (node (lf 1549291054346960968) (lf 981896874993221704) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 140204310257855) (lf 7969660049559096819724) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 319495) (lf 3424565) (lf 7674611227969055965204) (lf 319495)) (node (lf 125905692565637) (lf 131955757547531) (lf 125905692565637) (lf 125905692565637)) (node (lf 55530505150469) (lf 8486484153190006341676) (lf 55530505150469) (lf 55530505150469)) (node (lf 15772475619) (lf 9371954912317672259668) (lf 15772475619) (lf 15772475619))) (node (node (lf 1695883) (lf 3375461) (lf 7305676349792728727578) (lf 1695883)) (node (lf 102816082649251) (lf 7822257242551085383708) (lf 102816082649251) (lf 102816082649251)) (node (lf 42336231399437) (lf 8855419039062914973748) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857655943338) (lf 765696606900404250) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 12282224791) (lf 1026906486276390940) (lf 6494019617145101828134) (lf 12282224791)) (node (lf 797232803100295312) (lf 8855247895680004816936) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107586579) (lf 9371972910223507357750) (lf 6107586579) (lf 6107586579)) (node (lf 974899) (lf 6494001586253917896712) (lf 974899) (lf 974899))) (node (node (lf 2080595991) (lf 100064886849590) (lf 7969885260326791331908) (lf 2080595991)) (node (lf 11585104751532957843482) (lf 8855464068462118993960) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12765696388194831515674) (lf 123159664394312) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178761) (lf 8191048000041778364428) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548875) (lf 3211543) (lf 7969759128750899150860) (lf 548875)) (node (lf 10805829789) (lf 1144016568994218042) (lf 10805829789) (lf 10805829789)) (node (lf 4228341815) (lf 7527091331768779194412) (lf 4228341815) (lf 4228341815)) (node (lf 123710025195727) (lf 1053968763756265544) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 221195) (lf 3227973) (lf 7010501420816051503126) (lf 221195)) (node (lf 127005338443943) (lf 1144046255204073483) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736542807803314182) (lf 8412535051706494795828) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 65427854647335) (lf 1144037465016746080) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 10805715085) (lf 3408241) (lf 8191291202118238208026) (lf 10805715085)) (node (lf 97318390292645) (lf 8486457122796149047324) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 8486340043499488362550) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324327) (lf 1071961172771455038) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 118757994446984) (lf 1026913083346157608) (lf 7674737338654227218470) (lf 118757994446984)) (node (lf 12282388627) (lf 9371783751342576058408) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 8855355991966666555450) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800631) (lf 7674701293364533772296) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1335443) (lf 3178785) (lf 7674728317161321299980) (lf 1335443)) (node (lf 15235063971) (lf 125353654517832) (lf 15235063971) (lf 15235063971)) (node (lf 1144019320927797406) (lf 981879282807144492) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9371950412022486253726) (lf 1080981572004216908) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 112710479093893) (lf 3490125) (lf 8781505945485701529622) (lf 112710479093893)) (node (lf 2751782921) (lf 6715389547731715719196) (lf 2751782921) (lf 2751782921)) (node (lf 48933703852101) (lf 1035926877187407924) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805726941351) (lf 8634103170363527299168) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 12013707411) (lf 3391869) (lf 8191147090228696973344) (lf 12013707411)) (node (lf 4228243499) (lf 8855464061865049227292) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 8855355989767643299894) (lf 1712209) (lf 1712209)) (node (lf 140203773485263) (lf 5682263782215928414216) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 8043492070650799079562) (lf 117659287257099) (lf 7305766433879904206896) (lf 8043492070650799079562)) (node (lf 4228309031) (lf 8855355982071061905448) (lf 4228309031) (lf 4228309031)) (node (lf 135804653068487) (lf 8412724206189379584058) (lf 135804653068487) (lf 135804653068487)) (node (lf 1007707) (lf 5534689831825006821388) (lf 1007707) (lf 1007707)))) (node (node (node (lf 10000343173) (lf 3260715) (lf 6125039689778361270292) (lf 10000343173)) (node (lf 95119098552483) (lf 1053958868151468043) (lf 95119098552483) (lf 95119098552483)) (node (lf 13624729795) (lf 8486457131592242069548) (lf 13624729795) (lf 13624729795)) (node (lf 123709958062240) (lf 1026938377012543572) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 385031) (lf 3490139) (lf 7231844337501482516506) (lf 385031)) (node (lf 1400875) (lf 9371756723147742019612) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 8855392017465150701620) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076604459) (lf 9372026982006338224234) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12147990677) (lf 810733698323546123) (lf 7674638258362913259556) (lf 12147990677)) (node (lf 1450033) (lf 8633850937998068514856) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 8412697182392592056374) (lf 132505178579089) (lf 132505178579089)) (node (lf 1657386792662171696) (lf 7231844327605877866504) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10537361557) (lf 117659824873524) (lf 8191237178713918963774) (lf 10537361557)) (node (lf 1107989974220161174) (lf 8265123222106065813544) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272279) (lf 1053954470104891464) (lf 15101272279) (lf 15101272279)) (node (lf 140204243140798) (lf 7010438364923710062604) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1368199) (lf 3277113) (lf 7969849205141493235732) (lf 1368199)) (node (lf 8412490009117514285188) (lf 1053962166686400523) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747289283) (lf 8634085127377715462188) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442787) (lf 9371972926716181774420) (lf 15772442787) (lf 15772442787))) (node (node (lf 1433759) (lf 3506533) (lf 8191120065332397817882) (lf 1433759)) (node (lf 8633859947400709554314) (lf 918820090991411228) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124496039062568972) (lf 8634085131775761973300) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315742821) (lf 792721503602212896) (lf 7315742821) (lf 7315742821))) (node (node (lf 118209782145171) (lf 774711497837576203) (lf 7231916401692590342182) (lf 118209782145171)) (node (lf 1080961229026295952) (lf 7527091329569755938856) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14295916691) (lf 8855491097756464660534) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 7453232278088559411208) (lf 811091) (lf 811091))) (node (node (lf 6375596055) (lf 117659959124022) (lf 8191291225207982391364) (lf 6375596055)) (node (lf 12819325083) (lf 9371981909726180720680) (lf 12819325083) (lf 12819325083)) (node (lf 120410684874907) (lf 131955757547592) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293449) (lf 6272613637970259607564) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326231) (lf 7305703363693911605260) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 112155286896651) (lf 15100813457) (lf 15100813457)) (node (lf 96114251522628260181950494) (lf 8633895976193365557292) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202833862863) (lf 1144042956669141064) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1269899) (lf 3260743) (lf 7969741119849947774998) (lf 1269899)) (node (lf 127005875364007) (lf 6862945485923151052828) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044291) (lf 9371765743541136310324) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504007367) (lf 1144039664040001636) (lf 15504007367) (lf 15504007367))) (node (node (lf 11879456905) (lf 3506545) (lf 7674584212968361459744) (lf 11879456905)) (node (lf 11611234445) (lf 1026938373254447132) (lf 11611234445) (lf 11611234445)) (node (lf 7449731143) (lf 954863182198407222) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332299202606) (lf 972886379418288198) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 50031738740763) (lf 1053934678895296523) (lf 8781587019075087368230) (lf 50031738740763)) (node (lf 1482805) (lf 981877083783888936) (lf 1482805) (lf 1482805)) (node (lf 117112082825364) (lf 8412670162993851039802) (lf 117112082825364) (lf 117112082825364)) (node (lf 2023639) (lf 7305793433487435923464) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1089541) (lf 3178789) (lf 8781587004781436207116) (lf 1089541)) (node (lf 12013887651) (lf 131950455947336) (lf 12013887651) (lf 12013887651)) (node (lf 4228259873) (lf 1053936877918814252) (lf 4228259873) (lf 4228259873)) (node (lf 53332689952801) (lf 8855446073854818779212) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7526974222789667537028) (lf 3342673) (lf 8191237156723686408214) (lf 7526974222789667537028)) (node (lf 3288670217) (lf 8412490002516081475612) (lf 3288670217) (lf 3288670217)) (node (lf 12101460473106039078920) (lf 7822338320538517733428) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16175128805) (lf 8855473106447699329120) (lf 16175128805) (lf 16175128805))) (node (node (lf 14161207443) (lf 3506557) (lf 7969849211738563002400) (lf 14161207443)) (node (lf 7449600047) (lf 8855491083462813499420) (lf 7449600047) (lf 7449600047)) (node (lf 62127843418185) (lf 8412670160794827784246) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017742) (lf 7010438362724686807048) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1286173) (lf 1035922481355735084) (lf 8191210149419573297200) (lf 1286173)) (node (lf 34638307680295) (lf 8412670153098246389800) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002144061571270) (lf 8634103149472806371386) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089087) (lf 6124985642184786214924) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074117765) (lf 3391789) (lf 7231844334202947633172) (lf 11074117765)) (node (lf 125906229436579) (lf 123159664394251) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235375299) (lf 981902378054402092) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 1144031967324389460) (lf 1859683) (lf 1859683))) (node (node (lf 81605370723245044590002182) (lf 3318163) (lf 6272640667264605274138) (lf 81605370723245044590002182)) (node (lf 58827831861283) (lf 7822239228152575868956) (lf 58827831861283) (lf 58827831861283)) (node (lf 8043708269824413548682) (lf 1026938374865059892) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288167125515646877738) (lf 666609718516678668) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 14295670933) (lf 85766739034123) (lf 7969849213937586257956) (lf 14295670933)) (node (lf 7583703085) (lf 810740296735686696) (lf 7583703085) (lf 7583703085)) (node (lf 1080978823360118928) (lf 9371927874227233570870) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16175194321) (lf 6272631650169745866760) (lf 16175194321) (lf 16175194321))) (node (node (lf 10805813389) (lf 1026919680415924276) (lf 8191246185913173721150) (lf 10805813389)) (node (lf 3691421737) (lf 9371927866530652176424) (lf 3691421737) (lf 3691421737)) (node (lf 1777877) (lf 981901273039798344) (lf 1777877) (lf 1777877)) (node (lf 3187075) (lf 6125012663782550487052) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740061023700435124228) (lf 3440955) (lf 7674737328758622568468) (lf 9740061023700435124228)) (node (lf 1368103) (lf 1053965465221333003) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 9371972904725949218860) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134604257418382426148) (lf 8855491114249139077204) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1187857) (lf 3457383) (lf 7453277323980437848090) (lf 1187857)) (node (lf 1417261) (lf 1008892084880998428) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 8634103146174271488052) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194637) (lf 792727000757698602) (lf 7584194637) (lf 7584194637))) (node (node (lf 14563860629) (lf 837761893560287243) (lf 8191147093527231856678) (lf 14563860629)) (node (lf 3959857203) (lf 8264961092519480180776) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 954865381221662778) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 6494019600652427411464) (lf 2023651) (lf 2023651))) (node (node (lf 12819112095) (lf 1035927978913873974) (lf 8191327255104513048646) (lf 12819112095)) (node (lf 105015911276699) (lf 6715425585324827770924) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410617757850) (lf 1035947767908483144) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244301) (lf 7305631306099873546252) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3293467) (lf 8781442889593360089100) (lf 1335429)) (node (lf 2885984291) (lf 116553870278667) (lf 2885984291) (lf 2885984291)) (node (lf 140200551866543) (lf 7822257251347178405932) (lf 140200551866543) (lf 140200551866543)) (node (lf 122610245099679) (lf 8412670172889455689804) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 42334217805837) (lf 3424585) (lf 7231916392896497319958) (lf 42334217805837)) (node (lf 8486322024707362447494) (lf 963862689703329820) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1035945575865442438) (lf 8264979113515059462196) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040911015) (lf 1080992567791583338) (lf 16040911015) (lf 16040911015))) (node (node (lf 14027202705) (lf 3473779) (lf 7305658338692754096160) (lf 14027202705)) (node (lf 11611185293) (lf 8412697168098940895260) (lf 11611185293) (lf 11611185293)) (node (lf 14966989007) (lf 1026920777310076982) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090831) (lf 1071971068376105040) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 85232590957989897410068490) (lf 1144006673389568040) (lf 7231979454286396899370) (lf 85232590957989897410068490)) (node (lf 12148170917) (lf 1053934678895558696) (lf 12148170917) (lf 12148170917)) (node (lf 119311441748119) (lf 1008923976758198330) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783927) (lf 8781532959386884407304) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630585349) (lf 3211559) (lf 6051225691885624573972) (lf 4630585349)) (node (lf 55528894275619) (lf 1026932874287022156) (lf 55528894275619) (lf 55528894275619)) (node (lf 4765294659) (lf 963882481986666540) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457250336) (lf 8855464088253328293964) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 139275) (lf 3473749) (lf 8191291199919214952470) (lf 139275)) (node (lf 97318121824393) (lf 9371720694350722990108) (lf 97318121824393) (lf 97318121824393)) (node (lf 99739700883462732043010058) (lf 8855355988668131672116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175128745) (lf 9372026976508780085344) (lf 16175128745) (lf 16175128745))) (node (node (lf 1220629) (lf 3408255) (lf 7674728328156437577760) (lf 1220629)) (node (lf 16040468655) (lf 6715389554328785485864) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192721) (lf 9371900852629469298742) (lf 62128917192721) (lf 62128917192721)) (node (lf 9372026984762097385646) (lf 8191029983444245594120) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 18143888187405) (lf 1144008871808172043) (lf 7969876242132420296752) (lf 18143888187405)) (node (lf 105015642841239) (lf 9371900844932887904296) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061472918) (lf 8855491099955487916090) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093884496544902398014) (lf 7231790286609372577804) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221798021) (lf 3178801) (lf 7305649324896429572116) (lf 13221798021)) (node (lf 99517145063557) (lf 125358688002148) (lf 99517145063557) (lf 99517145063557)) (node (lf 46734412161093) (lf 1053959972092461100) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504023779) (lf 8412724220483030745172) (lf 15504023779) (lf 15504023779))) (node (node (lf 1433745) (lf 3440993) (lf 8191102050933888303130) (lf 1433745)) (node (lf 90068884532267569981440010) (lf 8633895967397272535068) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478159274122) (lf 1144031965176905780) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411765419) (lf 1071933684980760588) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1252017190627065862) (lf 117658213384203) (lf 7674737337554715590692) (lf 1252017190627065862)) (node (lf 132503030849709) (lf 8264952085320225423400) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107603027) (lf 9371954895824997842998) (lf 6107603027) (lf 6107603027)) (node (lf 132507124760752) (lf 7674584199774221926408) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 2214846491) (lf 1144013270459334708) (lf 8781587032269226901566) (lf 2214846491)) (node (lf 1531963) (lf 8855446054063609479208) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 1053958868151468104) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260675) (lf 7231817308207136849932) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9740205152083120300038) (lf 3277119) (lf 8781587009179482718228) (lf 9740205152083120300038)) (node (lf 88859811084653856798556166) (lf 1080989262411497483) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 954875284410613892) (lf 9371999926323713490988) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15369789637) (lf 1026940576170016858) (lf 15369789637) (lf 15369789637))) (node (node (lf 5435957261) (lf 3457387) (lf 7305766421785276301338) (lf 5435957261)) (node (lf 59926403964965) (lf 1080949679992668188) (lf 59926403964965) (lf 59926403964965)) (node (lf 114362968260748) (lf 9371981916323250487348) (lf 114362968260748) (lf 114362968260748)) (node (lf 7315497005) (lf 891809491497566256) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805747849) (lf 954855485616750603) (lf 7674701309857208188966) (lf 10805747849)) (node (lf 3959840803) (lf 8855256902879259574312) (lf 3959840803) (lf 3959840803)) (node (lf 46734814781461) (lf 1035930175722291258) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 7305703361494888349704) (lf 1859763) (lf 1859763))) (node (node (lf 14966579355) (lf 102263910105146) (lf 8781650092559614853200) (lf 14966579355)) (node (lf 1532085) (lf 8264952087519248678956) (lf 1532085) (lf 1532085)) (node (lf 69825498701855) (lf 1035951066443415624) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211535) (lf 7969732107153134878732) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 548869) (lf 3195157) (lf 7010528436916257636364) (lf 548869)) (node (lf 6509830175) (lf 1053944574500093963) (lf 6509830175) (lf 6509830175)) (node (lf 1417373) (lf 9371756731943835041836) (lf 1417373) (lf 1417373)) (node (lf 12913288357932668928030) (lf 1053967664244621384) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 756683911430455428) (lf 3547567) (lf 7305631311597431685142) (lf 756683911430455428)) (node (lf 100616656707747) (lf 1080992560946429963) (lf 100616656707747) (lf 100616656707747)) (node (lf 1630279) (lf 963870387895451700) (lf 1630279) (lf 1630279)) (node (lf 56631493189671) (lf 1035951073959657568) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5436088337) (lf 3309935) (lf 7674728324857902694426) (lf 5436088337)) (node (lf 11068532859376786292748) (lf 8855355975473992138780) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5436465223) (lf 963872587052957750) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574823) (lf 936853183950094398) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 972865490509791368) (lf 1008898684836642856) (lf 7674728331454972461094) (lf 972865490509791368)) (node (lf 12148170899) (lf 8264979106917989695528) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486509076) (lf 963882482926190650) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 958517) (lf 8781442887394336833544) (lf 958517) (lf 958517)))) (node (node (node (lf 1204363) (lf 3473693) (lf 7969849200743446724620) (lf 1204363)) (node (lf 11208532131) (lf 125351037042695) (lf 11208532131) (lf 11208532131)) (node (lf 1144019321196298414) (lf 918828887084433452) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 9371954918371161194654) (lf 1008923977966157900) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 112709673787525) (lf 3342667) (lf 7674701301061115166742) (lf 112709673787525)) (node (lf 22542605918217) (lf 8855193845887406506012) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852103) (lf 981883680853655604) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143526567) (lf 9371972930014716657754) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1812127763) (lf 3187075) (lf 7305703374689027883040) (lf 1812127763)) (node (lf 4228259887) (lf 8855446047466539712540) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 7822338321638029361206) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735727) (lf 6051162634893771505672) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 120409073901723) (lf 837764092583575563) (lf 7674737340853250474026) (lf 120409073901723)) (node (lf 1499191) (lf 8265060171711282511912) (lf 1499191) (lf 1499191)) (node (lf 122609976631495) (lf 8634058113476532584506) (lf 122609976631495) (lf 122609976631495)) (node (lf 2015448) (lf 8191291192222633558024) (lf 2015448) (lf 2015448)))) (node (node (node (lf 4630683653) (lf 3162411) (lf 7305604288900155785236) (lf 4630683653)) (node (lf 55528894275589) (lf 117661972389972) (lf 55528894275589) (lf 55528894275589)) (node (lf 13624713411) (lf 963886880033243180) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 9372026965513663807564) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 253963) (lf 3391835) (lf 6272613645666841002010) (lf 253963)) (node (lf 11342749833) (lf 8486313007608072929308) (lf 11342749833) (lf 11342749833)) (node (lf 120410416455883) (lf 8412670159695316156468) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974441) (lf 9371999957110039068772) (lf 1974441) (lf 1974441))) (node (node (lf 12147925139) (lf 9060286475) (lf 7674593222366639472676) (lf 12147925139)) (node (lf 16040452263) (lf 8264916056523206393896) (lf 16040452263) (lf 16040452263)) (node (lf 132505178595533) (lf 1080981570527821878) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856716849) (lf 6125039683181291503624) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88521223397525) (lf 98960878764043) (lf 7453367415764194721854) (lf 88521223397525)) (node (lf 135801968320663) (lf 1053959971824025640) (lf 135801968320663) (lf 135801968320663)) (node (lf 189122443157576) (lf 1008918473160097864) (lf 189122443157576) (lf 189122443157576)) (node (lf 140203773386943) (lf 8191020978444014092300) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 581639) (lf 3506485) (lf 8781415872393642328084) (lf 581639)) (node (lf 125906229436549) (lf 131955757768816) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042021381) (lf 8634058105779951190060) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007363) (lf 8486529211176512684116) (lf 15504007363) (lf 15504007363))) (node (node (lf 1302663) (lf 3391845) (lf 7453250302382673575962) (lf 1302663)) (node (lf 129204361715875) (lf 8412553052910864777244) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535388872717) (lf 9371927873127721943092) (lf 44535388872717) (lf 44535388872717)) (node (lf 129207784521898) (lf 882790197614903322) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14429708439) (lf 1053928081825431563) (lf 7010528451209908797478) (lf 14429708439)) (node (lf 1080961229026328744) (lf 9371756729744811786280) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430150867) (lf 8634112154473037873206) (lf 14430150867) (lf 14430150867)) (node (lf 1007715) (lf 7010510420318724866056) (lf 1007715) (lf 1007715))) (node (node (lf 4228112411) (lf 918834384642424843) (lf 8191246189211708604484) (lf 4228112411)) (node (lf 11585104749883086422042) (lf 9371972902526925963304) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245066955) (lf 125358687682632) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 8781343810401557757964) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286739) (lf 3227927) (lf 8191120057635816423436) (lf 286739)) (node (lf 10805813393) (lf 1144016568389681163) (lf 10805813393) (lf 10805813393)) (node (lf 8523341883) (lf 963870387358580780) (lf 8523341883) (lf 8523341883)) (node (lf 140202833862875) (lf 1080990361923141704) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 352267) (lf 3162439) (lf 7010510428015306260502) (lf 352267)) (node (lf 127005875314855) (lf 6346436651858344083484) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736546106405347334) (lf 8486322028001467220020) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13208400242012121219142) (lf 1035953272982913124) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 11879456909) (lf 3441009) (lf 8781650062872800903194) (lf 11879456909)) (node (lf 11879686315) (lf 8855392004271011168284) (lf 11879686315) (lf 11879686315)) (node (lf 6375989323) (lf 8633913996089433210934) (lf 6375989323) (lf 6375989323)) (node (lf 69826438324303) (lf 891820486613844036) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 118757994430600) (lf 1035920282332479528) (lf 7969885243834116915238) (lf 118757994430600)) (node (lf 12550824099) (lf 918826688061177896) (lf 12550824099) (lf 12550824099)) (node (lf 118761551708356) (lf 9371864826031473524794) (lf 118761551708356) (lf 118761551708356)) (node (lf 7986798647) (lf 7969849198544423469064) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597587) (lf 3211553) (lf 8781532961585907662860) (lf 1597587)) (node (lf 11476983971) (lf 126452897726536) (lf 11476983971) (lf 11476983971)) (node (lf 9371806279240076607646) (lf 1008900880974020652) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1843297) (lf 1144031966787518540) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835717) (lf 3178833) (lf 7305793441184017317910) (lf 112711552835717)) (node (lf 3288670245) (lf 774704902646890524) (lf 3288670245) (lf 3288670245)) (node (lf 44535120437257) (lf 1053941275965325364) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143297191) (lf 8855464099248444571744) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161191059) (lf 3416479) (lf 7231979448788838760480) (lf 14161191059)) (node (lf 7449468971) (lf 9371972895929856196636) (lf 7449468971) (lf 7449468971)) (node (lf 62127843434573) (lf 963886880704331830) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203773485231) (lf 5903624711100845686792) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 8043618172539944263818) (lf 117659288035372) (lf 7453340386469849055280) (lf 8043618172539944263818)) (node (lf 4228309015) (lf 963886879764807720) (lf 4228309015) (lf 4228309015)) (node (lf 122609976533143) (lf 8634085135074296856634) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007675) (lf 5682263784414951669772) (lf 1007675) (lf 1007675)))) (node (node (node (lf 11074084997) (lf 3309867) (lf 6272613642368306118676) (lf 11074084997)) (node (lf 99517145063587) (lf 1144030862041055243) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161600707) (lf 8634031084182186917932) (lf 14161600707) (lf 14161600707)) (node (lf 123709957996704) (lf 1035945576267300948) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 385055) (lf 3539291) (lf 7305631313796454940698) (lf 385055)) (node (lf 32438747504683) (lf 6863008536317934354460) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314784459) (lf 9371900851529957670964) (lf 129207314784459) (lf 129207314784459)) (node (lf 109412288176133265261609034) (lf 792708309462679560) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 14295474325) (lf 810733704162213916) (lf 7969786163542802956324) (lf 14295474325)) (node (lf 7583703087) (lf 8855211866882985787432) (lf 7583703087) (lf 7583703087)) (node (lf 132506252353681) (lf 8486484158687564480566) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510795824) (lf 7305631303900850290696) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10537361549) (lf 117659824193547) (lf 8781532989073698357310) (lf 10537361549)) (node (lf 1107986125593821334) (lf 8412697174696010661928) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777879) (lf 1080976068271767624) (lf 1777879) (lf 1777879)) (node (lf 140203706269886) (lf 7674521151578461880332) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1630343) (lf 3309881) (lf 8781505944386189901844) (lf 1630343)) (node (lf 8412526037914533249156) (lf 1080983764853276683) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840311491) (lf 8855446056262632734764) (lf 125907840311491) (lf 125907840311491)) (node (lf 8634112179769926238370) (lf 8634112170965712289876) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1695903) (lf 3539301) (lf 8781415875692177211418) (lf 1695903)) (node (lf 8633913991695816810634) (lf 954848888547246108) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12249124497688531337228) (lf 8855446060660679245876) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315742797) (lf 882793496149786656) (lf 7315742797) (lf 7315742797))) (node (node (lf 7896026205551422750854) (lf 774711504212951080) (lf 7305703377987562766374) (lf 7896026205551422750854)) (node (lf 1080961228892078224) (lf 7822239234749645635624) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14698602707) (lf 9371999931821271629878) (lf 14698602707) (lf 14698602707)) (node (lf 811059) (lf 7674593206973476683784) (lf 811059) (lf 811059))) (node (node (lf 6375858207) (lf 981884780365135883) (lf 8781623064364780814404) (lf 6375858207)) (node (lf 12550824107) (lf 8855491090059883266088) (lf 12550824107) (lf 12550824107)) (node (lf 122060489244874) (lf 139652339056712) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326217) (lf 6493974566855176880140) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3195163) (lf 7674638245168773726220) (lf 1106053)) (node (lf 1008894837821505680) (lf 112159514787912) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 105015911309487) (lf 8855256905078282829868) (lf 105015911309487) (lf 105015911309487)) (node (lf 140202833862815) (lf 1144046255204073544) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1400971) (lf 3293511) (lf 8191102048734865047574) (lf 1400971)) (node (lf 6715398561535624495238) (lf 756690504137375772) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 963883583311200390) (lf 837768491569725492) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15504007335) (lf 1053968771004055654) (lf 15504007335) (lf 15504007335))) (node (node (lf 14026940553) (lf 3539313) (lf 6494001599448057430048) (lf 14026940553)) (node (lf 11879686309) (lf 1053959971018719260) (lf 11879686309) (lf 11879686309)) (node (lf 7449862223) (lf 117659958575158) (lf 7449862223) (lf 7449862223)) (node (lf 110621361574202983892762670) (lf 972891876573773904) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 50031738707987) (lf 1053934681110429736) (lf 8191327237512327004198) (lf 50031738707987)) (node (lf 3557187621) (lf 1008898681950765096) (lf 3557187621) (lf 3557187621)) (node (lf 118761551593620) (lf 8634031091878768312378) (lf 118761551593620) (lf 118761551593620)) (node (lf 2023607) (lf 7674728314962298044424) (lf 2023607) (lf 2023607)))) (node (node (node (lf 872488965) (lf 3195173) (lf 8781623033578455236620) (lf 872488965)) (node (lf 15235113123) (lf 139647037456456) (lf 15235113123) (lf 15235113123)) (node (lf 401441) (lf 1080958476085690412) (lf 401441) (lf 401441)) (node (lf 53332287299617) (lf 9371954907919625748556) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 7527046280383705464964) (lf 3375445) (lf 7674737329858134196246) (lf 7527046280383705464964)) (node (lf 97318121824421) (lf 8486276978811053899804) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 963882482523537460) (lf 1663051) (lf 1663051)) (node (lf 1892581) (lf 9371981940512506298464) (lf 1892581) (lf 1892581))) (node (node (lf 12013756563) (lf 3539325) (lf 8191210140623480274976) (lf 12013756563)) (node (lf 11879702699) (lf 9371999917527620468764) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192781) (lf 8486457137089800208438) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762366017710) (lf 7231799291609604079624) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 18143888236565) (lf 1053936877918584843) (lf 8781505959779352690736) (lf 18143888236565)) (node (lf 34638307581975) (lf 8486457129393218813992) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 8855464078357723643962) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826438225983) (lf 6272559594774731063308) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 13221601413) (lf 3457325) (lf 7305631310497920057364) (lf 13221601413)) (node (lf 99517413531813) (lf 123159664746592) (lf 99517413531813) (lf 99517413531813)) (node (lf 8338874188302428700867) (lf 1008923975818674220) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040483) (lf 8412697198885266473044) (lf 6913040483) (lf 6913040483))) (node (node (lf 1187979) (lf 3342687) (lf 6494001596149522546714) (lf 1187979)) (node (lf 90067113590792198824411146) (lf 963870386284838940) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634004080183119200394) (lf 1035945574119817268) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 109412288176132714901618730) (lf 666609718919331852) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 117110136283269) (lf 85771235688476) (lf 8191210142822503530532) (lf 117110136283269)) (node (lf 7583703081) (lf 7822230227550390878248) (lf 7583703081) (lf 7583703081)) (node (lf 1080987069898670224) (lf 8412724203990356328502) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175194289) (lf 6493992579054663139336) (lf 16175194289) (lf 16175194289))) (node (node (lf 10537312397) (lf 1035926879402246196) (lf 8781541996272953114686) (lf 10537312397)) (node (lf 450601) (lf 8412724196293774934056) (lf 450601) (lf 450601)) (node (lf 1843417) (lf 1008922871206674504) (lf 1843417) (lf 1843417)) (node (lf 3195139) (lf 6272586616372495335436) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740205138888510980100) (lf 3473723) (lf 7969885233938512265236) (lf 9740205138888510980100)) (node (lf 56628003282983) (lf 1080987063388209163) (lf 56628003282983) (lf 56628003282983)) (node (lf 125907840311429) (lf 8634112148975479734316) (lf 125907840311429) (lf 125907840311429)) (node (lf 13134604253569890156580) (lf 9371999948313946046548) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1140957193) (lf 3359083) (lf 7674638252865355120666) (lf 1140957193)) (node (lf 26941055131685) (lf 1026906483658915868) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 8855464075059188760628) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194605) (lf 855777395541000234) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805764233) (lf 837761898996252712) (lf 8781442903887011250214) (lf 10805764233)) (node (lf 3557187619) (lf 8412535045109425029160) (lf 3557187619) (lf 3557187619)) (node (lf 14698569875) (lf 117660227010618) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 7674611221371986198536) (lf 2023635) (lf 2023635))) (node (node (lf 14966595743) (lf 1080963975187660854) (lf 8781623065464292442182) (lf 14966595743)) (node (lf 105015911211163) (lf 810742495758942252) (lf 105015911211163) (lf 105015911211163)) (node (lf 999919527894007962) (lf 1053962166686400584) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260685) (lf 7674566187574735667212) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597573) (lf 3326235) (lf 7231979437793722482700) (lf 1597573)) (node (lf 2886000675) (lf 14361886727) (lf 2886000675) (lf 2886000675)) (node (lf 140200551866527) (lf 8043618180232095678508) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202699612367) (lf 8486457149184428113996) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 80999653353768227677749252) (lf 3457353) (lf 7305703369191469744150) (lf 80999653353768227677749252)) (node (lf 8486322024707295297670) (lf 8264898035527627112476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 9371783757939645825076) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 1144042962574884970) (lf 16577781959) (lf 16577781959))) (node (node (lf 7674638256168252833928) (lf 3506547) (lf 7674593220167616217120) (lf 7674638256168252833928)) (node (lf 792728653582860428) (lf 8634058096983858167836) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 1035927976699035702) (lf 16040730831) (lf 16040730831)) (node (lf 132507192090799) (lf 1071978764957499486) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 120407194837147) (lf 1144006672784883723) (lf 7674701312056231444522) (lf 120407194837147)) (node (lf 12148170901) (lf 1080956277062434856) (lf 12148170901) (lf 12148170901)) (node (lf 122610110881991) (lf 1026938375267713082) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781975) (lf 7674737322161552801800) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1409392645) (lf 3227943) (lf 6125012668180596998164) (lf 1409392645)) (node (lf 29140078370853) (lf 1080976068271767559) (lf 29140078370853) (lf 29140078370853)) (node (lf 5033730115) (lf 8412634126500250615852) (lf 5033730115) (lf 5033730115)) (node (lf 12986944728738332016672) (lf 9371972922318135263308) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 253969) (lf 3490133) (lf 8781587010278994346006) (lf 253969)) (node (lf 11879653543) (lf 810733699665920028) (lf 11879653543) (lf 11879653543)) (node (lf 99740291179273090748661770) (lf 9371864822732938641460) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892521) (lf 8634112179761805312100) (lf 1892521) (lf 1892521))) (node (node (lf 46731190509587) (lf 3441023) (lf 7674737335355692335136) (lf 46731190509587)) (node (lf 11745452199) (lf 774711499716657192) (lf 11745452199) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 1008923976489762870) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9372022478413690945710) (lf 5903651732698609958920) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1279039888305635348) (lf 819754091852234763) (lf 7674737344151785357360) (lf 1279039888305635348)) (node (lf 100617327796375) (lf 981902377785966632) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 9371999934020294885434) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544365527102) (lf 7305577262904345001996) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 7231862348606289805445) (lf 3211569) (lf 7674584206371291693076) (lf 7231862348606289805445)) (node (lf 125906229469349) (lf 126458199326731) (lf 125906229469349) (lf 125906229469349)) (node (lf 55530505183301) (lf 1080981569856733228) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772459235) (lf 8486511196778003169364) (lf 15772459235) (lf 15772459235))) (node (node (lf 1695889) (lf 3473761) (lf 6494019610548032061466) (lf 1695889)) (node (lf 129204361732267) (lf 8855256896282189807644) (lf 129204361732267) (lf 129204361732267)) (node (lf 1679437) (lf 8412697181293080428596) (lf 1679437) (lf 1679437)) (node (lf 129207851638955) (lf 1071933685383413772) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1252030384766599174) (lf 981870486713761803) (lf 7969885242734605287460) (lf 1252030384766599174)) (node (lf 97318390276241) (lf 8412526037910170271784) (lf 97318390276241) (lf 97318390276241)) (node (lf 5704933443) (lf 8486529194683838267446) (lf 5704933443) (lf 5704933443)) (node (lf 1007735) (lf 7969732104954111623176) (lf 1007735) (lf 1007735))) (node (node (lf 2214846487) (lf 1144013269854748683) (lf 8191327250706466537534) (lf 2214846487)) (node (lf 34638576050203) (lf 9371954888128416448552) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844703002698) (lf 1080980466318344264) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3318163) (lf 7305604284502109274124) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9731907717) (lf 3350935) (lf 5903651740395191353366) (lf 9731907717)) (node (lf 88859811120682653817520134) (lf 1144039658738401380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026932878448541828) (lf 9372026947921477763116) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15369789605) (lf 1035947775424774234) (lf 15369789605) (lf 15369789605))) (node (node (lf 2214731785) (lf 3539307) (lf 7453340374375221149722) (lf 2214731785)) (node (lf 26941055082509) (lf 1144000075715379228) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713499443340) (lf 9371999930721760002100) (lf 112713499443340) (lf 112713499443340)) (node (lf 1957999) (lf 936845487368699952) (lf 1957999) (lf 1957999))) (node (node (lf 14563942549) (lf 117659019567144) (lf 7969849215037097885734) (lf 14563942549)) (node (lf 3959840787) (lf 9371765736944066543656) (lf 3959840787) (lf 3959840787)) (node (lf 48933972254741) (lf 1053944574500208698) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 7453277314084833198088) (lf 1728691) (lf 1728691))) (node (node (lf 12819095703) (lf 918836583665713163) (lf 12819095703) (lf 12819095703)) (node (lf 1532077) (lf 8412526040109193527340) (lf 1532077) (lf 1532077)) (node (lf 69825364451407) (lf 1053965465221333064) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244303) (lf 6272640659568023879692) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p41854 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x205c448535988824cd296ad2d501a94ae619592b8a6af04749a953559122228e49488a2a6a7025c19b80f289b3026426c5351875a0a0a9a7c2ad269b018406a87fb124e1f9403c800525750d861b080f2a5af1edc304489381aa4b5c0ae47ff81aa1fec3ff892712461f944498077000e122226ec09909b948de91b854297d72fac5f7870d17e54d2e036833901e54d1e0f3808d268d4d261db8842a68f049c9a2c3b725a54d0e3808e14a68300dc051533f8c5e181a99dc50500c2110499d533d80c24cee254848aa67303543ff87e900f1201640280d4a66f01840ae53358d9a130a91ac63524694cce3f488b28fb701843ed53318ff6035295dd2bb04f92da62078b68a65f1d6c1b6532d80c20a9c01d8074a65703fc155832510854ca606d80ed0f6e1c54962c74106d9210e03092df11aa210c13d800f000a4b1296fc0610fda204c96f52d5a5aa0a0243ec90510f94c9e3ad8368a64b0bd41b25323a5b22062964c01501aa4b243eb484f91aa213a990c1ff07954c7e0788556911b248c446489990fe226298ec75706d91fc63f880d48ffb1ff406a523581aa150c91a87faa637043c1b2531981b60d9298bc7e90fe94c56093815a85af0f7c16b52b180da4ac2989c33b08554c4604782d6a61f24f4439c92f10e54c360fd834508551fe642788d50ff14c2e087831906c94bc6049810f06324bc23efc7df11694c2619c8296a5630ce495848c7925e231a401c80301a922e649788b8a60f0a2c1e5530583f610ba981c37b08260f8a0e8c10d03a14c0628f80f2a5ff14ac3144b3382162cca97ec2d9109303549648848908f249c42352fb8c8616ea97cc21f0d160a0a41fc923107d20c641887e992461fa297ac06505564bd2969c06325a54bde08480d490e324ec438485f9092217c1ad52f5807201d23f9c9290fe5217642e835aa43b1dcc3d9921d12311ef63de89398f66487449c52f3a41e239295fc773257e2392978c05501654b8e0478065043e4b8c16c883d25df24a442452d5a5aa20fa976c06525c54ad60ee81b901aa02843f8c7fb124e1fc2599c093009602ca41dcab7158e091459447e18e062cca3efc0d50fc220123eac83b10861f543ef87e5112e4ad2975c7ff01a91f6e06a87fb0ffe1f543ed87e511264ad695a8078a5d310f406a848b0ffe4b9e4918892a5cb210c46a8896a5c7087c13e52e188821242407c06302020ad406a87fb0ffe1f543ed87e5101e4b7e03a800302b548ee027923a90bf24a442f52dd8132146407952dba5ae0352969d2d301a94b66491880ea5af203c96ac9230ffd4b4e400926702b521863ef8860a56b001c2454c018e1a30020e8c09303a24ad2405c92710154b46031803b01fe4ade03a80d5256e1f9240dc90510354b06960883aa59f07940ad52cd924e20ea40bc929102d223e493888ea597035440b92c992521ff2963c7d5105b20b410541af812a06ba408c811120a2102962c15b00ea4b0e40592c1924e1f92417c82f100f24a440352bf92762462139c09704e5496e04c925aa57b1f7c42148f9927a24bc47c52bb908603543ef880284e70d04177426b84d6007413941b3812a06ca95cc21f04f506ce09881b290bb035442e92b7924e1fea95ac05301654ace03683452563089c14b52af80da0d14113829892231d343f1c7e312214ab6028922ca55714b427c52a9812a06ca214c5270c95109e21480ed084d4a9e39087caa54b17243d352a3846208cc3c052a182d20f3a94fc0a90a014a760c981be90c724bc431529b8d8e0d9294cc20308564a5e078862aa5171ecc31e928b12594a563cb87a6a52708ac019529186ae31ca947c78d0f794a3645c928b925e236a944c14f0b214a1e3d487bc9237246c3b952858a9a1d72941c8251177249445d48c5918a24ec41052818f221f2a93fc1370f0149f646688e310f149ee49d88c4a4f304641b24865924a219293bc02d005e19ba93ac23706860bb2444c34105d51f4e19f82ec8acb15742b28469002a222449387d28ab3133c27c45518aa2037c2ac5273803600bc23e527184520c44175526f8b5e169c09d45bd889a16f2936c0990a42113426e526b9076249c42e525980de4962934c89524cf241440852658932498e34a869f0f01498607280eb0065497e3c1867b045b1ecc4748925126108ae115822d0f0149760378521092d496e29184dca4b31e4c3ca849ea4af14ac0795255825e15e2929c7750ef616e2928c1f70c49493e0178449089605641d08780a49b17ec31e48d1924e2342925c7910f4d492632392478a3a155a922c36d248703b410b52418d9248fe3c987a6a47b01a408a82c3010d48ee03482c7010d48e608c836aa46f223c91ac927115d48ce19e873c8b7b026429084d48b6f16f43bb85b6a45302642239228a463146c313c06f088a1262311c62701de188a917c51b0aad48b60348117010d48ae0fb86470a3a18a2914c4f10a321352913c51b092d489613382550065488e3d684b90dde48862ef921f8f66231490ec93b1255486e1a182eea43308bc17548e7925e239a90bc7b310ae244c49952158efe1ddc0fc81fb0799484e3d684b90bc948463579202a41f24ec49c520d8bae1e9a905c139035948262b5856d0065481e37b83550ea548163d7837b081a0f82901c22f067e0a7a900c6f509d147fe1aa86f70609) (ReplayFast.packedGroup 6 0x213c9a353fb90da0f6a9fcc2c9010d4fde1d692b8a6e301ac9b853f581e2154a9f9c5d903394fc63238216a7df1d6c2ab53ed840610920ccc3df03ce06629f5c75b06d54fa619d820326cd495e1019256a7cf18dc29f53e58e3a03ca094c12902dd4f8e01c8074a71b07fc035938ca7c31a1424c53df809e021a022c0450732050a9eec44b09014f6e9dc83e0a79714ac9e553cf8a4e4f3a9ecc445092d4f5e1e283bd0f01495e1a49256a7a3149c9e853d58cbe1b9a3fac09f028620243fa53d390220a02999d3330a7d4f462d7849ca79f11149e048319062082a9e6c527092d4f2e3e393aca7930ec496753c78cfe1e029e2c37507c14f0e3a086c8a78316bc24b53bf8c6e082a9ded26700294eee28d8552a77321c449553b7888a167c24b53b5806211fa9d7c8e3100a1f9444c93aea76712cc03e53b1845609b29d7c079000e1222416c8e310591dce43d8772a75b0d2439e41458afe05129d0d3a108494eae222849ea753087c9d4533585f200dc99a53a9a59a211c9a3c27b268e0b729d3c7c70c594e961158270a7471fa403c53a186921f229cfc43d09154e760788424a7371e6c3e45399910a1eca42fc32310be0b629cbc6f3120122be457853ea72b075405953938f8e0d24216539187624e1e95c936b90224b3a9b1d27b0bbd4d660858086a68f0e9c9a0c3dd08494cf622284808897112c2248780a66f01d496192cea66b0b6442593318fd201d2309c79b0c261f22995c9390f714ca6498930391c218e297cc11b0aa54b964568930a5c701540ea938687930f243bc83d0a5c34b9424552d78a2e4ca23f8c08b0fe14aee03292baa5ab019496a47bd8f521ef295ac0f9256915962b18564a4cb01bc932524f80b6493a3eac0670fa94b460ef92d085af023c16b528f81224cd2922c09126b1480628b92d692770cc49a3493780ce4be249ac50f25c124ce08c9244925f01bc9b1492d80de4daa494c1df266d249e0ef932a924b141c99e492381164d0248dc32b25c5244e3d7930292131ea4947407980c201e203ac06100e901ee030807a80ef018403b407d80c201f236bc7ab0dad1b4e3d586d28dab1eac36a46d18f561b42367c7ab0d9d178e3d685e28bbf1eb42ef46778f0619da33cc7830cf10666046819884f7019413d40a38116028a16dc08f05b50b6604782d8833702340cd419d811a0672246c0670919122e033848a813f022c04f44bf812212fa244c067091112460338490891f019c247427f80ca09fa141c065050509f6032827c85030194140415d80c605720afc06302bd0586031816082b7018c0ad44bd812212f2260c0910981028604580a0920f14dc900439b8f0e0e6a2c3c7850b0d16163c285848b071e142c142dd811e0b72261c09109851ee63d487b887c31ebc1f045e58f5a17922f0c7ad0bc10f9e3d783e687cb1ebc1f243e38f5e0f8a2c0c7850b011eee3d487ba8f7f1ea43df467b8f0619ea339c7830ce519d63c18674920b249448d48f3924a23ca44ec925113923a649288e8920324bc49648a9925e22a242ac92f10a9208e49788228fb3248c3ec480992462022471c927266122864938900910f249c4504885910e221243dc88710f521a6443886890b7221c42d482b910e20aa470c8e311c1233647188cc917f238c45f48ad91c622b2414c8e3105123f648988fc91eb244c47a48ab922622aa44fc913113d23ae48988ea8fbb24ec3ee48f7927623da478c93b11e121fe43f890891af21fc46b48b590fe22d246ac8d5120d21be46a886e9073235441c48d3920a234a461c905118521b6482886c8faf24a43eb488b9252222a41bc929106d1ece49b87b2926324d43d9492d925a1eca495c92b0f65248649987b2923f24c43d9477392421dca48ec91f0ee5246648e87728fbb24643b940158fba00523ecc7d900291f5e3eb8014a573019495c52cf824e018c967538b83ba4e2a984c06d26114a963ca92a4a4eb025c93a47d3812e1f4a444c097111149c604b9270a44f01bc913522f822e48ba924c11b2491135604c84d48177024c05d40b7812602da908c06d24210a5e036829689af026426b44db8132136a14fc06d053d0a6e036829a853301b414c429d80da0a72179c09705e50bae04b82ea85db025c17642ef812e0bba90cc09724310bc604b82f0893301bc24c416f80d605ba05ac093016902ce04980b28173024c05c520b812a482a0d6c095035906ae04a81aa836302540d8449b80de126a24ec06f0939125e0378496a4bb113492e538f822e48ea901c06d24054e361a49300a717023409281b703314e26335803290af244c42b52f582024bd29c3c10d01260c74059531583ce01941db9314a70b00840178498893f01bc24f537b85564dea9c1c6290c564e062b785f4a6ff1c6c3e7537d823615529bdc10110853dfe1548f7ea5ef0794963c3b110853dfe1568f7e914f21fc45347fb820a024497b8637258e1fea9bcc02f09054dde04a81fd26cd4dd6017801b0901021e0348086a6e704ac019523d809e48f29b8c1f301e54dbe113826c9093212416e521b812e486a9b6c3430e7d17762ee921ca6a3149c359480180ca4d4206ac80101a94bde28292f6a6d704749b4c51b01e54d9e08e93658a3a03ca3f8c7f101452b3e2088acea6c70b2404353618e8e15029afc08f25a54d7644787e4a6b7)) (q (ReplayFast.packedGroup 6 0xc2aaccc8e9121d565e2ea87a6a2ef1b348bb5145875e4512acad0ad2b270ec48c152a78f324a9aab9c7892ae556463c2837b08264f6aac7d187076242c2ac6c5350e95562e32b87832439562604c80950be5561e85583b12301561607280d72b071d542ab55818a6e4ca2ab8c099012600ac00c957101ca035c04c80930d82553aabfd4f70c75172e2e594aeaafb483c3dd557b8132025c9ea809300560064ab855798826534a48ec91d2aef22fc2c0557588fe1652ab9c40b0f9555c624084feaadf412c0dc8fb2aadb0264049854909f9413e169904eaab3026404a860f0be5413e04b95592ada06e40dd904eaadb556404980971f6e06dc7f6556b8aba160aab4c099012a15a42fa5567806e01d2ab2c5f90f99558e3498780aac324843f1874aaabf23f443b555d92222482aadc92111d619caaacc093012e02547eb90c7037a4102a32d4650da1555e49c87baaaab2484aa9c7e30e9d54fe04c809727f94f6e3d793da9fb73fc47ed506da0da06ec8134ff1aa7e414c0dd8ff09fb73f6c865555190de1fb2aa7c55709f9553604c80952701552ea57816eaa93024c04a817502f20762aa3c1bd036e3f8aaa2c099012613f2aa1d48d0b01550638d875ca087239c48087670ce93f6e82181bd1fb554fe0db81b91f7554f601380e102de54ee3ca85cf0f4d54e619f822f053154de961815aaa6b0ce411382b7053154ce02b80b697472ed45d1845f172154c63d486f10e1a240449e9512a7b71bc416993daaa5f08d411b8780aa5b023c1918802aa57089c15d8298aa5352d420380b4a6ab1434220849126aa130aa93c6450c55549628884410d161242a91c68b091d54860938892aa3f44bc0dc90faaa3b532426e551b8122143c4715519854e086c12455178c62181aa8ac1fb07ee06aaa89c78b0f75544608c950f83ea03caa86c11903ee03caa85c529093954263ad851b0aa9541e19b830d2a0b08a417555038de65342a7fc06b29fd28f602e93dc9427540c50984611479540e231845d1451540627184e11f7950e6a1c8488a9ff01bc2db54fd823604347e1535d8a0e12a49ae848e8d4b167c22887c90d4a1262a7dc4a9091d214643f88508fef1abc14f40a190361fdc05054f98676109204fd317013d53de4708930828b011c0a254f5812e0d0407954f38dc649b2a78c123024e3ebaa77c137255153b63eb87e69127018c44954eb85f2087c98854e980ba00caa73c6670f421e02a72c0df01ba1f1c39d54e38646087417b82d8a9c303c406f94df8532537600e8086a9b707e4098816ea9b3167ca6bc527093952f629094bca5b7077c96d8160a9ab07ec1fb83410849232e1fb888886df23344a188cb11fa1c0c36787610f710d9e1b780dd06cd534e1698703234542561d79094a9a3195c33a54cf8d2223c447254cd8c76532e4708942a99315bc2f854b1825606aa52fd4b10b9e297aa63c82311b553161a19270a9871724a5454c18f062482a5fc5d1295152f62268498a97752ac2c7448591d223ea23dc47b003e1212a5cc4f30aa152de49087e30ea5215642a890ca96b044405b54b380ae13d4223847ca963297ca57c7950f4d52b62c894ab8eee1e9aa54c5690b2151563769454a94f22e447386730eda1602369c6eb0da552962b48594a947103c1f248a99152236aa50c25f0749527e3d185bea93b1e8c1e645938ace164a36ac92111fa1b52a4dc5670b2152661c083a4a92f133c2fa549588e61a0aa49c5490ca552463d181690799523e2c1948d917e24c2369c7030da5522e45d8874a913197c3705487899e17baa42c8291261520e46d8638a90317ec2f1547f86321402a3ec55d119222ec2c143e78ee20f9aa3dc341085513ae29b86f509d50d86331866100650d761ae8360a8f31c9c07954778ba2192aa3ac355060d51ce42b8876a8e305040e1546f8f221f22a36c73928d70d24a34c7910f99519e22c84f8a8cb23f4490546390e22082a30c92b06ea21c41f3545f86ea0f9aa2ec09101165172a2ac091011e5152a2ec53709d5516e046808b28b308240e054578a3a153c07954558cb21b52a29c55d0bc94c161a083f726095146032889725ce4af4975800b04f9513e048851111c55136049810d01e5512e02b80b4882b0f7c20a544989b213742238500a88f0794a2353f182364fc2a23c1e903ce42aaa22c48b26bb4d7403c42138a4e07c42d394310bd2084c312544383ee046c9b2544180c624d4934815aa87f06f404f543d8cca1b82a1dc03d094a122ca1cd35d00ed50de19e87590a3e1ce230cc619286b15bc2f7543383f204c40d554318bd2482a993c2c5264d50be1d7815aa85b1d5c1b5542b826e0e0c0d553f9822a01449fc542983d60edc0ad533582020aac195821f2669509e2b7860b0bdd50960b785a1031d071e09581f1038e06aaa11c1ab035e04e42f7485f85ee087442f53898cda4e22355c6a50d561e02a10c33b06d5507e3ce87c8a83b114422787809093023c19683df1091506e97782dca8330edc98a881104f5505e4698606a82b0ab495c5413889611f2a08c51b0931503e39287c8a81b086c99692c104f5502e2948498a65f047499753a986564ea2a04c527093d501e03581ff01e550163f788b50a85500e39687c8a8030ec40ad53ff8032021a9fec71b0dc94d1e195821f011e01949758803107e) (q (ReplayFast.packedGroup 6 0x12f621f84e1097958b634d940a8fa708bc3e9562b86620eb496a409f81ee027c03a5629827217b4954562781fe01d2a0fc42b283e1092b12c5230bd618a2b11c66b099a1b82548ca912c462aac1218ab4ac4708fc1208ac495232a3c5508245152158860ff842c8e6f089c14f47358e6a03c439b54cf8cae540c38394ceac3f1dd43bd82bf2546587619c8298ac374c8c0ce561980ae02cab0bc6f90ce557de34595f6ac2b12847d356138aba1602418c21b106153dea7b8640ac231764312560f8bd606b2b06c3eb24e1582e0ef8105112558261d394d4abbb49a424855518af21e02a90c1ed02b9520e3bd86e2a88b039c01081cb07da06aa7a7c77b0b293d367a68f5109423d3aa1dc0e901b20c3c1b5540d89423cea9f7c3b7124d028e17f80a2a6070b4c902468f8e0e1a3a976c7070822544a95ac2090c8147f608082ab064a465e47188930fca000c03a5195843e4aea8c9c32b25d94646153940ca27700442484831854658023eed13b095244f2111c8312659088611182210fb9462e44a92e724ce4bac004815ca2eb19643768674a19f1454199808d00824ad2860c77b0eea16ea85fc6570ce542f61989348a1773ec40ef8faca0e300342484fab9f56433c0dd8ff49f5706f40db8fde9e7f202c0ad4f2f899e1b82796c3b706624b6a792c1e52a413c8e7918f2f1e4206e47964f239e463c940dd8f3e9e4706f40db8f22938b091437d867a802f27142e78a53138a173c00b8fab20e21b1c29d8a62a16b0e6433b5071a0e2271485a85cf07b227ac4e285cf1426273285ac3d720e327142e7897e9f5727142e78a209e7b004c0029444911700f403b846b11161f9a4f1c4a9095e41c24e2cf3d002e01bc036806b00d227147d590c1232e47d41d884a9252a278a79ec017138a1e9c035806f0b6e1e5c4f58a21094e42ea509c797142529ee21e943a93eb1e54037806b0ace16ea00bc01700de01b40358069138a16dc4fa8f3d1ee20ec494a89ea93eb005c3d38017138a01ac03785b701d603643c987970f2242d44bf86c70aae29ec85e89f4a16b03ac06c806d055a0ad48c993ef22e9271607580e70f4e52bc3c8862a87a30a0c408815a802f173c00b83d101d6039c03680690c5629ec36389c523263dc43ad9175056a25fa4e2c3d1002e039c075862b14f61b043638685216a58243ad85d5138942d60348fa7055a25fa53dc68501d603a406c806f00da155c39e919323e61a2c8fe40178f4a0f4407580e901ce01b403585d50b9e18ac00b89eb07920f3c1c4842a9497554403d401781d60364036806b004a005c85e85570d761b045178a4b14f61204230918b076242d285ec06d00d642f285dc06f00da01ac85d83b12321250e94393031285429e1fe8424942701b40358381079d0f463c885c100de01b40358069004a005c2ea85cf07a21f24b0596091f4e47cc4f583cf0702284c362848123da12945104a1380da284c8c943d181d603641e885572c121b1c3ad86bb0d822714853897f00da42fc15a82b3228542fe03680691eca0abc7a950a7802e008c50dc26f080609b24e2c025002e120403489c51436292c53d898f08c20aa41568f7a943701a450d868b12fe0aa41568f86943725fc037806905520ab47be49c580de01a44bc8a2f05520ab47c3868b1ef90f463c880eb01ce1894036806b07a2286c4f583cf0702271450986c70d8a28845318a5314862964ad49482942725fc07480d900d2005c01182a5055a3d74aee86c104dd271603691951426429c4bc83d91389429e03680691ede01bc8c68025002e42fa50dc06f00da01a40128017214e46548c68f6f1426286c85fc4a5230e12043409147056625fa50dc3d712f1284e03680691ede01bc8c68025002e1afc36386c50902461c2528a2f143628d450987010ab228c2853c06f00d601a4012801707623cec85b90bf055a1a2c8538481216212944bc86bf145d429e35b86c5131d0f463c8806d00d61f1c1e889eb00da429c1d783b122f9429e036806b21260eb4853560b80da01ac3e49609217b464c1d890bcac1303ac06c9582ac0f007414b56058fd6225425484892c07001c03b5601864a4aea3eac7d504f957fe3bd877f047157f617983ff05d957ee21e84a3091157e610d95f7866609f2afac53f27474e8c45944698a0a138425e8469111b223445255f3a4c21262af8c6a32a5557be06f80dd0f8e1cfaaf6c4f52bd7111c26a55e98c3610baaf3c79d0f9557962f492a8abc74a8c14b55e1880202caaefc5db0339577615082a906da3e02aedc06303da200aaecc1eb024650baaebc5712bab11543c055d381b2035c223805b006557462f585bcab9f0cac14155cd80b611faae5c1eb02b557262638618ab8f149436c845509ad571649088fd0d9d570e43c88cd0bc15706a2484fcab7f06441f155bd80da0a6401480f2ab7723140e055b98e4256de3cc87c8ab6b1e8c3c055b388c256c632c8672ab5f05a43d195ad8ade17bca5e85beab5707d4a7a436f8dd617ec1b7876d0ec61b3c47c87b886df17ec375836f2b3d56a637985c308c2529a2bec76d0afa19e2ad3c90d0ea5531632f93d5298a1b82ad2c4cf09fd568e32f82df0dc5568637e809d09df248445584eeab3f17ec2ef4907a5ca241aacec7010cb61b3a941c1c5250616129bcc01b26f1566e37d824106a2) (ReplayFast.packedGroup 6 0xfeaba7d65f096e5d3c600c6ed0f0a293448f88e90d763004bb8870d2b6632b2bb8ccfd2cde1b1c5b34c019802301aba7c785096e33e45ff86f1124223f4ba9974e95bb0f4c56e576f87a63582bb6c6ff28dd5dae1e98c12aed30f4c69557678f5633cc32d89210f2223f43e486ff0d9d5d9602a80baaec75d5c35d8e66aec31aec626575f998e1e0c526870d0d763322baec785123e23a433c86570d762cc2aeac4532ba95d6e49088fd2ea55d663638be69977037c65d5757848a5caa94dc6ed25355d16018801f2e895d5607880df2d6e1b0c1b257538cb61c343675751923e23a4b0b574f8d7633caba6c4632c2d5d2e08e8364ae9314940795747ae8e1bec37c8c40ae8f31c437e8e3aa5371bc43778c3e997703c494d96b689db1e146018cf519761bf4231809d126222b4276574588aa111c34186c304d15d0e02a80b4ae830e6c3b88584ae7f22fc2c3573d8e1a2932b9dc4550cdd5ade28c96b6ae7315dc0d485f0ae6f146426b486790ce21a445f87b30ed21612b9ac41b2e671e743e6548da91a161ab98d1d923a612848e5572f84123972b96c55d1cf95cae3d586590dda5716116867494db0d243ae4a4d8f56196437695c493b302340458a6d13b2259c52696bbad76514ab94c4f10a32163c2b5856909b95c9e3cd8780ae4b14642ab57238f261acab7ac0dd01be5bd2b90c79f0d655c7e28c864aae3b137428c8500ae3703bc21653738132163c2c8844726e55c6601784dcae2f111cb89571591f623a4ad857138baa163ab88c02d005e0bcc07884dcae1f03b407796f4ae1b0d04b85c1fb08555c1e01692a8804b0094b8357098f1a10443dd420d841a03cab83c0eb09b95c1622a84dcadff106cb7f570386ba1d72b80c7950b695bfe3ce87d0adfb0a9434856fba4fa514ab7cc8bf11d95bde3cc86b2adeb0bcc01884dc86df330c1b78ccaade717342da56f18236155ab77c46115f55bb62308e14add717042da436f86de333aaebd5d709b95ba610481c4adcf195c379955aa8fb170ca3e959eadcb52342c256e38a7653dab70d21f2b3d5b7e486874a8f731e2c38387b886df33341b78cc4adbb567c6fb56db8b824a52b6bd6d71ce95b6608e836cadaf1c1c73756d587b20f4c5be507d87b20f4c5bf47458e921d1483e56d38e061c3470756d186624b1a75ac7030e1a3ad2b67c7030e1a39c2724c5fb1c91567e2ae959ead9b0f645ce56cb8ae61e02b64c791281d5b1e2b9816d293d5b1602e8480ad870f4c69a56c187a6353269cc3d31a715afe93d88d8ad7b1524a2456bb918a51c2b5cc69926d95ade292875cad6b0f645f15657acae06329ccd39908715ace66596b187b22ee2b57c7011ce51b5e32d870d0dad5ab62078da0ad271bacb495647ac8e384ab55c4970d655aa62e087a6ad4f483cb4e56a58b8637aab51c3d31add5a8647e89410f755a7e23b82650d055a763839512ad370f645ed56998902140296dc06325b55a5e10494f68dab1e0c36a5695841206fab49c53b296d5a462e18ca4a98f082432094c7037d5a3e117833f05e55a360a0820920a741442189052ad17037406d82f3005a06aab44c1f1042d5a1e98787ba8dab1eac37686590da951863d79460ad0b0d0c39d565f8f521eac67f55f5820657d2352c5a30d49509610094249093079c42452f7855a4bdab02c4a52cbd1a3e3c5868eaae3040cb025517aad255c2963c2ad258d11a621f8468a8831424a8b535d82064d72a0cc1ed288110561968414a6f70cc4a0c40a3864a4dea020c04101450dbe381836eabbf07a4aef55b38dda56caa8cc03b2a31548e28a9522aa130474a84551186765442a93c1f72a4d4c9e08e9326a87f00fca1f542f83d650baa2ec6f528b90b5e19682d6a51f144494752458a1a4912900c1ef240124de1978936926b019c49a563780ba58da25ec505097958960fe9624ac1f07f4b07559d8dd656723fbc3470fed587e2088908a727080c9c95529822254a29f8c1f727e124be08a892e924703dc491560d8d16297aaf2c1fd2bc950c634b961ea6b30d04b0649f58b9227d293ac04b26b148660fe9430a34f1b6c93a51a5867e48627bbd1a7234a12947bb56838d7a1262b40c4d909ae15a42238594acff11fc2c7567d8d161f52b3dc08d011e517ab3cc52b068603ca9dbc527276d59de29b86388613091418441a3834658d2b3ac389079559ce2e887a6ace324343a6566f84821beca68566d86720a72b35c02d003609ba3ffc7ff00020034a1c5669853a0d1c19c875ca72b04349ca5667844e0a6ab32c3b12ca5598e37986729e7b3cf413f566182021f52b2fc43d007a0ab41d8807b0fca223c966848b01a60a02b2ec281258201d2b2dd2c300ed59663bf83cea5630adc95856578252063ab2ac52506861b7439c47d59e7a1f52b29c21b054a09ea314c52b04061f1c31455cf843e573ab28c61b2991593e02c8158ac9b22e42c1564bac96593437a86f31c755936b258ec50df23912b25c6eb0dde1bb471e5649989e1bdc73a506da0da44029a1d64726863842b23c7070e063832b22c11506d9590e6558dd902822bdab20c46308c22e3ab1fce4108be383204fc037013d579609c95e4ac7b034c068827b2c7720440b0563984360cc413d5637858a0c34340822904d958d62b485f0ac6707f4a5856318f02112cb17c6690065)))) (q (q (ReplayFast.packedGroup 6 0x1754a5448658d8e5a6a3b5c825105621943d9876b07350de628c837909ad2ae659586fb157127d64fa8cff99fe00926a8c5fb1cf933febb384dd08a65c5a4fac0250ad217c44fa87911acd27d601285692e2e27d4bb384d693eb00942b483ff0d8227d437686f10d7652f465d8c5893eb1aec01289f50ad21b043d594bd197633fc22c8cd50f0634e611695b099ff34e401249f58d7600943c387ab124223f448f88e90ad217c43609739297a32ec67f87750f2e27d432c8d3908b219ca69cc5692e2527d61f983f107fe5c5c04c89f52e2613c423a80330d8e09acb34823899ff0fc41f684b70f025cec119971308b21b1cad8967519fe5d4c7474cff97ce0f5c6b24ce3848a090c5a34cbb8b925c024fac9f514b132461e98d5c98732194600c76f07352d8e3d086690f012c7e029810f01652b76078971a91f715a447d4abd8dda1bc455a48fb8b1e52a4433c4472b991f3e47d88f30d21009601287cf1996219c1ff8cbb09ba114c22a89d91a711f3e43383ff2eaa2b741ff8c01004a219c35d8cbb09ba114c22a89d9096e1f3c37f8787149a5b0a3e7ccbb0f9e5a8c3c384b72eba1bc455e4add8d760094600886707fe32ec66386ed0f0612dc6648add0f9e1bfcb584add8f0612dcb9e8cce957b1e1c3d596a32eb61e1c7339757189923e6386975311f2544a4ecc3890f2e1e021bcc3ff2e890dde1c483fa804b219c61c8b1f06f25cd4433802524da026425b879128d25b2420e841f09ba13640798abd006200bc00f843b088e0ffc20089d90a9a09c40ac8b631d2232443d68add02820ddcbbd4c9187a635425b1cb63192131b63bc83fa98c755dc4764b1f963e219c61c4b1f86f25cd4adc84b707fe1e443e486ff2dde1e1452687ab0f0a5dac378892b11ee1b3c1e9865b1abd2af62298c6c8f9f1374223802501321f3c20e841f01e615343ae810f0a0113b6200815886f3219c1bc84ed07fe318a1bcc8671872219c55e8379096e0ffc67184010f521e145928b1f15722cacacf86fb243d338e2008b3698db173c2da4c6788c611846e64c658df2118c5664b1d8b8611842c04abd86f2219c1ff9755157a13b46314abd896e100455e87ab0f0a2c8c5978b1d1d4e2ad2276c51909d930e61ff97548faf1bc449845cd8aba2b321bcc86707fe5d541bc44ed8a9213621bcc1b50b9a12dc43389d907fe1e14276814118721ea465d84dd09b200c4017801f088e09c40ac83790a925ad463286fb048a24ac82d927b08c25b746ff437999761374223843b0f52050493684b718c65ad463283778f0a1bec122891f20be417482d906110ca22ec284806708ce0e6c3b8837906ee160c3eb88912bf531960a08c6718da51f461a4c639976319426c4c398f0a3aa47638c7d0f5a091437d891f10ca22ecb76974089db1e1425b8ce32cbe33fc67a8c0309da1bec495927b2b3e5bac67645cd87fe219cbaa8c0107fe17344338c392dd6318a632c64f197613749ca96bc98c705043c284b718c629343869757096e1aec6198c6b28fa3192631c7ab0f0a12dc63186f1125623dcba986bb1d463aaca3e8e0498c7318c634947d18613a9e37896e098730ffc2e6814110ce30e475356eb99765dd261cc7850f561bb448f88e92e5656cc1228c389d4f1eac3c2926d1d4e31d465d855d0de2137448f8e9508a622ec3ca96eb0b053006433976e8b9b219cbb783ff0f561e1425b975f125649ecbaa85cd096e1eac600577589ba5af42a4864f272b007c9ca576f89b25d9e1ff8cba8b9b337c67c959f19d2152466a85cd0c955d7e5ff9755ae8a5d5426e44edacbe13b2b9fd73f11d92d461218b50ae9f00749844ac78f2e0f2a433cac710ce5d7cba797352ec70f4c6975761834e107c2f887770f995d7e4338ac72e9e3302433c6c110cd5d3e3cd96511acf0fb43e64867958e1004b9a88671ace2b745644d67aebe1bfc2009735096e359c3c28a4d07a62b6a6b3cac50f0a12dc5264867958e0ffcba784b72ec25cd4bb18791028256e4bb3977b048a0f4c3c28d670cae5dd443384611a415d9e37d977aaec75cd4bb75761aebe1bfcb9a8785149a0f641e986c716ed5d7e3e787c90eee0fb42f8574fadde51a41f6965119b12d8e36383d716c55bbe3c295b9096e1e443e486ff17fe5ac6526976697ff1bb43788bfe958f1b0456383ff096e5bbcb58974eaebb312cb9e8c4cad635d7436396b0aebb1e1c3d4975d0de2248447e97532ec55d766258a4d0e1a5d82ba7d75f19955bbe6678e772d47314c73695438f0e5d5a657c7a1079d2b1e3608ac6959b1e14aa14ac7995e0ffcba78ac708022b2459b8ab90f52091437d96ef2eb92b1e2008b2a957b2b1c55e82450f0a5caa55ec785157a293438686bb156d2b1e3c28acd149a1c3435d8ac6995f0ffc657974f2ef25dbcbbd82450df60504b51839b07a61dbcbba87951a895a8e3c288690f661ea4b51577b87a63052bbcc7970d8e0f643d385cf178d5dde36383d916995ad636396b4aeeb0e6c3b887a70b82160cb7c8674ae9f0ffcba78caeaeb31524327574fae9e1eac3c286ed123e23a4bab86c707b256cc59f574f8f561e1425b974f0de2248447e83d92eb25d4c36386bb17c15d3e36383d9169132be3c2965f2e9e300c67a86fb123e23a4657846119b215bc3ca94c907e21e0432a8672aee7152432557718efe) (q (ReplayFast.packedGroup 6 0x606e307864e921317ec484473b81da03bc39d58198dc6469435958178126026427f5815812a02642fa581382da16ecbed85b8b0235f04b65580f812a026407093832b1160360b183cea26b1ddc3bc813a816f042c05b512ba25646cc21b9134b017205c3f358098d5a1e02c03c20308556016bd78184b0070a641e4580183ea0762950c389254115c63d18570afff053c10885d30c9a0764af28590a9cf0e04a7357fd8e3e5fcc3ae57e785a60c12b83c60b29915b2623985009b7f1ebc3d58dbe9b571eb43d78daaa5cb1c6437144e98a665b24274876925c94666b8382eaa2971bf429994f6a01b0264bf34ffd9ffa466480c82fb229d3ff67fe82f705fe40327fecffd05f2452a604c411081e3022bfdc40f07c54e069c085f32ff3147431557f781ae038c1b257f5866e0bbaadac56f2b695fae07897eaafe70cdc19e86e2afe30cdc175574581b65d1298cc0ed26315fbebe697ed86760d92bf5c0df06c95fa611482f0afcf111c01957e581e20baa091c12302b95f8e36682d8afc3114c26a579781b65e5abefc34505315ac6b5885f4afbb0d2439f57db8a4e12628dfcf81237612948df419f833e17c2becc7a12f821e02bebd7c90f015f562078d0296ff2dfc2068b8c96d310445b457d3a84a0612be8d1b322aa0bdc8d057cf826a1e02be6c0dd01b610aaa46c78529195b2e3d196caaf971b9c38f82eaaf930e141c38032af830e2cbe057a980da03a4bd457c7af861d72be2c20103195f0e06e80df0e7d5f061c68032af7f14742a957bd868e0a628fec06523f95eee2998640a61f39247255287881e4a1c98783e49cf7584c73d57b98f4615cc1c68780ad235a4466057b7881e3272bdac16907915ece3bf83caad0f103cb4383e4a8c31e1ca304d07881e1044683512b886210cc895512da25a10c421b9136a25b46d4219912c8fff019c3ff412f8a66391a096c12d025e1e02bd8c1f70c550836107820caf5f07d4215507da0fa2d9abd6c21f10915eae207969c9dff3bfca5b57a980d6039c21583c8af4f15d426b544989fa5124262925aaf4b5d9c6535763aec63302858c4611a7142be2ae97289e6f42c479b84a9215d5e8e06e80db08595e861088652af3f111424d46cf8cb21b3abcec55d1d015e6e66783d31a795ca6b94892aaf335df4185579781be18b249cc41112725a72bc9c4632f255e5620e87270f955e4e2308dc4af231c04b9545458a9615140794e458f563912b17c6672c5d2d8e5b18032af1f11b42ca578d806209b2bc5c7710bc15b862fc96e0aeff093c12e8032a5431e8c950572b8df61e0c480892b2e56243447b874d05ee5dfab8ad7152efd313e37d86ed189d566e04d959a96a309145a8578988c611846e74dc788c6371a9b1d36311c955f61ec8bd6921755f44854dc788c2371a75bd4692eee189275aceb51d6e3af2a66d4cd250d2d465a88c06af0f118471249f593ea1bac37886ed18e55e162fd8e8098ab17ec62a57838e061efabc0c5d50b215a86b50977f8cb21b4269cc7ab1a715df642d88eeaef70f4c6a94c1187a63042bbcd5990ea55b7ead496deaeef4a042959468aeeb187c26385f2aedf148c312576d8a4a575426e576b806215e2464c8c92d8522a645484e8aecf0f4c68c5747994a0914615529ba5365d1abafd41d093d5d763c1972aaeb7118cb0996f90cf55d5e29a84e8aeab037c31547d78f561f5a441c7e311055d160778552ae831bfcb9ec5f928dd5ce648a8638a55712dc955555586aa55522b8c5710f01332e25b945286df32d46618ccb09720dbaaaec3552ab95ca693d85e099ff14dc67f48c9919222ecb09491591c22452b8ec5370a66377ab8dc5f9081651a22dfc5f90b7d484e25c92130bc61db42fc976d0d9d5c5e3819708ae030f4c6aa56ef86aa1d3275bc7011d6d5bb61ec8bdeadd7148c26b56e18dfe1f22b6ec7790f955b262e1845d0a66160427488ab11795b0e2ae85e0ad7b0074018847cac93592437586f118a15ad629d8353296d5ac6291862aad470d54a5b554f8126026406b80e52a9d008e011823905ca03cab4dc54d09f9597e29b853b1941567e26c95778a461494a3755138cb61c0436854c399ba52a62fd8cd0a8fb037c3125395a72a476c31b9136a72b18cc3189132a3bf44d48ec863523bd487e1c78391006541863318238a0bf0cc48c8505d8a76481a82dd71d09fd3aa627f81110aad3a9e19b82ec9d4703c43124e45925649ec9094d6788360f3263fc44709ad31ee63d86f10dd631fa564cac90dde1bc43758c4299ff14cc61b4cf58dd61bc46374ced8a52125a65dc3d31a6131f617b874c834717540d147618e061b3c3b087ba8b9b1eb42e64c7b9d9a1bdc63e4c7180660e3cb184c41848a497a564cac91c8a1bf463d4c03888e136a564c6f50dee31024fac9f50dee1bcc63849f59d8a1bec63d486580a602ca3b5d1ed23e612947d34025804a33fa1bcc2090c75068e0a78596804b00942b481a30ba252fc325858f2e520de443341a3804a15a42f88191034627d436083ff07da51a43b58ac919da300c67a965f0df61e0c49888292d2a04f4a618cd88ed700942b481a313ea1b043b586bb297a32ec58b476b8ad217c41f6946907fe0644432876b2d6a1becbbb476b8ed61e1c3d489311052359cb4a476b8f0e31f476382451ace1dacb4a4d67827a) (ReplayFast.packedGroup 6 0x561e28b92d0a12f425cac35929afc213541c98780b24f1994b915925826e06aabeac4112fa9648e69e840d1b3564866d1840d1a91647e3d487af1b0564762018c0ab2371be461359198bae173c3115917803a00c42404e458dde3912c8ac37b081a4f6ac89c0e101ae085a504c7af0f562822827c5370c8125be7b1877b3029252e049809503b2252c4b7904f32213f5e16980990126025c04a809d20163f5c25c8193141164464cb990b1319603e2399816aadf0394c0750c988060d92526c7831499430e93e85e4a0a303dc01b807527f61faa825d051208f3fbc0dd90c8a07b55bc81e4fe99fd2430c0dd904a9f5706ec7f54f279f56411a17fc2ff32223c9c17b8f2ab2230be417d8f56b0b7038c0708424a6b7035c9ff4f73812e025420d83769ec7026404b86e69eab3d8c3668f728b1b16342404935926a4d6caef4f29932e616c169897685ff3ca47aa82ff1ee90e4e018802f07253d3e2398f4f2929643e0178575321b17d4a1f85eeb217025c04c93d4b213043c05a59078cc6094ca4a59058b82492a9cdc61b2735640e359925d0dc14c5e93a818492474c5c4915901aa061a4411d8275059563fe26486e0b1fb336c29d8ca4b1f7086c153827eb1f32d74674824117f9338e6718c69047e2f5a95fd2bf0ce563de6eb814115e963d63f28074b1e70a7c16558f18cae556ac77c6f30dea38a269cc6ed1a7163b6101864cb1d7199437158e98cca1ca437158e58d6663941dd8780aefb0b4c8ba977d23fd639e2cf925cb1cb0d14af158e388a6179c26e58e1825a00cac6fc5690b2263762fa96330bdd636ea9782ecb1b34a8cc6c45998b321e9a8aecf5d095645729dac01d276963661a283bb052d635e02980bab1ab11cc2c75811b02200cac0ec52b3039634e394946eaef31bcc15982b52ef219eac68c52b0a4650f2c67c56f2fc163365a0835718a1585e08180ff22512236a3793e9250111ae2e98596816f10fc25f888d08d5012e02580b6a6c7157432c84632c2e12e49b158cb80b6163ac64c41306f60f82c63c36305324b9633292e4b18b1d5cb2a47198e3250f2c61c3ad317d63060de81b71fa962fe1988280af671ddcbd958bd868a0a5ab3ec5152cf962ee1698d73097235e2c5cc7350e7214ac3e658b786860bcac5ac51b093962ce22f9616ad5b192c08d864ca19b1e144804ff3ad5a3a827eecfdd037606dc7f94fdd9fba06f48665047a08e3efa81fd03f1f69413682281b920a9411e82b81b9208d40fe81f81b9209962c67de8fb51f7e145410d843d09464b82c57c02f02dd2fd65fa8c8d047e304a5fac24304822fd2c56c6cd1465626e01d989ab15700ec03b58a9855660aa851d0a31e6612ac84f58a7805611fac52c12702b9628ea9782eab1431a7414c589faa5e2222c4ed2d9285d42060f09080b1370ac403a58998dee1bcc618589781b603bc2aa5895826a05ba63fc51918fd624e0d5988f8036623ac48c37b07c550fe0fe81aa8ff3023c0468fd685b7087417d82db0ff250fac47c02f08fd6236018802f0726112ac45c21b04f9422e1d6908ab0770ec4c1d53bf822e155c93a85510a3213fa9cac107277d477e9ca91deb11308bc19f8296b10f0454c42c33906d9620e290844d093d6206a28848b30ff003400992bab0fb50c4a9a8682a7cf129c9f3587b888e5baac3cc5170e2d61de30785f0ae3f0d1c14e460d8c1a5c7c2f758758a0a1502c39c77b0be217d422a96eab0e3148c26a586f8efe1de42dc586d8a6a117c3a595992c2d61ae2808557099213fa38ed6b70e3a1b82c34c8f51281619e26985eea5e75a749799502b0cb0deca2c840d104221c41f1586380ba4032a1ac61b286961865cd8b9d0e022e7ab30c3252cc12eae37a8baaa0fb41f41ec83d71929617e0f881aaa6c304249b04015887e012400a533980c24ce2c2ed2a30535616e04b8093063e25bac2cc6a30c4d615e13483fd111161561138296a82b0ec4a0a58538a2657eac28c5072bf54d9608b806904064d92c27c097067e03cac26c50d08821222c22c12503ba066abdfc2ef05d608dc370560f8262583ab6fc1ed02b55a1608b86432f7d296636e96849487197c3714a218e361b8a4e6ca21308a294c4e68017249617542fc946f14861bfc1ec897f0d8e1b145318a590a761bccb6f584b8baa492aab2c40b2ac9611e0808078b08b61144e6806d00d60f4cc2389eab0930e241e75847879e0e24bd449078dea241ac22c7970f2a27ac1e989ccb087145410d92e0b08312dc370583f86ea0f8ac1ec6cb0e7160ee1d7917aa15b01bc036806b215a423c34590a4a12f0ebc1d69096b07305042c3583780da01aca7fc77d0eea0f3aa76d4ed00f1294e00b85f914a6173ca7f5835868660cea9795fca99f1e2ca6755718a0e55c220ac1e70829028e1d880a2816302c427f46cf8dda1b3aad8c6ed2b61010607d8040a87f03e4a1f4dab8f5236aa6dfc7a91b7d60c63cb920c8bbb1eb42ee52d7866a4b5a796c0651e5950b619e942c844703fc111518b80c6462ac17c3ad2c714b8634592e12bed048e0ef8122b05b12bc01e8076b05721043f58075000a09f2a1cd5710952499c4948011000650e2c14c08d1e49410e3c19042a8d71e44a3587c8b04f016c23e58258f224832c11c11b260160862e98590b03f0d5421c54798e4a51e2c0ec33d2a19))) (q (ReplayFast.packedGroup 6 0x5a4281849d00d605a4cd399a9031e66847e18f210d363f2428885171f823f1c04c996d28860a547da59a9b34e3c8406180d30a0605a41d399a91f86141c282850b1f7e3f047e493d931063ef434286af305a3ed43f282ad259a0a02cd4d9a71e42030c069850302d20594035965d1f7e66a4289850d0a2a3f1c7e08fc90c8666ac04c862b0c4a3ed43ce85e7077e0d1c3c080f32b8e1b64353854d317159761d393d9316a125c7de86850f42507401e83bf1f6a0ab4b2e596d82d265b4cd5c52d02ca0e9ccd48fbb333601ac0bc94fd333e3f129abc32506563ee49ab8fb6b35305a40b2806b0a06143428985151f823f1c7e480990f8e495c31586433345669e0b48177334e3f0cccd8fbb077a0f14cd48fbf0a2a4d941a48fc8b353507491359a782d26682cd1c1693346063c08b99a11f85669692e8fc0b34753f4cd0c5070a0a142c7df8fc11f921a6cc41599f8186034c28184ab0a1a14547e08fc9013203cc1a1833d1f6e3ee410f82ab333b09ec960807cb33710cc7d854e9889653a2ca6c06d313601d47d98035044e00f4019844b1f794f9eca693e6ac3b077c0bd8faca7cf652c083850527f25404b0e81df1f5a05ec7e2999b27cd61d61e08fb4ac3b4fe47de81150592041c22080670a0a0244b0e848b25ce22cc975987506424b12b0ec52d096e4fe427d9501022a0b24342923b010e2e3c7d9801d054a58747da599b91666666973984cb32f0c84191832506523edc7da8fc9045e0b04c505995b2ee3ec4ca6c4a13299664619281090a5614947e38fc133226502cc9c17b1f896646048850700ce65dcc2692e725d607b4cbf5959b2ee3ee408482b1007601e43f2888f32b23ed4cae9990b2b365dc7dc8109056200ec03c87ed10c21f9444799590d0a6624cc8cfc9331f1494cc6d84d1f81662e0bc8fc4b3133ee41588109065217f43a3953906b60bdc7db5959a6763f04292974f1f91621ea6e80df00621a8c24c585182260454b1ed94b1f61524611382b905314d9628999591f8d44ee89d8fb50226060cc958fc51f7a0c9415483b126ca3ecc9c78fc330a2225444b9267257a057c007827aa6cb0ec410d96532c7a211444c95faa2770d342738fc9022601a424383470d3a0b04a9c8299053a54ac0c18fb700520e2c7d9831f02ee0bdc1578b430b6e495ca4844e782ee3eb4c438fb922763ed416081771f5a621c7dc913b1f6a060c7e28515022664ac7de84a32bf6225497392671166139c1d383af1f760d14b0344e780d2057c0b094f103b607ac0f680951f763f1c1a2936501e63f0c29184e726c144ee194851532c61a2c1d882811082211493388992276057ac43c51527f23ef40c18fc5094657ec44a889725ce499c95e88b3310e3ed4199868b07620a0c007815eb10f4fe47de82c90226621c1d38850b10f044c96781611f5e076c05f81ed012a4d2c7e385230a3a621c7e08fc30e8261d2cc3c6cb29c63edacc2d34b33073ed4ca298b0b3030b247dc597f82ee3eb2cbec10300f165ee1938fbab2f3089c50d59778952129c79081831f8965d617b82a306b55d3e2548515091d581eb03808690a30af4ba7808685b30cbc16c88510e2165ce29198e2b2e305941e6596f861e4c62cb6d25d1f7d65ae3e983ff2d1d65a621f992b1f7946560479194b28f01740ed81e303c2077c0ee8fc71f763eb47d7851d0c8616840358095026218ac31294db0f8a17a41de822b328d659e47192bb0fca0014b135965811e02447db8fc10a3253d2c7ac28125aa4b3400098f4b2c70a8c1558fb31e426586caf938f1f85657ecae8f212476044cca0595d82120ccc155995b895259f263fc4f118fd246e15182f71235656628685071f823f0c04c9364b2af13c47de59558bd649b2ca9c3a70859654619292bb1062087c7d993591f6d653e1a4960f88623eea9a4d3491f59506e0ed81df03ba506a465c8cb1f5d22c626f81db11623eec0f381eb28373ebc7d688cb8bd6583c0988401255122c629180bf019e076c3e393cb2fba10ac3a086cb0dba0f742a08fb7283622c2344c2b11f6517f67dc832902120a84254967d1f6a1d1c2838ed505763ecc01d80790fca1fb43f788a110c222d41ad93610a860bd437e82f708623edc7dd822f11961f4c7d786cb011a1c4438993390d1217f43de594983226524790817b02ee3f147d884a3329b3ef49fc994b886e3ee2ca4c1ff00e212ac25284a91f8a3ef47e181790b42147432194250c56189400d802f026604d43e287810cfa11fc27885f4b28f112c0195945a47a650e1528fb2b28310dc7d84903866a142c24b84990b5e16943428fc71f8a1edc0f787152882234c481593f8d7e1262b41c68b087a1454248533f8b5e5a0c7e385570a2e1edc0f7933eb27b0fac2038888b277142c08182b50e8e501403e55638d32558a7d2c0f328f2503c28e875c9f333e947cc84a923d53e9625084a51f49369e3d58da6b27302cc2804b83977a103c5c14dbb9b7610346b559379aca10346dc4d0b8822103c6854d0d8822103c6864c198b46166c3c04c09981230642068c24b26b169c2d692a2a0f316cc3c04da78f5a1ebc6d344e589ce41e42728fc289cf139c2708fc0a747040c9d19874b267007c24c59318c2a503ac97c4e130ea1b3445888a3097d64b602d8158b0eb1384c3a537b84364deac95c051010d) (q (ReplayFast.packedGroup 6 0x3ed47dc93f9068a045442880871f7a4d941d395dd803a10f414c86852bba0582cbfd3f91f7a10f41d3834526ca139c7d881df0942122c44a926702c1616e1d7821b054a0cc413d913b908220fc93392eb0012056a4d7c4e73335164e1d78fac89cf044c4d78fbf09ce164c7e48fbb22763ee416495ab867a4c724d7c113135e3ed416099a1003e021a4d7d5ab1f7626bcad58fbb04ea044c0c1992b010e3f147de8177003e66a47d683c92c5a0edc0f58fc916d612b4b328fc2a27726bc89d459389ce3f24c2d8fb532fe0b247dc85930a3e66447e1597f89ce3f2408999af1f7244ee89d997eb363594c7d959af86924c72c2dc11330b662c61608086b0b70b0400e834505321a8c34e8fbf09ce3f229e9d3d302c156aecd78592a62352f47e049af859210c47dc4593822648ec7d9821b04ea01a40fa95ab1f6e0cac2c982a105923ee418f99c305ee09ec41e884125de499c98883dd31623efc2738fc9069203cc04a985b135e3ebc0b499b0b16301a408995ab1f6e48ec7d9859305923ee4195821b054209d40fa99c304f620f497794e3338a3f243668fc10d7e52f22c9c069022656ac7db832b03ea48ec7d9821b04ea060cc95808702ee3f147de8019003e00d47d680f32a220ec415283491f720c7c13d8fc905ee20f4c588b3f106e125c125859308c22d02cd7d9af1f6a0b0435194e0b35f14847e0851b1f86149c2818069022607d4ce28fc9338e3ee449793f9059266a4cd759c78666044c91d8fc101223f1c7e182a902123ecc10d827502ee670c7d6827b257a576ace2c3492c5a14a401580f2b3873ed41d8997eb2eb10d47d8472b87be067224acfc90e8e142c0848685064203c424a8fad00c607ac9358fb5067e1aa47db952d11aa1c4438a86cd0f6e3f047e3872b29e549ae0f58063076e0f4497592d3107e003c14143d18012002c1e849038e8e0424190834506823ed47db995f32c63ecc8c9926b32e9125624a8902ac03023c10f88312c023ecc15082ab27be3c82395c2cd123616bc3058fad0d0a17ac7d7936b1f720c8406e99c30e563f0a9b5c32106720cec7da8fbb043e0edc9b559c3821260a29b5d36b0505246e7e480dd0a16145428b85111f863efc7e38fc131d649b4305872b8d76491a2ddcfad03da3f1c0f28faf0d0a087cce18fbb06763ee41a48fc90f3e03c407480e30b76125439599551f821b3448d8fb3045600cc09b9264b3870c840f583b72c760a0a395c2cd0e5663aac45c6851f8a0c84028805d1e423ecc08184b331561f9496699c31f6e0cfc7da82a73115670e7d98685059a66e47da8339051a3ee418f82f705622cface0c1df03c266fe7d683c11f7566ee1e0816f2f9f04ccbe759b9843a0cac153827c99db04747e185050a0e14242858fc11f7e3f1c7e4844d0b5e33b2960d2c100f1631e08a8f21007604647d8811d1f8603d406e81df318e3ed4cdc99b7337d66e607a81151e4204647d898c71f6a077c01d80dd33763efccdc99bf85320a7c15083a700ea1f94cdec80b02c166ee08c8fb1022a3c8408e8fc301ea50e2cdcc03101be1262cdbc5050a0e14247e08fbf1f8e64d4c4158c783be0cac963534186460bdc9a09310ad8f07b40f18fad1f6205dccac8f20abdf0d1401681372bde1e04b65879f053d57be090802f005a02541a2806d0d4e0a7c1d399b702be205444c940b1f7e5b1c92b93cb2bde631c36c8fb91f8210dcc268fb132ee53f2cdbc1fb07760d1411783f705e61b6cada96cb255166d640599b3074e0f040b08facb3671a7490159b1a59e3eb2b7ac5af1f8d48d628492348ff717d4316435f87ee579403782030a4e53d407a87fb1f720454790835f24ff4b1c7da435fa34a0d7cc4495390f420eec35487808ff70fdcaf28527040653d43fd8fc124ba17acb7a85ad25521b7c93f47fbb3620fdcaf28527040653d407a834100c602442828805114e1fec7e293b70b3e3ef4a808497087e12fc018968b8d960bca3fdc06307ee025c3fd81b52a2a5a2ca6a801b005e1994bec59b180c652f4bed94d91f8200bc7e29515036a1feacd7c1831f7a13eca808fc5335b12b45c75665866666b49c796651f6566b6420926707620582cd5c00f04f9650e150811727be650acd4c04f3285668e150923b010e3ecc00f99a1054a3ed2cd0c6a329c21262ab8c6850eae1cf2941c069022a03ca468c4331f75193e25484ab1f86190c7e245c59f8e65b403080f50c9e17142548fc329fa04747d892831f72078c7e080912a36668419298751f75193e7e388d1111e18bc10a8fb103c6180c2ec95710912613421e8fc11f7a48a43275571842a3ec42549570a5072284468996d01be171425284a91f7a3f0c223811d245213c42a887551f72176426b87411f921b2c90083291f761c441e0868b1f6917160b4996d111e17147d892832ae33f0c08e994aa50718d46f245c5840a53f4107821502f212a47e28631162655c4afd84891186110c94185c4897b04747e181191f6203d406f80db1f7a5404c1684af0fca1fbc44388b5097a14fc2ec862f0c6a18947e359a183c20c9c47159479f720ad41028071023e063c07a9627313600d40028fb3328e1a04b008fb5044e0aec50d599f811e0cb4975596d82ca01ac1d38503334e3c84cd48fc5334665b47df850d0a2a667c7e08fc91f6a02641a380f2b2db) (ReplayFast.packedGroup 6 0x4c547e1893b1f62041c28394df1f7607ec7d7982900e63ed41928fb929be3eec98a8fc312763ec4283810728723c840398fb5247a3ecc15283b13391537e98a8fc312763ec428381072872537a49dd3151f86141c0398fb509ce07c40fa8f211f5e3eec081893aaa4348f47d954df935e3c82a00d9cb1e414c56a6f8f2109ce3ec40398fb528023ee419281052629500607699c6a62b01cc7da93151f8e66c4a90808d00123ebc0fc81fb1f5a3eeca0083b732dd4c5698a82011f594c560fe8faf04063eec0398fb5076e4c54cb7c81132dd66c628999e31f7d65be0398fb529be3c849c799b0aa43537c790938f1f6601cc7da806503b603544019267257a65bca908facb2df01cc7da81ff1f760eb4b295521a9be3c849c78fb300e63ed403281db280253c40fd985b1f7550060398fb503b65002a6fc0731f6a537c7dd81ff03f63eb47d7952124ce4f22a90d4df1f76080c7e381fb03ea3ec407f95211f7e678c7d7808d00e63ed403281db0fd64cb47d9996f01a9678e28b850f2c733f24b1c8fc0b2df01cc7da80ed06560c94cb75521a9be3eec0fd8faf011a07d47d880ff04063f1c0ff8fad29e201cc7da81db01da144ca9091fd1e4a499c7dc832b0fd63edc99693271f65537ea6f8fad03e6666ab1cc44d2c59537e0398fb5076e0cc40ed963929be3ec407f92c6ac7301cc7da8813257a0ab40398fb5076e076c07690bd2c724ae40808fb332df3edc7dc9327861a4c9a3acc7590aad4fce961807c82bb0bcc26e83dd27e501ce039880b02ba3eeccb7999ab38703bc06d8556b2df07cc2c994deb143041408098879f62139c790415d80e6202c0ed81ff03f605747d6407380e61f94c43828985123c82c43c073057e0aec7dc8fb32c0f0404c4d54df83e607c4a6f55dd83fe07eca6fd9ef1f594b5e273963c8513139cce18fb080e701cc0f98fb1041b07fc468407380e63eb496b8fc929be0a2410654dfac0e4b5c7e48fad01b603b4c438fbf2bba1a14a6f588781da621cc4ec6a3053108367d6807303b603b4790820d01fe65bc7e2816124ce1fac03e8075095600ec7df95f11f654b5ec5080db003a021c7d68f21041a3eb4102996f030d08367d881f51f7607dc7e381f11f5e03b41068299052e628434283a71f924b3c28b83351026679446a810125ad08367d881f51f7607c4a788faf00e603bc07680e701c23b5476b82190462089c1178fb31f6e0fec1ef820d152a071441587b305fa0b5cc4e884ab2df3c8403980ff32de3f24c5082271f6600ec03a87e5101623440ed81fb02bb53c40ae596f9e4203fc03981db33ee0a24cb78001000600ec9698fb306520cbc4688fb933c63edacb7c073051203fc0ed996f00ea0024a9b596f80c201cc0ed80ff05124cdc95b8faf066a07ec7dd585380763ecab03c0db01da581a039c1db01b603b4150996f1f5a07fc10081f31f763f1c7d8807333e60a740bd8fc533f618cc7e485170f6e64ac3518fbd30a63efacf9c2a100e665bcceb8facb2df0a84cf9996f00e567ce15080ed052e007406d808700e565becb7868505421a743518fc91f7e577628a80db32563ef41d384e71f6267cc7e195dd135e3eeacf9c515087a041c25099f309163eec44a81fb0406499ca7896df1f8d65be15080db01da537a0b5c5151f9101ce0768f2100e654acce640739e4201840ed80db01da1a1434e86a30d423f247df851500e63eb40ff81f9040207cc7dd8faf1f8e3ec419a87b7011a03fc53d87fd10063ef497788d50e2a1d040b58297311208647db82d705ea0d4c1b48fb882d7039c070829305660efc0b594e91f6501ce34e8fc90d463efc28a8f2100e63c840768297044e6732039cfbf1f921a140ed83a702c2205444c848f092201cc006801125a60ca41978fb932de3edac50c0ed314167f67e3820303ee23447d859fb81da059434e829cb0a7614c30399f991a62252cfbc5150a2e14447df8fc731ce3f0296bd2d71f71679ecf38fb0b3eb1f94405942ea9bb0404ce74289874e036c076829731120a741138fb71f66023c19799f529ba0a2479059f5875e3eeacf9c1db066a1454cf8d18b25b6023c0068fb709221a14a9c59efa59e3ebacf6c4351f7567ae1868368b3d35b2c24b59e7886a3ee2cf2c127011a076c1d792d2b3c74ac420c9506ab0f4f647de54dd83ea080c7d895871f8d0a2614494dcb3c31b8cc7159df810e3c82ceec529093d676e1978fc906463ee434e98c6b3b307fc0b759d789ce3ec4ceac3c111a1674ea9a99cd85663eca9b8c11926e1663615082c1057e0aec34e8f211f723ecc01d99cd1f7e12a4cbe87e5108e223ccc69959328166367dc83470e721b2ca718fb72caa6632ce8c3c12c1d673601d869d0a5a14a431399cd1f7a1b2c257997d0fca211c44394e31f6e59547e084e50a0a10fc25f59cf857e3ee2ce6c3470a521ce2c28c9af1f76141cce48fb5068a1a14c2882c129bd672e2739940b393139c7d8810700d26724342868b1f924f9c7e099cb022a652ace5c52501320d2407981fb1f5e02349c38f251f6e0c94c628fb8b393086c2738fb103be58ec13f59c5935e3eec2738fb103be67147da963b2ca60c841928fb9338f0b2499759c589ce3ec4aee99c3857a652aaeec345022e139c7d881df255a021caee8fbcb35f26bc7dd84e71f62077c15082a5055e))))) (q (q (q (ReplayFast.packedGroup 6 0xcac7db83251f720cc47dd80d3019e03340648321024200b43da872d05da0bcc18683dd07ee3ecc7d7821b0bb6577c40c881f0fb2235c01d86051e4218d413b57e386663f24039851f26ad5b463e186db0f0159963e487750dc1509e31886351f8a3ec42d284e71f7e3c84254984c9833149436c951c8fbf5994c9a8fc7046208cc60c8fc5045e00c400e84991f923edc197808f0206037c2908fc10dd21b3430098b11e411806318850b00c212cc6ff8613284e4d0c70a8df70a8618043ef56658062126ab2dc6cd1f6d58ee031806530ea3eb2b01c50b0a2a14447e18fbf1f82026449655e9865a3eda008c1eb0fd2018c081999f1f6e1f9444780090022238c19883271f6a3ee4af48f212c060afca9c561d886604647d856038d0a1abc4928fbeabd30af434e9538abbb040cc168fbd089601dc25484b31f7e3f14a1886a31832126aa6fc1eb00c6040c0008007000600ec0ad8fb3102a4b64a9a88990d0a24947df86af1f92526e285833525d5505e0328103055a0eb495c883f333e07840f58fb11f5a05e49f9d3b31f894c9e19b9326a69f0aacc23534d820614b47e084e50a0a14fa99ec52900e60cf49418019125d48be7da821b1f7e57dc422883f257a226428a83330d1601942738fb12d0612442478fbd001a01449178fc706be3f0c08184a7100658747e2522f89ce3ec40f192eb01ea0414cc080868c5f139c7d8811d05920d7c7e381e300e601a49ad93011f92145c04393f91f7a4e3c7d9875b0d0a4cf47da821b06664d347df892d245e66a419d862f04fa3eec42087b7282d4d36ca195f7108a2264b41533d80e601a408e82c926b64c047e4835f1f8e145c043801f271e3ecc42899a1074e675c7df99c51f594c0619e9300a66703fc03b531589ce3c847da82ad1f6a1a142738f210956145497498c32bf2464c7dd8fb31f6e0cec99352e9908a4b3444c87e50916001c03d52378952040c28a832f25d207bc0f681e31f763eb47d8833b262a1a1491b5315867612a40818515262a48de91b82a12cfa0afc7da52378232040c1b681790e823f143189237091d4c563458fb5057e0f04b3652e98952040c28a8067065e023c47187e5262a4ba43458fb52a6a3ecc01d99d300f14ba6047832f0a2a019c08188051132238c3f284a925d14c560338103100a226447187e509521a14974d60312494b6e081806709ce4fe47d88fbd03c612849745235aa720a647db821912770cbcbf148d180e6139c1648fb126b64f9c7e0852326964a0c7da833d0d163f22301c0dd0a461b74be198e30f8260ca1afc51d022e0d7c7e286430aae1d6c96b435f822e147413c8fbf00d201cc9c78fb333963ee416493f926b63ef4079934b087a128c19e8fb51f92650cc21427984f2007c49792d684f35f6c13c827f8d463ed213cc527092e16bc7d685a72fb61a142738fb100d201cc13c8fc30c06040c34a869b24ca3f24199982924d609fc7d78fbb054266a404a83f5026e021cbec92a901ba57a213fd7db0d0a149c24b85af1f5a077c13f8fbb02064654c148fb706be3eba301c2791f86142c106427f876e58ecc5f42798a4e125c2d78167041b58b47e441dba57a573a0b3c4e71f623eb40ef966480e7059c79084e71f6201cc7e3820311a101ce0b38f2109ce3ec4039820d1f5901ce98a8fc30a12059c79084e71f62040c49d8fbf00e63ed40ed81fb1f760cc41db93330d0a52f47e0809125b5076e0398fb502ce3c8413c83251f7248f47d9821b1f5e4c547e184e71f6218d4284893b1f7e076c1d893c9054a204c40a92bd11ae09fc34294bd1f82176c30142799f5e0234a7893151f86142408180731f6a076c1d892d282cf059c98a8fc3020624ec7df80731f6a03bc25984af1f8a3ef431393d9276e1a1434d85a51f8e3f247d699b1066649acc148fbb03f63eba0b3d3151f86059c28499fc82cf4c547e1810302ce09e47d892351e424cf47dd81ff1f5a07ec7d780731f6a0ec49e48813086e4af47dc923d1f66086c152827ea67b09e4ccd533380e63ed498a8fc302060cc49355235a62a3f0c08180731f6a48d4046800100123ebc0fc81fb1f5a3eecb2d9428a46b09e47d893151f86040c49d8fbf00e63ed407792351f921a6c3138fbd267a0cc419583251f763edc7dc8203318a3f1cc1684e50c6a4cca99ed3151f86040c0b380731f6a076c9a75235a62a3f0c081816712763efc0398fb500ca076c077833325d64d343f482a7305a01dc7d98fbd006a000c2228681092e4cf4a4d88931e5b16947d64279a62a3f0c08180731f6a076c27381f303ea3c847d696d11f75040e0818107310d09de2738fb082cf1a1413b8f2109ce3ec449d8fbf262a3f0c0398fb501de126424e94bd088a113c7e084fb012254040b38fad1e5a3eec0fd82031f5e17dc7e385db1b8909de342893b1f7e01cc7da81db01de09dc24c94bd088a3f047de8091007a0ab499c427780e63ed4198827904ee3eec9f995dc927701cc7da893b1f5a07fc7dd8331262a3f0c0f98fb1020e537c79084a90a0e65bc34592351f9165be15687d4a46b4c547e1893b1f5a07cc7d8810703f23ebc04681db00e63ed403281ff1f760cc41008fc729be3c8425492350e8203bc076868528d21cf2a6fc93b1f5a05ec98a8fc312763eb40f98fb104023f1c31a8fc50ca2129c0b38de49277) (q (ReplayFast.packedGroup 6 0x3edc2ec872a876b00bc387983330123efc40081311f5e023406681e705123ed40328133026a009c010807301e641e440288a71006213c936887d103604840168ed508825374afe873f1f6e1ed43e0821f07be105416b8781109206741dc83b50caa1bc42ee54dd80ca01cc36584c30bb260d43c086db29b960d63e085b10c5960ce387880102623ebc04680cd03ce0a247da8065005e04cc09a8027004201cc0799079100a229c936881b024200b47e398331f82176caef83df1f6e57f436d86cb0f02130c2208fbf0b666772c19cfaf2b8e5eb62f884dcab8f019436586dd29bb5eb47db5079a9ba3f1c289850f1f7e3f0460cd9dd183241e2a6ec07330123efc2838fc329ba14347e054dda9ba15342a796eb2b8e1c6c3c085b10c5560262d799dca4db1c3c40081311f5e079c1448fb500ca023409a8133019a00bc06a926d1f8e602428385051f7e3f042d786ab310560260178133026a1c3c0988faf03ce023406682891f6a019440080d5004e0084039850301e649b47e38fc329fa4d9ccf354dd8e721cf436c94098f821e02936c5131f7e1aaca0548018042009c03980f5020603cc28f8fc28e1f04c47d782891f6a008401380731f921c3c07a810301e63f0c28d851d0a323efc7e38fc10bb62002426c6cb2bfa3eda400d52533f24802387cfc902623ebc0f382891f6a019404680cd109a49b440180d525d64af446992e70e1e50247df868b0922004c400540982623ebc0f3802f0b5e16947e38fc50f6e5104a088fc28e1f04c47d7808d019a079c1448fb500ca49b440188d5257a00bca048fc70e1e1a2c24d8fbe8e1f1edc1448fb5019a00b4c3c86cb2bfa3edcae783a70e1d50261448fb500ca04c47d7808d019a079c9368803257a00bca048fbf0d160eb4b15965332c60ab47d98fb9247a3c82936c1330262145c28a85111f8e3efc7e0926f310521367e482891f6a0194098802f0d0a21343cf87990f421c3c936850b0a2a3f0c9138fbea4db1b2c3428fc91f5e079c04680cd1006035446a881b0e2e1edc7e398d103ce0484039862d0bb2103c0ce470f82623ebc1448fb50266033401695fd1f6e0eb4387484d8d0a3f240988faf03ce102c1448fb500ca023409a8133019a0484017801b005a1e04332865d2bfa3edc1fd821f07be213416b82dd05ea1b347e08d0f01aa465440d82a1033a09b42ec8fb324b609047e387d10f6e36e2687c133026200bc28b850b0a2a3f1c7e18fbf24de489a426c08d019a048442692ef10361ff40ce85150a2217647df926d1f811c3e0f3840b00ca023416683df2b9e0fec6878841107e21f4975870f08290a260b182888d6353f408e963c8d530afc2fe4289826a04cc016829f05123efc1e3c6a90d621e02144c135026600b414f86a71f920a5c0988faf019a0a2415e8f2129ba60240f48fc70a3a3f0c1e385fcb053130cb45c3dd2d15602635382bd1e423f2428a806705420234c0442bd89ce0b24b1e4289805a0a5c1448027004201cc07980f5026a04cc016829f0d4e3f2428a8067052e0a840988faf011a033415e9809a56e00ecb65c2bb1f650af6013802100e603cc0f481dd1f8e3ec4a7e950d0bf909de34b8780819b0c8415e8fc9005a033413b869d053d09de15e8fc9019a1a741c683a7057a3f2413b80cd01820c84016829905420afc7dc8323064e3edc7dd86db07820f0c3c08fad02723ebc14493372bd300eca958fb2857b09dc0668321005a1bfc1948fb9057a50f4934c2bf05310af61948fb9019a0c8401682bd078f0afc14b42bd84ee0cbc7db86df06523ee419a8fbb078e3efc06680d3019e03041908121005a0e9c1c683c107861e047d6857702723ebc15e868524d23c84317997f1f8549a653d815b1f7a499c91496370fd63f0c7d984a931550af614c953505420af47d98f2100764cda1e3c277019a0f1c7e0893524d23f2249ac02f005a1fdc35786d9071a24d2934c321019a00b493493698d460a7a934c3c71f82148413b832f1f6e1b7c017838d33d10f1e13b80cd096e0f1c1c692691f760f049b48fc906523ee4a1886e0a6d33eb401786af33ba15ccaf7813aa4d30e3413b80cd005e0cd41968fc91f6e1abc36d8935ad9667723e9c021004e045c9b443c7896e09dc0668321005a0a7c3fb943c84ef03341e38fc9065e3edcb47833504ed0f1e0668321024200b43e9851f0a5214ac2928fc31f7e3f1c7e08935053e0e9c9d383c71f5a5b7c934984c878f00b40668321126a0a7c09a83c707823eecc1a95e8a74f12a4cca8f20926b1a7406647d3819a0c840108027005a01cc07987d305e63edc1918fb90d3a0d8e39c836305311f4e0138321004201cc07980cd005e006c016921f0fa61a9c14f873905321cfc1b1841b32f63ee2353c6a730111f4e01780270042006c90f83dd019a0c84090802d00e615dc09c857309ba3ebc7e098290d0a1abc7df87d3126a4e9c7e347d387fe1f4c1fd5829853e1cfc20d95fd06ed03367da833106563eec7db83eb1f6a0c947dc8073004e0c8406692831e420cc47dd80212a223ec4bf18fc306563edc1998fc901a60304017802d05e61b6c212947b071a5b2cb688729026a67747d6881fa8723efa066cfb506623eec1908073019a10ac1958fb7066209de1f58fba819b0ccc7e485251f8214a47df84410a563f1c01097e31f86) (ReplayFast.packedGroup 6 0x4147dd828902623ebc04680d501e200bc9e08fbf0d1658aa082c0f106823edc10f95f7020a3efa144c0d501e203740988faf026a04cc066802f0042009c05f81e903ba079c7e38fb11f76495c2739511068a3f247908fb91f6a0aac0828fbf2cfa12accc541058b5e498c24f40d582623ebc01781050c123efc06a81e927823f1a06ac027004201cc08280f301aa3ec4a7e83b91f924dc47dc850b058603d41da8fbb05123ed40988faf011a1cacca840d587723f2468780d482bb16bc91340d582623ebc0ee872b078a3f041dc8fc90586009c0108073020a03cc07a82891f6a019404680cd024200bc01680d51006206c46a869f232a1c5c7db86cb02b91cae3048fbf020a00bc9f0469f82623ebc0ee81050c123efc01787b527c20a247da806502623ebc04680cd004e0084039810501e603d406a881b0c123efc1e28fc105860ed47dd81350266048401792d5232a0e9c7db842f07ba06742ec84dd0dbe1e042d9869f093d18261dc8fc90586009c0108073020a03cc07a82891f6a04c47d7808d019a1a2c28a872b1f620774a2892bb002612421e2c3b91f920b0c013802100e6041407980f5076a3eec1448fb500ca04c47d7808d019a04840168511078a1ed43048fbf0d161cac7d881dd01aa200c4249195103623547e38fb72bbe5a2c38b472b81ea139ca7e86abb2ee59f47904609820a00bc24b83c50f6a0ee47e48511004e0084039810501e603d41448fb500ca04c47d7808d026603349378fc703d218221e2c3b91f921444013802100e6041407980f5076a3eec1448fb500ca04c47d7808d0266033409083c51f7e1aac0b6926f085e3f1c1ee81e92596577a355c3c51f7e0ee47e48511096e0b0c013802100e6041407980f5076a3eec1448fb502623ebc09a80cd024200bc24f86850f861fec7e343c587723f241448fb50d1621321dcc2c3004e0084039810501e603d41da8fbb05123ed403281311f5e023409a8133019a00bc395887d0d96229c7e086ab077241e43c086db085a3edc1d3816d043e4ae441e883f25de228c97582dd032a0f121dcc073076a0ee47dd46ab80e604cc09a83b51f7621f44538fc10e561a14355884d1f7d229e36c83b90f0121f63958105076a3eec09a81332ac65f72426c2c3004e0084039810501e603d41da8fbb05123ed40988faf019a048428687c31f8e21240ee8fb109ce53f4cbb87d51e41212604692d531020e9cca447c380ca02340f492d501aa0e9c40d842f07ba577a395c027004201cc08280f301ea0ed47dd82891f6a01940988faf011a04d409980cd005e1ed43e187c70f023f1c0f484151f82143c304c5db01aa234c30443c58d96199426199dd08823efa161c105026a04cc01782c324ca3efa161c02700e604141448fb505863f24cb18fb925061772161c02f026204cc09a8105004e008403980f305123ed4ab1907901ea0ed47dd80651f5e023406683b90f020f143e38fc703d2035440288d3114e0b0c7e084158db25eb21e2c73d0eae0aa47dc43b98f860f1421642c383d211042ed84c30d965f743da8608820b0ed47dd82891f6a01940988faf011a033401380df0a06041416183b91f7e10547e4938d0a5614943958fc287730b0c15082891f6a04141dc8fb70a06037c03281311f5e023406685270a4214a47e38fc11f9207a42ed8805114e4a3ccb485dd855a3c82161c2891f6a04141dc8fb70a060ed47dd81311f5e01cc1618fbf0a4e14842948fc71f823f240f486cd268d0b0e1618fc305123ed408283b91f6e140c03281311f5e023406685dd1f9214ac292872b9f8e3f040f493a733324baa2eec21f0a0604c47d780cd2bee1a2c4229195113207a42ee8fc708821c3e2918fc0858704141dc8fb70a06037c1da8fbb05123ed40988faf019a009c28d938d0a3a3efc7e48fc70d1607a48ca410585123ed40988faf026a040c4008fc31f92146c28e85191f7e3f1c2fb8fc10d16176c20a81051e42040407f8fb91f6205e47e284ab262a37d2082cfaf02063f0c28c8fc10a3a3f1c2ed8fc909ce3ec40828fb90c5e139c7d881051f723ed40818fc30a363efc3458bd1058648bc7d94415b2c63ee415699451e410ee628182891f6a04c47d780cd077207a40ee8fc71f6214ac293851d09ce3f247df8fc31e421a2ccbb996e8773140c06f83b51f760a247da806502623ebc04680cd01aa200c975880510364af446a92e7114e0ee47e484150a4214647df8fc30d16177400995f70542658c7dc870f0d964b14388470f805a0fac17945dd8a06122c49284a733263c8220ac1311f5e0234066850305123ed403280d51036201445383b91f924bac97383b51f7604840168fc1082a0bcc1ee95df1f8e149c7df868b0882122c0b19948882b3f047e48503011a03340328805114e4bac973880311aa1b2ca4484150bb63f1c293851d1f7e3f0c34584410e22122c29a84be882b140c017801b0986130421f84df08fe3ef21dcc503024200b4294852b0a4a3efc7e38fc10bb6577c2209828876b0a247da806502623ebc04680cd024200b40f3870f100249b440d83b50a0614a42958525100a3efc7e38fc1114e176caef844107be213426143b58e1e04d40999563004e008403980f324da206c387880102623ebc0f382891f6a04d40998121005e00b483c9833076a3f04ae395fd24b6))) (q (ReplayFast.packedGroup 6 0x62840328fad03da09e47df80cd103b1a2ccb182bc8fa703547d783f733d90ed6c5083b487bf149436e82f3035213721dac0651f5a03341b1c1ed258d0af6a28987f0921035613c8fbf00ca3eb4066808d0fa63ee4c5080d51f8e09fe2898f2481ab0ed47dd80270fa63ee406a802100e662841ef80f306c63f2415e8fb500ca09e47df8fad0f8e09fc283936529fa3c847d89953124d09fe1b18fc9076a3eec3e380270fa63ee406a802100e662841ef80f300ca3eb40f2808d0322018c0668121005e006c3fe881704fe0e9c21783dd243e067409d85d90ae65e5a13fc7d31f72628413f43b58fa63ee415e8fb500ca3eb41db83b48fa70d8c7e482bd1f6a01947d681e5019a009c039833d10020f7c94192c71e410f7e1b18fc900ca3eb40f2808d04f23efc03180cd0a06149428f88051f823f0c44c8441274e12221dac0d531420af47da827f04f23efc0328fad0042009c03985030a0e03cc7e1811729fa3c849f78fb081ab62841b18fc9057a3ed40328191226a3eb40f282791f7e0334090802f00e603c41a483431f763edc1db83df01aa09fc0ce85130a1a141c2ec8fc71f823f0c26e872f0c5a4bfc2b992fa86c70af47da80651f5a079404682791f7e03343458515103a20c47dc98a1076a0d8c79083b70fa63eea418c81d04f23efc15e8fb50d1601947d6833726d63eda40ec2791f7e0af47da868b00ca3eb440e83b1102120760328fad057a3ed41d88362902309e47df80651f5a0484010802700e603d408180f31f86147428c8fc728323f0215ec02d057a2044c508fb9067249a2408c81100ca3eb440e83451f760ebc13f481d811a01947d681e5019a0af44088121005a20c414f481b8a3a190c312481184f23efc010802700e6145428985071f923f1c7e1834730464d9cb1e42bd832209e47df80650042009c016807310220d1440d82bd052e0e9c1c6813b0aee15cc13f85030a2a144c0798fc91f8e1f1cbcb42bd903a3ee44088345103601947d681e5011a09e47df8063019a1a747e482bd0a2a0aec79088e31f661f94c4d481d805a207415f9308903b02340328fad03ca03344088345103609e47df881d1f86141c0908831874e4b4a40ec811068a0afc997481b8d0a09e47df80651f5a04840108027005a01cc07a8103314203cc7e18fb90a3a146415f93091f8e3f041d39418902301940c89135005a2044c508fb9057e4c241c683cc90233eec34e8fc905120d8e13c8fbf0a2a09fe0328fad011a079409080cd25a509e61b1827904fd200e28d8fc28ff701941d88fac8fa70cec1a08fb91f6e6284155919484f301947d683b104f11f0e1568fb48e5701947d68021004e01cc3954363805e0d8c24c472ba7d204747dd934b076e3ed2304c7410e8e4f2c7e44593807a040c9d185411f82137cae843b987ee3eda1b1c279074e01947d6802d01e20a7c146c3b11f6909e613c85271f8e01947d6850303da146c7e18103024203342908fc101224b4a13cc0651f5a0334017801b00e6126434282791f860d8c79084e70fa6045c7d8808703be0a8414693d31f690d8e1b18fb9314200bc24c8685019a164c93398a904fd0d8e13c8fc3005e126424b8021004e01cc1dc811d125a4c049a9891a84f300bc24c8685092e0334081872b1f8e167c7e282791e4218242c984b31f72204c9338363257a1fac7da8077000a0a0a304c02f092e1cac7e3859f1f8a03342c9881324ce4af425987eb0e2e18247da472b820600bc24c8685092e15cc0328fad019a04840f6850925a602341e88faf1f6a04dc1e34717b14260b434fd8591f790d8e013802d00e60ee419c934b125a580c1b18fc28c130aac9a7800504f5164e0328fad0242057a1dcc0651f5a048401783b906720cec19b8fb51f763edc24c86852b960f1640895ce877301947d680cd024200bc010802700e603cc07a81191f62077c969808d1f5e04dc09c926486c714147e48fc10d5e24d41b1428980ca164a0aec69b1f9104c629385211f8e176c7e04105853e0e9c96740d5903a213c40c883f043e0edc16b835104f501960668121005e04c409981351f5e023406a8289020a3f2419e834906860d1c7dc8fbb1f6e3ed4c5083df00ca0ee40ae8fbf30123f1c60c8fc12bbe143c965415d81aa04147e4833d1f720d1c7da82a906923eec1a18fb727ee03540828fc9068e3ed403281311f5e0d247dd83431f6e0f7c10f833d1f72628414480f1011a0334090802f107a20fc977881725d60b740ce850d0d9605721dcc1051f9204d40999562820b03540828fb906760cdc19c8fbb1f6e3ed41dc883d078a1a141d695ce878b0ee441e80d5020a3ee419c8fb506763eec19b8fb7078a3efc1d68936878b03540789384877304c47d780d5020a3ee419d8fbb066e3edc1ef83391f6a087c14480f1019a048401792ef102e0b740ce86cb0d9a05762ec84dd1f81041606a81051f6a0d14b07410581aa037400d810505420aaccef4105b1420a2406a80f102623ebc04680cd005e04147e3851702ba3c841da8fbf27c262848ca8fb7068258ac7dd43b5b1421a2c41899611f650576144806502623ebc04680cd10064af40ae8fbf2bee0b0e00292b682bb03540788135026600bc9324105805e041428585151f8605747df410580ca628414480d502623ebc0468135026603340178803257a) (q (ReplayFast.packedGroup 6 0x3ec40f183df1e420f447d6806b017e1744abd442f857e56f21efd28305924ffa1e8c07301fe4b1c9ab832b28763eda1dac51f0eaa492c919432d80c2480c39b8fb71f66023c196803b256d076e19c81db1f7e0a6434280730d3a3f24b018a7b02060a269978fc283b70ce4c4e4139908e1bfc039834503b63edc36681391f7e1a8caf88fb329c63ee415f829900521f7c4968fc283b7144437f84b703b63ee415f9539287a65aa0edc22f01220084c5081db24060f04b1d8fad11c607947d78279b27a54520edc88f0d0a1a8c7df8441092104e61a28441111e211c28886cd0272538c7d981db2a5504e62888441111e3ee409c81db8d0a124209cc2bf068a211ca95966d246a3ecc1e082f51f5a631c1b240d5a5523eba061c1e32a3502fe08e930080cb3c8406180d101a602fc066807300ca0cf49b340cd804200a400c802b01323f042868fbf0d3657ca05fc06d24fd01967d88fb933da3ec479080cd1f6a140c03980650f8e035431580bf2c4a3f042868fbf0d5e64d414c86c7275902fe03987c700ca030c01094f11f5e02fc1ee8929085e499c1dd83c30fd60ad4ca640d580e6515c34e93ca819b030c06880d3258d02fe06886290bb2586c4944065868e0d247da93ef1f7500860398027004200bc0328fad04f23efc06a8faf026e04e405f85030a2a144c28685071f923f1c7e08fc30bd6137426a86d90f021f0491596251f6215141a3833d06923ed47dc8fbb06be4fbc79040bf81aa3ebc0328fad019a0484010802700e60a247e380bf03b63f241ef852b01e60ed47e194fd26ee3ec4b058fb8876b02fc1448fc703b63f241ef83b500ca3eb4066812107a21a9c7d843d18d5202fc1448fc7076a09e47df84e732ee3c841e886ab91321fbc03e43d184f23efc1e88fb532ee009c01081db1f920a247e3981d1f721aa42738f212cc21a140328fad019a018c05f83b507be4ebc29580d51f5e00bcc2684891f82004c2f588b109a91aa60ed8fc907a23ed41448fc70042009c3548fb109ce607479082ab1f711aa605f81db1f920f7c1448fc7076a01947d680cd02421a9e0ef889283b70a247e380bf076a03547d782791f7e01947d680cd02420084013807303b63ee49bb8fc30d4e3ec40ef94391e424a0c2918fc10122224a353c6a7054202fc1448fc7004203547d781db1f724ddc7e183d11f6a033413c8fbf0d16009c273950d023265dc79085232fd60db4a9182a71f821d0444b8fb311aa0c34b2d87108d4f02fc1448fc7004203547d781db1f724ddc7e182791f7e0f447da868b076a01947d680cd057a077c7d884e70d55076e13c8fbf07a23ed434582891f8e02fc1da80651f5a0334010802732c60af40ef8fb109ce510c790995d1f8502fe1e88fb504f23efc0328fad019a1a9c05f86a91f921a2c9358fbb06760d047dc8fb732c6240c8c98fc3108a2264a9296831f8248a47de40bf81e20f447da82891f8e09e47df80651f5a048405f810331423f0c7dc872b067a0cdc0ad8fc91f6e204c34581da8d530f447da80651f5a0334090834906863eec7db81eb076e4d7a353c3d11f6a0a247e380d51f5e01947d680cd024217ac7e080910d4e1aa47e483491f7607ac9a246a98d4e03547d782891f8e17ac7e085d907a23ed413c8fbf00ca3eb4066868b24d64d547dd86cd06823eda353c0f105123f1c0328fad024202fc08198a11f863ee4395833d066e056c7e48fb7101a228c06a8faf04f23efc2ec85eb248a3f021e8c3d106723ee4c5080651f5a0d147dd81eb067e3edc04787fa87a30a247e380d51f5e04e409b80651f5a03340908021004e00b403983b507a23f2435383df0a560a7c07983a725a607ac7dd87c72bde1f4cbcb43d187a20a247e383b504f23efc0328fad024200b44008f2109521aa4342848f112a226493387ef102a0a5c1d3815e902b09e47df84a910230a8403e46a990023c8413c8fbf005a1aa2400c0d51f5e04e4017801b0042009c01682c1052e0a6434b97d88fa706a421546a98d520a621e8c2891f8e0ed40328fad0042009c0398fc3288614747d880f303be045c79082891f8e03547d782791f7e01947d680cd0242224c3ff8091094a3f047de85eb24510ed6010802700e603d408180f30a3a3f0a144c02d076a3ed4144834507a20e9c14b87d33142673a3e9c0d51f5e17e414483d1074e00b41da8fb5068a0a7c09c81370d4e1f4c7db808f00ca3eb40f687fb819a048444947d3ab6e4c121e8c3b51f6a0a241a280651f5a07b413c8fbf01aa3ebc09c8137019a048401696df102a22641e892d3011e02440068fb71f8212441fb86852d1e0a7c36f83c30f010f4601698a110221f4c7dc4289876a3ed40168fbb05120f44c508fb9067220443e9c68524d10f467dd82791f7e04840328fad05125b7c40a889925b20ed47da81ed01aa3ebc09b8063019a00b4969999f001a3edc248833f0d0a0f7c14f8fc9079a52743ce87b714d10f163429070876b1fec1da8fb904f23efc3e98fc90d160f140328fad03da0334090881107a24b4a1e2c0651f5a048419b833b1f6e3eec1db83c52dbd1f4e1da8fb900ca3eb40f680cd02420cf4400889307bf03547d7802f005a023c0488fb707be3f021dac0651f5a07b4066812131420ed479084e71f6220c47e48893005a023c0488fb71f821f4c36e98b69063) (ReplayFast.packedGroup 6 0x18062598631280a65f205bc1032b563f241448fb50d163efc34294bd1f821444048833300c63c847db821f0d9a02dc7de84450c4e126cbed97eb1f8e0bd4372893b0c02213c7e295db1e5902de366852d0a2200f425784e5087e02dcc9786712785181e41c87ec8b8f01bc079802b09310a2615f833905121a1415f95391f6e01cc3038fc9067256f42e38fbf00c63c84a1884a9246e3f1c29186e71f821b340318f212a6a3ecc15f82b31739181e15f83392639171e19c80631e42041440144e7b1f600ec960435fa5460a6219fd9bb1f750bdeb7a8fac82cf0bdc1ad406389ce3ec403182c93295018e96b84e71f624d6c0b38fc30206171c7d681df00c604541af8fc90a1648f40438fb3003e062419f8fbf33423ed41d883332276594a19fc1671f86171c7d68487067e66bc917435f82ce3f0c2738fb100e64cf44288fbf27ce3f020b3c5c709ce06242e38fad02ce3ee43198fbf05924d6c03480bf0c5e1d6c4468fc9271e3ecc2e799af17962f143838bc882cf02fc7e485c71f5a139c7d8811706be3f1c28b938f1f66077c031806900e66284ccb860702ce0b047da83b12ca6616c41f8fbb32ca4baa0b3c0bf1f92171c08b8087003e66840b34607b32e628405f8fc90b8e3eb42738fb106be3f1c28b81df1f7e18dc00e805123163ef4b41843d1f6a1244160868533e20e9c14d45c7b326181c7e184e71f62171cca586338a3618bcc99892e8b8f139c7d886071f860d7c7e38633017e3f2428b8fbf0c6e01447de95fb0946225446185c68c6f02fc7e4938f1f66045c04382a1058248ba303c71709ce3ec430381e31f8e16bc7df93e728363f02303c71700e6672c7dc82c927f204549ad863710a2181c7e48fc70b42148c2d78fc5330a548231bc71709ce3ec47e093e71f7e16944268fc48c0f17e4ce58fb927f23ef427382c926b618dc296871700e621447e486070b4a24bc2268fc50ca266842568b9733523ed2303c5090bf2672c7dc93f91f7a18dc081852d09ce3efc250843d0912225497388d31166181c2a187070e164b6c0bd865114492146292833d25051c5e273817b1f8a214443e8fbf1f8618dc25387170ca2379238bc02100e605bc43e8fc309ce21447df8fb127ce3f0444999cb1f72675c7da93f91f7a045404c8103334e23442918717328a4a0c190945091273ec403981e303ba232c7e3487d90a20084039816f02f63f142738fb1329602fc7e4938f1f664fe4ceb998290a305ec7e284e71f6249744268fc3316a10dc3178fb8909b3f0429699cb1f720b249fc81151f7a13eca8099a3335918de2738fb10c6e664a355c1ab1f5d0cfe0bd8fad067e4b9c35592d68e2f141c250939e8d57141c9fc8115247a21447de8fb3074e128421e99af30a2122a19fc17b1f5a0b042738fb127ce3f0404c806700e60cfcce58fb92506045442894e10d0a26bccbf8fba885f3efc7da842f1f661c5c7e4995d280110be19280670206140ccaf8fc90a4a14ac7e08fc7012211049d3842f03c63ec42738f210d56613238bc325069a14947e0852b1f8e4e9c04881030a066644790803b32b24ce4353c1e31f611a7e1a68fc90a4a3f042958fc7274e110404880670206140c113822f1f663edc19196c7085f4bac973848882c307b40f799be820b041429482bf0fbe6272082c81500e610ba03cc0730a4e01e419c8815085d01e6a6c8fc50966149c0308fb900f2127c2d799351f5a1c5c3f287ef0fd2202c45a86a705420cfc14f8105074e3ebc0b080d103d63eec30485930d3d0cfe0818345067e0d1c7dd8fb71f9207ac047949a8d4f0a6c14c83a7068a05840f58fba80f353647e284b3020600c421d8445089a3ef47e0850500f20a84a9c97bd1f6e3f243a3992e80f311147de803d089a3f04a6c8fc50966149c081807927461d1c7e483470d4d21261598fb30d3a54d240ac815057e59b2418d4251f8d2056a9a8fb3007604647d8811d1f86018407a80dd33820acc03a82bf0fd20a64a9c99b71f6e667cc6399be900308649a08fb68c073ecc06f80dd1f72180c39c9655330d180e7dc8fb301ea037c3a085430a8218c426f8fc709ae180ccc347fb807603d499980791f620ac408c8fb88fa70aacc5087e900f9083622298a10a861d1c106472b9f7a00f425982ab0c124e8c98846a99f5a07ac9a446a78fde22d43f288870a0a189c7de9501007a4e8c21f9361097e1d04c1e8fc88c5352f4a0884510dc1059e0b38fb48a8b197c34143df80760ca4c50967d00f23ed43f2806d108e01cc19494e32cfa3edcc278fb4876b0d1c34e95bc817f02fc29683b507a353f4b1e43b59f721d5428f8073076a653c2a280f3012e3edc1e88fb50d3a0f7a2a2c06900d6062a1e8c2a91f8a653cc5087550a3e151496687e5086e3ec427383d08a8b464c34283dfa4961cf21e8cf2100fa12c42558fbd1f7e1114b1643b58eaa147c2ab8fb90c92650205fc7550a3e01cc08e83b50d0a18bc34e869b1e423ed47df80610aaa155c15680bf1f8a190c3248fc71f6266c40f180ff14f63ef42788fc107a202447d6996700d64d5a05fc2ad095602fc7de84f11f821434220848b25d222648c987ef1f6e01ec9939852817f00f421e8073055a581403d8fad0fca01ac44780bf019a122a1dac0730a3e047419e842f1f6a50dc3aa83b50aaa155c32186491f8e)))) (q (q (ReplayFast.packedGroup 6 0xb5c7d69407012a02647d78fc103d211047e387c72fba1f4c365884b114a0b740ca84c285af0d2403981e503be3ebc7d88095288a03ca15ec1031f6a023c28380631e4212a405b832505566284082c06102090a260818fb5043e0a22082c8e302090a260318f21095202dc0818fb5064a0aacc50999d02060eb47da410382060d147dd8167886202da09cc48b25ca31fa081c06d016e018c790807302063f0c96e8fc102ce3efc15a813882cf040c7e1806d00e6146c079802b0d46504209cc1031f8601b405b8073096e04e47e3851d309e03cc7db80bf1f921b340b380bf1f92147405b80631e42155c32783df2d9625ea0b3c0bf1f6e62843a0885f0dca3ecc15d89968273040c7e180b700c63c8409c84ab017e3f147e4816703c607b47d881791f59059e19484410a1a0244c5080631e42018497592e709220ca4c5080631e420184a2787e50d0a54acc4d8fb28273143404881031f8602dcc5080631e4202fc7e4832902721f6c99c86852bd104e60318f2103de3eec09c81058fca01f2081c0b7069a018c79081031f7e0414342869d1f9217f4194874702ce0ad4c5080631e420d8c01a8007007a00ec4928fbd1f66225c340822710c209b417a835a82cf018c79087e5111e5d3a082c1031f7e02dc1a680631e4201cca958fb300760ac41b187ed10c2662408282990d3e56f2082c1031f7e02dc1a6952b1f66018c79082b100760d8c3f6886133123f24c50998d0e8205840828fb682c30c8c0b3410580da02dc1a680631e4201ccc27994b32b23ec2081c0b73142018c79080610d4657c403c8fb31f8e00ec158850902063f243ef8329053e0584a5e8fc101224ada081c6a300e614a42e340b780c63c847dc8289057a3f0c05b8fb506721a8c08240b780c63c8415682bd1f863ee4144806f016e018c790807302063ecc17e8fb7232620f496692ef0fca0ed416b8fc1013203cc19e833b1f923eec285941685af040c7d982fd1f6e3ee405b9193107a4bbc96687e5076a0b5c15e8fc3051201bc0318f2100e612dc28294171f760cec07989910d2a1a6c3748fc90d9a265a1dac21f05ae3ee414480f10a4214a47e08fc9264a24ea17ec2d7057a3f0c7dc828900de018c790807326a618bcb1b85210e823ef47e0803d095e4e8a081c2bd1f863ee4144806f016e018c790807302050b5e15e8fc31f720a2403780b700c63c8403982a1058a0afc7d98fb50207040c3f292cd337257e47db8fc90a524d4a081c0631e42040c99642bd9f720a2403780b700c63c840398ed51dae14b405f875b0a3654247e493530aae3edc19782bd1f6a087c16b82a1058a09f47d9883d108a4b3401d92ef10fe1f94b138fb1249219247e38fc5336201ec2588fbd09e23f04366893b0e220bf4a5b42d780e60a2428d82bd1f6a01bc9a98fb7043e1d6c05f8fc9016e0db41b3833b05ea3eec1da883d10824bbc469893b05ae3f047d794bd1f921a54c7594f332aa17649008fc6876b018c3198f20857b0afc19c86a32b790a261da875b05123ed415f988485130ed43ad82891f7e018c79082bd1f82122c7de84a51f7e0a241da875b057a3f042458fbd087a02fc7e484e50a81122e2788554857b3efc1da80bf1f9214543ad8289016e018c7908441057a03fc7d884e7091622442a092ef05420db41b3833705ea3edc10f893a8a8314549709843043e3ecc9938fb689cf018c79084ab0aae19247e242bd876a02fc7e483331f7e14543ad8289016e018c79084e50faa12ac2ab8fc50c9e19247e38fb103c60af21dac2891f7e02dc0318f2100e63f0c08184a90a0e18647e0933b25ce22cc1da8fb7012e4d2c7da84e70e821d5c2a08fc92a020ccc2ee9637054e3eca1dac2cd0c323f047df80631e423f0c254828900e618dc7da82bf28620ed49a586e9315a3f2231bc0b700c63c8499d8897257a18ce15691928c333efc7e1850700c63c842548103051202dc039809926963ed430c84e70c663eda273c0b700c63c84039833726a60dac1b6806b061a0a847d68fb30762139a319c32b32dd18be19b99ea8c330a24039809926963ed47e18fbf00c63c843ab8fc906660ab42eec0631e42040ccad44e580c6177216cc8d50e290a2605b8fbf05125fac17a80b70512140c07880631e4256ac997836d1f923f0c3a0830f062e3edc7d9821d246e0b647e386cd0e1d0a260318f2105420b1415f8fb31f6a00ec1448fc92bf2211496688990fca0d8c7e185192a4a3f021b1c4a932f90a260318f21007602fc9ae8fc2816f018c79082891f6a02dc15082c51f6600ec1b18fbf0d163f2405f8757285a3f0c254997d0fca223c966982f1f76663c3458fc9067a1a1403987390d964ea41878fb686c71a141b18fc32a1248c4a5e84fe86c7018c79080b7058a3ecc01d82a105123ed434281030c5e140c29385210a523f1c7e08fc9066610fc7de84450936186427284b31f8a16941b18fac89cb024408180631e420084039997d26721f940f681e903de223c7d68faf1f7616cc2d594270b4a4aa41fa85912bea1e0426f867d08f510fe29684af09ca4e8c21f997d0e021f9444384be8c5f018c79080b7058a3ecc01d82891f6a0a8434280730c4e3ef4257997d0fca4b34c178fbb0676171a05bc2891f6a1a14ad58fc90d163efca5e80b71f86542491884fe816f02dc19b830f06c9) (q (ReplayFast.packedGroup 6 0x3f240318f211f8a12cc296802100e605bccb6800501ea037c1a6811f042a0ad403e87ef116a03343188fc70c561f1cb0740cd841a3ef434d9883269902de7e280cd1f720ca405b40cd80c6001405fc119031d02de0318f21096614b4010807302de65b400280f501be0d343a3811f042a0ad4c9d807d0c621f947e388a10c561ed43ce84310e2a3eec34283bd2ebd00160318f21016e04147df80bf1f8604c400285270a523f1c7e481e303da3ec47d681791f8a12cc318993a800b04147df80631e42040c7da8131000a3eb40f58fbb00e601bca7a8fb702ce1f949669414800b04e405f8fc3019a04147df806f016e040c7da832500c63c84155802100e605bc1d381670fca4b3495c827b05023edc0028685012e620c9d580f31f823ef41a1843f1f91059e09c80bf1f8604147df80631e4202dc0818fb505560354ac34139817e3f0c0828fbf00de018c79080b702063ed415598a100e604e47dd94f51f6e059c3429193259a1f940ce85a527e506760318f21016e040c7da82ab017e3f0c03981051f7e01bc09c8fbb29ea3edc0b3868523264b343f280d51f7a04c47d681e503da3ebc7e380950b4e167c079988b0b75059e09c8fbb026202fc7e181051f7e018c79080b702063ed40b38fad03da3f1c2cf8fc50c4e1caa0b3c0bf1f8603340828fbf02063ed405b98a100c63c842d285af1f8a3f1c2598631297a1f4c7e088b30a7e0834a804139826204147df81eb03de0bda098c0bf1f8603340828fbf00de02dc0818fb5064a018c79082ab314201cc09c8fb702623ef401e84af01aa4ce43f2809100164b347e0827b0a4253d41d68fba826304e47db8097017e3f0c06681051f7e01bc05b81031f6a0c940318f2131420184039844502624bac0488fc10a4253d40798fbb0686059c24a925c82cf04147df80911f821484313413182723edc04b80bf1f8604147df806f016e01cc098849929ea03cc24b8fbb06861252098c83f020a3efc2908fc1012204c424d8685051904c60318f2100c202dcc5080cd02063ed419281051f7e14847e080910ffa205c15580f102723edc03981671f7606b43da842d28f60e9c1ee83f704f63ebc0078131033906b605b81031f6a0c94c5080631e42018406681051f7e14847e08091100a21fc46b82ab017e3f0c2948fc90e8e217417a85271f8e03c409c8fb728821c4c7e286cb0b36168cc6d4139817e3f0c06681051f7e02dc0818fb5064a018c79082ab31420184039808f043e4654a9692eb0d0a213c46a87e901aa3ef422294bd281612647e08fc901e21b343a382dd0e26103c9a38fba81ab00f4257997c817f02fc0828fbf00c63c8405b81031f6a0aacc5080d50d0a48c47de803d02724cc44524139820a3efc28d80d50d0a126421d98b502723f047e4807300de0b0c0f094f51f6e1b340668021251e12fc2ec84df27760d6c7e381e303d23ec47d781cb03590d6e2d7864721750b5e0ef8fb081ab04e47e08fc9020a3efc28d807300de0b0c0f094f51f6e1b340818fb5043e033405b832500c63c841558021232620f442292ef114621fc16e871107ba1d042aa84df098217640ca80d4858704e47e08091051a02dc0818fb5064a628409c8fc10122018c7908061019a04147df82ab0d0a48c47de803d256d0a3606680b702063ed419280631e420aacc50806105864aea0f0cfbb0a3601cc0f581ef03c23eb47e38fb127a216bc9248647254e18aa09cc1051f7e52f4342810300e604147df806f25ba02dc1a68fc902720d2c7dd844d0132146c0668fb5064a6284010925d24b249ac7d685ab0b5e54bc3e88033006a04e47dd81051f7e497406680b73142040c7da832524d63eb42d78fc70f6e07bc226851b00c63c841558061256e60ac4cf88d3267d04e60828fbf089a146c066806f00c63c8405b81031f6a0aacc50807329ea3edc91394bd0d0a04e48c996011f7a4b3401e87e5269e12c47e285a531ce3eb40f68fc6819b04147df828d1f8603341ad8fc90a224c42146c2d71f8e02dc0818fb5064a62840318f2105560a343548fbb020a3efc037850b0a0a3f247e0809924ad0d6e03981051f7e01bc0668fc90a223f0496e8503016e040c7da83253142018c79082ab051a1aa47dd94f512364972066c2d71f8e02dc0818fb5064a62840318f2105560a343548fbb020a3efc03780cd24ad0b5e05b81031f6a0c94c5080631e420aac14686a91f7604147df806f00e6142428b850f1f863f247e0834925b90af634d950a851b04147df802100e665b40b785af33623f1a082c2bd02063ed40828fc305fa02dc19280631e420aacc50802100e61f542558fc505ae0d6c1d3828d1f5a05bc2d081790d4e3f1a146c35b02060a321adc1031f6a04147e182fd00c63c8405b82ab064a0a0496687e5108a2264c508075000e124217ec68b05110b5e16b82bd8a1a144c7e082bd1f8d0b5e0828fc3016e040c7da83253142207414442bd820a3f0c28e80631e420af4252864f32ae154a15ec1051f8602dc0818fb5064a018c79082ab314259f4144c0bf1f91041624380b702063ed419280631e420aacc50807332ba10bc25485071f920a247db8097068603cc0358fad057a251c08242bd83d60b5c7dd428982063ed40318f21016e0aac1928507314212a43ea868532ba3f24243842f043e0a247dd8349057a) (ReplayFast.packedGroup 6 0x77c7d78fc71f6253f406a87e50fde4b3445a80cd1f7e65747e493930f8e0e9c21592b90771033600280071f5a077c7d894fd03da3f1c0f28faf09ca000406f80d901ae018c7908021042603340818fbd0b261d1c0ae8608820701742228033043208ac13e85ad0d0a4eaa066c005000e3eb40ef8fb129fa07b47e380631e4212bc25980cd1f79035600280071f5a077c7d894fd03da3f1c07a80631e4260b403e8fbd32ee12cc7df80cda76e3f1205fc00d1f72001c7d6806323fa3c8205bc0071f5a001407a80631e42023c04680c71f6e3ebcb048842801b001c7d6800501ea018c79081191f62077c963400b800e3eb400281191f62077c07a80631e4201848cb4001800e3eb400280f501be018c79080611f7607ac0008fb9023a3f0c0058fb5076e46440068fb28017001c7d680631e4200140008fb902323ec40058fbb01ea4ac47d9803b016e4b4403a800933e902de0318f2125623ecc01d8005102a001c7d6811d1f8607ac07a806105424c24c4482311f6e1a84ccf87e92bb9000600580631e42000415882ab016e3ecc1138fb48003001407a80631e42001c7d68fbb03d6000485e8fb48003002c0318f21000200ec7d98077844e001406e80cc8003001c7d68fbb03d6018c7908061000a03d400092b68027018c790803d00ed00060058fbb000e3eb4047800100123edc0098fb3045202dccfa8076816f001406e80631e420a8415582971f6901de00280f500c601d479040139f76018c7908009000e3eb40f5800501ea0ebc05f400b9f76002c7da801300ee3ef4010808f1f6e08bc0488fc1000a0364c318fb300120e9c0038fad03d603d40318f21016e3ee405fc15b2586626a05bc007000a018c08c818480ef004c0048001074e001c7d681eb000a03d40318f21016e3ee408e8fc3095e54dc03b40b7802600240038fad03d6001405b94fd32e902de1d380071f5a3cfc0318f210fca0ad406a4013800e3eb40f580631e420e9c05f880f1f71003e11394e8801b003447192eb25a61f9441f8003001e60b403b82831f7a12a434286271f7d0036002811d1f86001c7d680f500c63c8404780091f6e056cb1b92671f7a1facc16400b800e09d41e44007801605a4003800b000a018c790800d1f6a20543cf80b6801b001400381190016018c009800d111e001400381191f6204747e180f500c63c8401084a90a0e548cc26848f1f923f0434298c51f6e0cac3ff81e3106102de006888f000a001c08e8fc3001603740318f21102a4ac43428fb3007602dcaf185ab1f7e33b4a7d40b7800a018c7908007102a1a1408e8fc30232002c150935d0027063c2d28fbe801b0014003811d1f86002c07a80631e421f940068fb5102a1e7c0098fc50b4a16747df92a3095202dc4089308816f001400381191f620034cea8fb48027002c00280631e42001c0068fb5102a1e7c3f2811d1f8603d406c80d7004212cc3fd982d1f663ef49588227077e53a2006c7e500c63c841568005000e04747e1800b01ea018c79093b31f8a16947df84a900f9001e00580071f7e16947e280631e42004c259800d1f85004e00580071f7e16bc7e385a51f8a018c7908fb9016e3ed400280f50fa622cc0068fc30a1218c429f8543041a54043a39638801b3ee4002811b3281001e7dc80b71f6a0c940318f210556040c3f2888f259a041400382fd04fa004c2464007801a3f1408187e5111e0414c268fc11f7202dc7da832500c63c8400280f5055659f47e487ef116a4b3442380dd01b200840398ed51dae3f0c28395fb2cc212247de86850d1a1a1c21d80070026110c13d8603074e618c1148fb707520eb448c8fbb11fa4e4c9d48fc72b3a1802006c1030fca3ee405b8fb5064a018c00580050b423f1c00682fd02f2047a082c1030fca3ee405b8fb5064a002c0318f21095212ac7e18fc505fa16840068fc68207018c7908fb9016e3ed4155800501ea01f425483d0816f002c00280dd02d202dc7df85ab0b664a8c9b440b7801605a47dc800501ea03740318f21016e1f94c4d8fb3044e033615d8296816f223c00581691f7202dc7e380cd06520c8c7e499b31f6d03360318f211f720ad4423800501ba01cc0668fbb001a1a14a959203053e20047d9400d8a26223c00280f500c63c84030848f092212a400694fd0d4e238a066c513111e001407a80dd00c63c8403081ef11c60f1419640b78016001406e8063004216a42d89425254653f4cbb829f0a0e1a14247400b804201cc0b780cd1f72002cce88fb4801703347dc80b71f7e0084039816f32da0e9c00280f501be018c790806104ea0aac19281030d160bf47e48fc3023e12a410a820f00fa1f4c3f292cd0b8a09ec315800b0f8e1e749758fbb2cea079c3554103819a3ee419280631e420aac05b8fbf004201cc0b7996d074e001407a8a7b0faa0a04c7a8fbd09524b3406394fd0fca651c7d840cd816e3efc010807302de65b41d3800501ea018c790811d1f8612a405f8fbb07823ed4156807d0fca4b342e28f3d000a037c06e868b1f921f1cab840bfac3a001205bc02100e605bccb6800501be018c79080b702f24f6405f811f097a669205fc02100e605bc00280f501be03640318f21023a59747dc9227316a4d5c19386670f420cfc7da40b7800a018c05b94fd031d02de0028063016e02fc7dc40b7816e))) (q (ReplayFast.packedGroup 6 0x54ec61543f787ae302a1ddc65707750f7e30d95ae87a3186c1e3c56f290d0f163d48938877724f449f88e711e664021dcc5d529550ede5a186c718bd0ed637d824511ce218c6008674875301dc3bd949686c74e24373435baf12377c22f8e22867f1bb485843358f565a4a039c65f00ee1514ad2822900aa0c4c03943318d3a5c7a197c93d10e6231cbc583e2865b06ac0d881fd0bdd0bde17b830d17510caea0e849686530d149f64327995632842318ca2861b2e8c17b845d17310bf602d93dc85ef59045d142dd80ae4f7216bc7af12010b0e3cc87cc856f4e843e64145a72a20bc0a242a383ea085c06e8424851b1b44aaf83e085130e04a738b628507507424d42818aee15d4912427db1fa334a13cc53311525eea115c03105d60bc41a196228337133c9fe40f98cda01da050c0a101f23d24153911681f30ac41518f468143444c7a282ab2221010e02180f9037202840cd422387ee579210fc02d003609b210cd7990ce9084e29b874a841f115426d420d8e361f2a0f7c71f27c9078e23a859483c30e040edc151074906b63b1875f291d06761fe842a82d70ff4be6416786aa607c441874c82c3026403683472e91057628c84f309b1056e2fd8e8a82730914a674131805e1352082c1fd2edd040e0fe92a881ab1ddc3bf83cc81a75d4c32d87ce81a33e642578fa0819f1bcc32b874b2b3219ca066c56731a902fe3759512816f1c043a5407d85a6632203cc2e30dcd01de26786e680e702cc06e81110ab20bb2032c4ff00c7044405940218f0a42ba009c77d0eea0f2a008c3492a1d003e0fd9800801b13cca5a801f2e6d002e02b900c800f1cd439e85250dcd0016264943c800713d4a99400180160e9c0068fb5000e3eb4000800500064ac47d999db1f6e0afcc44400380c6000c000800f0009002e031800300020014005800f9f72047c1948288801700347da8001000e3eb400280d901ae018c7908021102a00447dd800b1f6e676c1978fb31f924ac411382b70d5a0eec007400b80223eec0068fb50016001c7d680631e42001407a8021045e09e47d79337006a00ec7d982b7061a615a008c005023a3f0c0068fb50016001c7d680631e42000406980cf01ea0cd4a6f8fc900ea1f940088f3e801b002c0038fad00c63c840018fb10002033c00280f501ba03640108073064a5f8c199833106563ee47e18fc91f763edc1d892df257a00347d783f72a2a541c0da8fb30446101cc7d863505de1a147e3842b0e364f2a006c0071f5a0ec4000832b1f6e00141928fb90016018c79080f5266e00f401d8fbd2c6e3eca005c0631e421f0c00080631e42002c7dd8327066a3ee44248fc88017000406980631e4201dc00599cc80070004069800500c63c8408c8fb9064a0c9c7da8fbb000601dc158800b1f65000e000800502323ee41938fbb06463edc1948fc9064a3ed40678003000a53f40318f2102323ee40068fbf095203d403e400d80020c9c7dd83231f6e0ca47e483251f6a033c00280f501ae018c790802124220eec1e1994d000766d43f24001800e3eb400280f500c63c8400080d1001a000c03c94fc801b040c7dc80631e420aac0068fb4800700040318103000a047c0098fc11f6202dc7df80071f5a3c8405f8fb500061f9440592cd297a1a14cd589288027001c7d680630a22143c03240039f6202fc7da80071f5a018c7908103000a047c7dc8001016e3efc07a80750026000c7de92310d0a62a49338928817f040c7dc80d5000202dc7df80cd1f66089c3fb80bf1f9103360318f2102063ee406a800501ea0374039989b0fca211c0828fb7086a03347dd410581aa000405b8fbf0d46480a006c1031f7200040318f21001a1a22081c00101a2001c7d6800501ea018c790811d1f8601e603c927e81ab000405b8fbf074e03547da81030a161414b1c4103800e3eb400280631e423f0ca7e811d1f62249c7dc40d5800a01e43588fc280f302dc7df80631e4214242858fc71f921abc03c40bf800a142ca7e9940816f001c7d6800500c6141c28a85131f8653f4032cfc900ca3f1a006c227000a037415082992be21a740b58fbe8017001406e822705420a643d080d901ae018c7908021077653a415a8fbd03b63ee2000c00501b2035c0318f21004200040068fb500160a8403b83bb07860ad41598fb91f66089c007c00f03b63ef203bc2a1000e3eb400280f501ba018c790829d25663ecc1588fb9023a04643518fc3103e3ec2005c0071f5a01dc16b807701aa1fb443087e5111e211c0038fad03da3f1c0f28faf000200347da80bf00163ee4002802129fa040c1dd83c3020a3efc0988fb3027202dc7db4139800a03d4a7181610d961d043a394e51f9104c600294fd01b2035c0318f210042003c7de84af087a1222082c00529fa001c7d681ed1f8e07947d780631e4201e410983c68207001403b80d50fca211c0038fad03ca3ebc000800d1f6a02fc0058fb901ba01cca6a8fb7019a3ecc15d92b2819b08749a04077800200347da80bf000e3eb400280f500c63c8403092b7000600ec9698fb3074e01da05fc021011e02347db8faf016f08bc13c400d800e3eb4272800d1f66086c05b87e5259a0ec413d40b7801a3ecc0318f210076139400280f500e900360068fb909ca00040038fad000a03740318f2100e602dc05f81e503da) (q (ReplayFast.packedGroup 6 0x53444dd88e511de239c1aa887110b6243418287530a760ff45298a0d0bae10343ef90a3272245aa4c7c9cd01d2039c00b842d01d61b1436086b713ee1cf45fe841100da0f5c4c789eb8e0e564c85649cd939a52bc4f549cd8b9e27aa00bd24b0b9e1e4492580e70bae005c2fc82b707fa2732600c3fd056d27de4fb83d713312ff61eb899c97e360ec8524ba980da01ac0348f6707623cd22dfc06f00d627342df801697470aa47b74b6785523d5a5b1cf31094a421a5a8c40306d52b86c1d90a5075a424205bc6eb016d2b3e797877b290d2b163c196e687f31e041fc98a28d5748f4355818494db381c9ed8c3094b31b843738343314528965128d730a6e3602512c5330a7636324d7c6c5132f2d1c1ec8bfc928f1bd4ac6493ba7ae527a367d5b1090b12143674939840656dc213493799c663e20dec1bd207924d649a81bb0372416249ac001036e3fda497c6f3125b064ca3041bd9fd206f40db8fd29253530c66946af90b61aba458c8b11fb50ae615c804f010e0374a4882270d6e286a493c08b01223f82492c5e70a465f82061c63501850676070819c923b0d5c1aa8a8e923748242ca45718ae2604213fc08d04fd24663808bf092271e84488c3810799240e21984372135238e3c088d58aee15d401948d388a6539a468c7cb0c59232e59a86ef160d231e159962691875b64078887e916b1bd442048b38ca607dc32545138f9a1934289864a910f1e5cacb46a78dea117cbab454f8a9e1d720f5c6a73016221a0f3c66d05c21b8a0f2c1e703ca077c0f590ca83cf22cc0ee81e7210522ce840907e916310cc2058431208e414a457ceb51d7122a68d282730795229e0d485770275229604b96788187141408380c3115d0fd60fd83f53249228e6e58e1f08c238e23f7c4a92cc11d663f7875915d522862fd8dee913319ac3368148912f0ec48a247fb8ff6494a44ac069009a6382319c63316ce09041218c06912719ac26986e88feb418c833874720c903ee07284d10be617d492b877b0dd100fe01f80fb05f21fd2448c1ff29f11fd609281bb0fe91aae0fa833b0d5610941c0879d079d054ec92815301ce1ac4be448878072589a441c08f06464baa43fc11d0aad21f6047808b2011218ea42969484331bec1a882410431218627e961909f1217e37a892a90bb195cc5948518f3a183c3e6484f86561aca426d8d50ef65252425c7ad0f5e326a424c7830de60b5a422c6c716b517263c18d38819b17240664843a4fa5202420c5370ea520febea8d82907b54bc18f48398bf20de2418d2ad277d20beb6196bf06f1207e08993de903b20dc12448178032629a40ace750dde388a408c53b2d2d203e0fa82b6900b10343fc480388560cec5364801869210aa214c51b08511ffe14c953906720c7a3fec7030dd655823a2c02f003e05623a1c74520d21d0c83547fbafb643023fcc1930aba570cc4847f781aa0d142fe47ef8eb22b3a126c24d04b200ca3f6d273325903de07b95668ecb103c3d4892b0f7a21c43b297fa8fd34ee448947df881a62423acc40f081a2b82352c61b2ca21e6c3e686a50eb11f6e383821289df433446d878508ba14cc2e1948d0c8206f427747d5841255fa3e9c7850f0e2d5a3e7c6f319791f0e71086eb1c451e7e06e97cd30051d8e341854530e51c5e674820915891a962b7861b2736594438b85b90bde1494a1986a5293d1d862b79689042e18742f845b18b62587a2dcc56f0c3659443cd94330b711d7e6b186ed1ad91d660fd82b68e57623cc8647178ade186cb28879b0f9a5c9c0fd99248e2b56b4389c5a128665322388cd0b326d1c2eb4a94630e151c3e38d939a8e17103cc1f4709826667620a9c137036105260a4815300651b2e37b96ee8a27046c28945098f161422192c32529d51ac6265990e8d5f1bc4bf3450b823a142a356c1012c2d1aae19d97ae8d53149452c46a7836e61120fcc08b0ff106ce0fc81b289d31e142744023871e008a34fc78512391a5637696a08d131eacb9546878dd61d82333c6f72aa9196e3c996aa8c9f1eacbc846378df25d6a319c39516a10c2637d83088c5f1bb4b8a46198c425d82304c10d289504162f5810480b30164949460383ca6292245c519091518062f5925a8bfb1ddcb2c40d181a23e6425584a709463e5a068c0d10bfa12c42568f9e8bfb478c2598f9481a303448f245dd8eea1df414145c7868a0a722e2c7af273116ee1a787090e9916cea9d8cd88b63532c1bc45af920214ec46d95612dc218e22d6c92b10e262422d5c6fb045a59ba2d2c61f281d168e2fd89428b3b1c1c25f459b8dea5602109c6f50425164e14982388b1b1e14a474543850e0f3a2a0c5d3251114fe0c997288a5310c4488452188625a72289c51f00211446055944881a303448f8450fad5a155432541bf828206fa286c4cb08de13fa285c51f0eb10666a1793230331142632d870d0d21139e31085f30bde07ec3bb87d089cb03cc30f872d0be617bca1187770ef65bfc3e894d50dd1136e394943c89b31e0c3c28dd889871e54c67878089831b9c37083430e7912fe485874a897b1c1c0674495811e4bf2248c05b0b19123e383969d30d21a42246c2e904710e6e1ba839a889b1b1c1ec8b3e888b0f341e7834506bd110e1a2829e88835a9c47243f787ee2cfa21fc7850f5e4e64b8d957e885f) (ReplayFast.packedGroup 6 0x4a54576921d0b8205040d6492d8f221e04394972325021afcc6c4539931255dc26a8455125a14e46ef892f1852136403986e30dfe557229cc98909b201cc29c8df31bea5e4cc78492f8806101ca9d8a628a73136429c882d125d26be201840714a524be2ae89892aee1e4426c8e09125e14bc618492f89aa115403984033252101c94a96430b821632496d57709aa00c416686dd250251bc44485f9125914e62ae898900e635ec6be84630cae42fc95f88ed0f1e22fc68196db2c2501ae49789af14fe14e46e78c270dee13640354539935e29fc03989f71312136429c882d1bbe30a4035c073120201aa416c98908c664142e64539950630c2297ce0500e65a8c29b8901121a1ecc44285390a5e15745158a270d9616ec37f928128de102c2fc981f004214fc0ee882c95071b9437f8e0913121364039955c94ff100ca9d84071b86298e6f1898909b2379c6e9855d08c637b4529c07314a632b457c81412dc9275e0398ac51af926be33287290dd101ae486806b0dc924be16689af09b61e4494094692a5e1cbc2fc82eb125b100ca9d8407125a37146b98dcf1b9232844978aec925b01cc4fb898909b2275c578892d00e615742318a630a7e3602531ca5300e614fc6be4a5380e62b124ebc9d715ed28de2018ca09453100c6554a0d880e2bb24fbcdf31baa37e46fa9793158926be166840b135e1e44c4f840309b627dc6e28d731b9e37244978ca093ef13644c48a0d1be637546fc846313ed28364c484d913ae2834496cd75125a328a506c46313ee36044968cb093ef01cc4958ac510e235f49e28cac93af26246bd892d195526be1a089af05d65efc11a96d0935f102c16684d900e60b84201993d15c62bb457e8abf278a21c442f49898dea1be470443b5814e13f2171c5d70ca5059ebf9810f06d501ce3d480732a7637ba039c7912d5201cc3d5984b1bba0b8c4c4816728d217e43078dff07fa16cc4fb8a6280e71e44b54879100e6059c10640738f22612c171898914fe17e43078a0d076a28dc94086ff08020ffc5418073135e275c6ef49afb09626bc3d88a2913ee0de46e08c2911be14dc1aa955294531ec45578aed06aa14dcb3b89150e9d01ce00b84013216197c5298072935f612c3b489af1bae63dc2c188bd0fc61b2a1daca7f141a0b8c30785f9309626243d88a2907fe0ed46518aef1bb2375c6148379048a410c46d43b582ce4a0437f8a7f131228a41ff8a0d05c6183c2fc8a83076a275e70089f715f90ed6171860f0bf2612c1da87b113ee2bdc4eb8aae876b37ecc7b8c2f076a24343654a8399522afc6588bf706f2245436549f78ed205044fb4a7f82ce51a2531c40115f5294e03b847705d20fbc4714a378f8e0fac5214a35802e2354c3380329463183c3bd87750bde1b644f54a2f94261e02514c4011311284e00b93888a27005c30795590a2627ae30787c882cf262420d840b0f561ec44f586ff142634841e983d70b662e74c1284010d8e37fc57d84031c2608240b38c34942727ac38d8989083627ac92585c127261bfc20582e30ed210041ff83fd07da58d45098d2315a2302c6408d150d960504b26890c942726241fe83ff08021ec41e98abf17ee32c4c128167041232a24f5c98908360b8c9cd89eb1a2d28361fe898893ef160c946837893d70f4c4c483fd194926d626783eb0dc9267600b824f2efe19ac4714993842e595a368c4d109c916664ce8b9485c71eb417189892502106c68c83d313250b8e3d698251be21eac6fb89890dfe1c6c6fc82e30816106c68c87ad0b3230b420189b48b3326243d887ad02ce08242008af285c751a43d687ab1bee1c6c6fc872f304a37c44c486d10b32036c0fb81fd13d60b8c616836b08020d54776820915e527ae3d6898907fa329c1bb97668da31bfc3d687ab1bee26243d8865f1be60ff43688ca713af1b2c4e6c245208624322ccd8251d6e51a43e089cd0b325c9a4e6c7ad13120e241c197a4936b0f4c653499d87ae34624ccc66b30e1264e1fe8ca6931f245410949898f5e647c92585cf1aed067e3c8819f056d25fe1e998311a051b463d787ad185a0ffc6bc42c38f320b0c3e4840b0dfe0f843b786d092f31eb4910489788da163a359c6bf0d6e0bda317c4a5230d16fe44b908b21190eee15982ad22910c1615a8ba284af129489f40ff85a618ba075d6f92cc503a607f92f681cf0b4c8cd40d98e721f22037c77f0b2901b6a9481d880d71bfc36540698df2195cba84017802e284c3cb806b00da17f4c1b89d92f52492c2eb85be802f273400b86c707ae54ec4bf4017931e273403483050f1a005c51a8a290de601bcb8489410fc61d341a6835712f21afc1dd8a2e80df01bc03686ff0e0e1c0c51799271461005e07480e7002e10b44e683050822095c3c6898f01b20f5c5d486bf0f2612a44c489990de603ac37f84be84af01bc036806b17e103ae037806d00d61acc33289930e06565206cc0e901ce005c21689cd060a10445d4898f01d601bc036873d01b22a0c85683b1307612ac8bf85cf14c50366364841107a601b40358069133a275c06c82cb04ae26d41aa89dda13626ee1d8916a81b303a406c8b50933b01b44f54305931e273407480e7002e10b406c8a37151629fc1eb83d3133a277435f8a8516a20f4c4ee83d7133a1bcc037806d00d601a4165823b04ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x247c474966f0d8e2d521beccab0d8e0c1e1ec8b9885ab175cbd042d192fe325a167c7790efa0e1410688891441065e17998b706821f2a0a1c6fb0dda30d2010c6653031005603584df09b200546ea8d751bbe37640108ca302862bbc2038c29048a1bcc03983d912422e4447595030d7e376a0a1c3750de6286450e80730326247c1ec892b11d22e4443883e3081651a435f85f91bb614fc5629503009208f42b240219bb21bcc26c8403185201cc480955d11021bfc940840b303e492c20285d715de08246eb401580d613640a182d5002a00846f98df9194e30b412286f300e6557449095430dfe030c6fb40218042382461b8cb10df606561228073124223ac1ec94d1173e1afc70740218aba0df4c4c842f00e62404440892110ae15741aa89792aba5a8c04884b70a0a1bfc296928128de102c2fc84390042041c0ca8197249617042e6845908b6119c27d809b060e0c2c16782d1048a270c964437db13201cc6188cab12f255741ba892b096e1bfc4389281081629b42ef93c4802b005492585cf1bc5005600a81b7aa7637b200ac4d905aa101c297855d00e61bcc00a837d032624ac29f8871036d0df61e98abe802b14bc26c84bb03261bcc2ae8073124224ac29f88eb0fc649ec43885f928a651bca3480910dfe102c3a6983f07c6270c3b7837f06fa0d5c33a867327f6005225dc40708cb54ec57842d588060b546f98df9185a1bcc1aa84651a3210342028af30b8a60941048df088cb1bcc03992950b82101457988492aba236c37f946f0bf20de4c188df0861f16ec8ba42d580e6157425d830f186e1bec2328d2306f61034c8a8e13080a2bf40c987f90fbe17e443a98d31c1e195c16a4465a52a17042ae807312421634475813d080a526457e823b0a7e5d74a6885f91c26634c707430f8a721bcc2ae8073125621c423285390aba101403986f3125621c41bd8aaf2aba25e418792050dfe12dc57d85df859a1b9229cc6f30aba01cc490892b11d649ec4388539032614fca2985f9096e51bca3486ff081655841f1852d0ede519c339453980e61bcc2ae8539252a170420285cd155e1164b5192ab12f114e62028ad0897715740398e0918626264aae86ff28de17e429f84ba88cb064c29f81b7ae3662420d6d24b0b9e379a0a1c0731af635e46c0855d0de624844758143192e0f645c081b702822b8c2038c1b0d7e09140d641b780e66414a4741438de601cc4808881126222fc2ae83950806306caae83550dfe4a04a37840b0bf210e4010924b0b82160cb09938b024a06dc23388191012050a187c6590de61a249ed921d0dfe55ca0d6d5031af9030e42b88eb0de647fc33a82cd0caa1b8a035c06b09b2030c6e28d731b8237241878dcd08ca1b1c5c781ad0bf21bb42ae85bd0a72309a2ded66f04820d442ddc6af11dd119635d8dca835b1bb432c807328de1bfc3638b8f28ca5d74169824303590c3ea9d80170f22285c38d946f041a080c25c83410212119431280df061e3e9229cc0730a7e2832232c0173262515cb81410986825efc4d7989e8187030ca9d8dd2818701ac26c852f0186042423184648213118c37c86cf0a721aec70640c388c61be43c8871b02120834a3786c70816080c25c82cd068210942b180c311ca23b443888bf07c24a543b885c10b01030e23186f92e9a42fc33d86551736090c37080c31959158e6bc8d7d217e23b445f99052c2514bea9d8de68977101457b44b9a7fa26645104359aa76370a084d2a70e421e6433281090e310b563c78904821316f44d786bd31c9030e1c080bf935e1e02035c06b2c960d646e28d731b9a37046e48dcf09b202fc0398dc10aba34e406185f90a7e2bb4359840507b23282061cd3900e624843f1946f0dfe1d341ab86b2817f01cc6e78931105224843f188fd11d6372450a8a111b961c0456285bb0c9e540cace80bf2ac21d3422d8467184e08ec25d82cd05aa0d34084831f105a026c01080c3080e0704576435980d6136429783591baa5e4c232cd391bed0d66297806b2c9624bc26c89f70d9e377c3678a19143a12e4039885f1242293436a927b11ee1f8c37f870505aa484ca378195032e17e42ef85631ba6184c6eb8907116a11941ac87d91105289eb8e8dd693ef14bc035964b1bba319c2ae8073320a2b32297c06b2c9624bc26c8dd91c0e37cc25c855d1c1201cc42f8e45244621c447b81930bf2567457b852f1c0924be6bf8d7b1aea35e4367c46309724d8cba086ce905b06540cb92c88a5f0b0c1698407186106b651b8c2680d701ac4d784db00d626bc3bd81ad1b8a35cc26c8dc91b9e1bcc039892b10e21b8437386ff059a55746138403080e3284576819328bd06b64c4806b0ab6136403981ad1baa377c6ec8ddb125e30a456296a309c225e20d6c1ad0a5e06b44168df88a5f118c039882d158a37d20d6c06b135e14bc26c81ad1be5275e016976a8a5f35ec2978d74935f1ddcbf08925280524b60ff82b68a7301ccc78452f88c6275c6c041ad9c122624039852f10be248461888710fc606b437f8213304a37ea0d6d2810dca102c16693c5145101ae26c807300d612dc2de87912aee135422a878106e224b429c8dc51b9e37046e4855d0de606b46138979aaba5d044bc41ad9b92372c32b8dcf0de637146e0855d09aa115426c8073080626bc1939929080e) (q (ReplayFast.packedGroup 6 0xce00b8032861f005c904430b841201ccb4b88630a5a06441e9837c837f005426c8073037e377c6ec86f3123e23a41fe8ca307b22e4435f8ddb29a209141ff8c2884270e0c3c88d66837f06dc0928195304a005426c80730a5e1bcc498882908ca0c2c104830f0a5a14dc1098141037e0f4c0c88359320a0df603989311052071404d88bf2afe5234a47956b0bf211642ad973509f6346426784c709965eb2109d90500e60824187890111021e44abf85f904260ffc287430fa5165d04ab0430baa76379216fc3ff002902fe05f86e684271bfc3a387d1081610e20cfc6fb0de630da0cac3fd0029049620080158426067c6ec8125002a136403981951bba1bb43638b91123e1aec4748ddb07b259bc6518403185106565778073032a0c3c0cd8dd70bf2370410486f9320a55fa109c19f024a005410982df089a049418586c70d7637ac5c98de90b7a5d746158243080632921aec60f30ee5e9c2f9430b85be067c09280150f221364039819503360834363840b1bca370c5788b930df2118c104925f055e4e6216fc19f024a0c2c00a419f824a005420384d905be0d74202837d0ade186cadc83df033d0df60a18c2b09760dfa1aec4d9002a049416f840700e61c3c1e886bb0d8e0d3c615891f11d237a4b3782f7217d0b7e202837c8337005c38d953f099e066c1cd83d109ce0b7c1ae928509c90f4638d84cf03363cbcbdf8775068208321cdc01701e2037c07786d0869f1becc8d430f8e364dfc3e487770eea1e742f894d514410c2e6f382138c3656e410942c3832217ca109c79b0e2a16e2103c6fb00e6247c566948d11d215f41228ca4832b1c6c30789eb14624dfc3bb879d14425354c3b4125824a377c6ec86f30426113400a85d909b201cc29c8207123e240449588e9121a23dc0ca8ddd2b625d7402482c31852100c65183d917221afc6ed87012b3a11a43a542c38de65a8c16984690da906566ef8073099e136c6ed8ac508b215640ca99c30c3e508cbba42079bbe101c6148355040e37742028ca3048a0c3a103c3d11ba506562678ea90ab1049600a8125032a1a946f641e9899e026c27e4195a496170429c8125089a005426c8073032a626410381e906aa557421f86ff04124e6c57841e989b20054109844d0a72049492581953132081c2e081e900e62abc10496972afe10fc29685f906ae51bca358b3f0d7e30cc56284590ab21ce4ae48c2a840f01cc617955d0dfe4e6c6f241e9b13237ec57b8c3104120d5421f4195a496170429c81250426113400a84df09b201cc17a84030d4a379c37987b3126220ac45f8de515e2329450f82092d2e55fc0a09839087e06fc29e853103d20714233834f0fe1049626c8407024a382461b86fb080a0654658412589b2005422682130a720b0c20398990bb2492c2e085631bca30ac1aa843f040e101c615835509be01cc49587b3124221c442d886911d6557437f9281081610146528245307e2714185839b024a010a2b1c56f0c360f44ae4939b033e51aca3487390d361a4c49d42c3880e62640398c31125621c447b8de70c360f44ae4939b28d6381c39c82d3058514e61fb80148a27133c2f9428d85a60a32287c0732aba2fda22dd4230be5084e0db8513002a084c307861b0bf21364c8280730de6240446d8dc32cee3792109c5130de6005426c807328de1bfc2878901121a116c6e082131bad116ec82851309b20d643798073123e23a4231845b1599144e00a84d90a26186c6f3451380e637244c48e0912022434a3786ff0a1e084c6fd450f8bae183c2874511a9ee10dca5b450f8a26143c3bb860c8a0b0ad47b4445b8eda5d32226d53b1aed0fde3c885d70a2501ae1c0832a802b005426c806b1bb20c1c35d8ddb00e61b1c5c884030b5630a2183cca30d8e0f645c8406b802a01ac363830707b21442183d53b19490b4622d8ca8859f2afc1ec8a96835b0c1c655406b889a0b3c035801509b21b1c16883f7252a17040d68df315e637c45ca8209080630b437d8351087d06b626c81ad0d761414a9d8de88a0b157494a85c107021b1c3c880730a0a064c28884030a7220bc2fc946f0e361d540a1976d28ce63c229ccc2f2cde16f44728dff24f61c6cb9e85e08a2354ec5c945058d8e01cc54b84030b562aba1fbc6c70d7616640d683f71a3e0f5c5cd43f78aba01cc32b83f70326141492585cf1a2d14161bd878f0ee61f7a1fbca9707ae2b42168c6c700e635ec5c086bb1afa100c2d58c1a859f005c226879100d600542a49931059e1024168946f28d651a4bac85630e36108ca2695c085a3005cab685490c2e0d743ae871b0a2251e2167c01705a201ac00a956d0d761e44c988549089a136420186c70a0a0fdc6168af31bea2e5432b85bd048208646fb809b0e36588c167820d0a0251bc3ae820309020bf4a8881af00ba06f21fbc6c7080660c435d85490ac617e41fb85391a3e201457c45638f2251a440797588a73157403986570a720dec3c7890510ea0f5c3ef8193152d14e632b8ad116d6064cb37821911ca026c93d8ccb09f914165cc83d730623472168c06b002a35ec16886bb1afa195c2a4840318361bec3638b810432026c28084590ac5113600a84d9080a101c1be837f089a1bec25dc2450d8e1aec039891f11d20f64a688b9a88b70f645cb437f80e62fdc35d86fb195a) (ReplayFast.packedGroup 6 0x348c1978df8997b5e147504c379c2e377c6918d812b2230da654d7390ea50cfe3c1833e994f3944b528e88993712948844c97a9b2115a4f5c785124223ac23086730eda2b32428d73f17f90d76b238e14864f0c9c3ce88510c1e27ac22d852509ae0d7401781aa90a3106c4284c7f802a32ca158c2b100c131e637b87072ab92eae218874c8a971c0c3868d6883a30744059854b0ca52b561a387ca944f2b546828d311a7a064cbfd406f80de0e92239d80f02aa11ca4ccc387070a1a0c2378477006511ce23989991756289c2ca4c7788de11a2638cbe30de62fba620c35118bd30d62998cbc9863387429b8e5c985b3b1475f92ed1d8d306673a8c191cdd308e7378e2110ba377260dc53b1c6130669768e76982b00546f04c13abfa0fea604cc592606367a4ccd495301e26647a7444f8936113c2c74bff8a46678220ac77b08292ff637990be918f00ec4634bf1802a382a493c08d124d1c261de8708975715acbc7453f8f5e14fa030c061256d13a603094ec81a71c34069445588ba13a2011c029004506660938198882b115420a4ba98df261b23afc75f0de61bac6b04ba388ba2e76b098e7c832b1ddc0ca4b95a3d646f43a391ee909303bc424458b8f02112c2c5982696a31dfc2b6856b08ca0e9259cc7110df6302259ac4611a4d2ba6230845f1b092b7e5a88d3a80fb2ba459a8adf157601f459c4b8998de3ae46ad8ebd00fa36c20cec0e30339078e2ab84fa82971dfcbc783850296078c234480f901e1f325c0ce771b364c0c6294b519cea39e4628807d1b312cdeb2b81ff03192bce1aa8b4095c71bac5d54abd8e063b0a1b9c3731a212ae66a88e84955f069c2fa4a8b828216ca542cd0d1b752a0e81f98c11f56431253fc7af0f562e22536cd951a6a39a49818c4a94c739fc2fd8e86914f0e4445345b7840607fc2db46f18de2304c3768c148de31bc437d8d6094a7118cad04a37957a2ae2515c7a9145528c66278c4b0de239a2515c7ab166d28a622e948c944f15b41ac4a1f8412452a50ec7af0f5636f250cca191c261bc461b4a198dd61bdc61a4a118ed21602506c45d1c7927de1fe842693871ebc3d58c22935f037c1b54815884665c23e1c7c30dea20524bfc9af12fd241e3be84448ae715cc48349b588421c9caf342518ada09424d7c6eb0dee31da130c7a90f563b32128c26104a200ca4ccc6610cc6052a4c4c501080a02ca4bfcecb0de231e24bccacd06dd24eea9c97bd0dc524be14c97bd2b45246e3d78d9a92135ebc1e449078f46604a482c2092f7520060fd880091df1404471c54d0a8e03ca46ac0df01de085a096d27702590c9e3ce8423064d22960a0858c913349dcbdc488d8b3217da441c7af2afe55949cc48818062007c136479b8f5e1e6a434c0d506bd218ebdf86e4909f06240c6804d24592126a5298932c6920fe06d9754907b15a43c0482f84122a723fcc179079d11d60b283c8887310840794419882e106407941578ff210e20a5c157029511b623a85910b1e11b40a444758ad60c3c0a484750b2d20b631581fd0be920663fc967e901313f42f780a70b310b7627c82dd09f920165ff85b28ff3632c2c847f1840603ca0a5c14b00651fa6201821e871b0e34c0647d98b320a223cdc7ab1b691e66c8686248ee709740f0471988ce1e0238aca271b810cbe20989090bf6064c197470fa90617c2382c6fb18811b4626986e08d9f378c2fd8de48d2b0b4c34a46bd896e6432359c1930fd11abe0cf98991c111a9641f840d2faa349230bd52f05e1184e3c1955a80b3016441e460d8c4a0ada2f0c531074912e6add85e4821308343e481090971177ec5c87ca802b005492545c5861e16422ddc7990ac61e022a0c5a50a824a022d2c2031d4610922a0c7910f8e62e40768eb689ef0374921441f83ea507a1a7ca130dd10c9e30b87cc861b0db418f40158baa00520a7c79128de51ac0a782b68617174492543079866091465642df88ce0f3a0dfc08308fd003e15b800f0f9906563bd877f109d053e077873880db5ffc2a0814f0ba608442cb86530c9a015c27b95e500d9005600a81bf032a0c1a103c10f0171050e04e8218802b6414a9d8014824b5b342d94015802a06fcc128125032a1e44bca84d90d8e06b416f83ff0c32081c0a1871b136a0832103c7910b4a01cc3d9885b1856081c22c981701e61534280959b17250b7e36382df06161bb46f5430b8d8e1004039891f11d222ec1868ca506162a5c35d824329a22be2185c14106150c366548df131ee55aa16fc7912f2a1c6ca9f83ff041a51bc20f85ba824b54ec0ca81bf09b201cc3638125035a0b7c1a7891f11d222ec18683270d7637a2193d0bf29a2090c193430d952e2e3c186983916a916ee31280df2fd6143a00bc017123516e600b88a48b57005c4714599802e23522b8c0170ae1159600b889880b3005c02c424d802e09320a4c017029103ee00b80fa86c7005c1b14281802e0a022b1c0172c5d14f600b97d68513005c14441ef802e07ba29cc01725b9002e00b800a8a63005ca744011802e0042287c0171f490d8600b836089cf005c44644e5802e51e225dc017201911a600b97c888cf005cbe04465802e5dfa226c017243d10fe00b8c708873005c9b943df802e58c21cdc0172a190dfe00b94f486fb005ca264359802e4892079c01701e5))) (q (ReplayFast.packedGroup 6 0x4f6c7104c278efe342a270c42715be592c2a8835d1b9a47748e791a31e0e381463384e13176309a6e6c6a509b2592c213835d1e0e381452691cf08c637325c0c25f0a8915f6490948d159a23ac2be47bf9b7e24043d9893d10f62e0498787be9f3319ac7cbc22b1d4931966d58c649b6736cc2068d5c9f2b13040788ed49d97037406f873c8db71cd450986db01c63b2a7a7c66b1e9d3e1e19e836a9ed70b1c6fb4b81970234f256fc78315bd3da668399209d070b1c0684c659c5e3a0c72a8e950aba3192792ce792d5e39da72dc7a9265538263d487ad1cb508b67838e05045a19ea702ce051c122fc41e28d1c9a47349c69a885d1a6d19ee691867a9e1317042e785871b86118c6f34d239e4a540c23188a294a701cc6058ad11a3a348c5298d129e0f13646ed8ddf182a0f1468a4de19bc200e233ac55108f6310c7838785114201cc490858d11d61db433a8de6914300e4698846108ba2282783c55108f63c1c03984d90e2a2bbcb4b8dd69e0f00e469883b11a4e117c69a4f05823a0daa77bc4d308ad2cde0fa8b369caf365472e8b0b1cda395c1978d349db31e0c2e48e6f2dce39d204fcf89203e547c04f44138e22104c68286a5150a3b463c18461217e23b447488bf0b0a1da448f4eb1a27210dc8db407b807601ec3f388370492546410e91832406468a720c9f51b7e24043d9893d10f635046048c2c9c0f5d7492f8f571c0e118432b8e6e9c773c2426c8ed109623c12719c783123e5d7492f88e918ce308a682d923081e10446824c19967236345424adf8f0a3bdc6768e68944f2b7c5138b812e2e3062598c6592eba381a32cc783123e23a47ab94d10cb22cc47598c2309de39025c4c78518623c1a353c73506ba10bc8ac91a305f640aa271cdbf0f061ecc43d8931115a247c4748b891b6e1a9c80f90bf239217242718e40992f1df43bf925d192e126a6c7c6a50e222a147b48f6a984b188c3c1891f126223a445686a70d9e371c8e646a78d4e36dc85f8e3295d7247c49588bb241e3a3c71d969d17e22cbc4088eb0813b1ea43d78ed915d6363c04e8c2494671b9c51986e09eff151425d8a589efb1bcc1e24f7581da036c79c4f718ef63d8c1874f6d8df6363632b8f5688271bcc37c8d2d1c8e104c6c64f6b8cae19cc42e846115d210346934f6991d653027b3d1d91f1e12a48e9434fb12e155407882eb069d3d7692f8710935f03c44d74f5989365f6cc374f21870611a41158f209eaf1e0cae24f558932502ca5e80f110c53d3ebe586e09e7f03b406d836a8eb3109c0dc87591bed3cf67c784a523a53ce61b598f29e6f46941654f31a24644e43a391329e5b1274bf286e89e4b19eca6884631c853c863be8ea508d136963d687af1b4936a63d687af1b513b5e358956f0065288ea838a229dab0bac6e24ecd89a664322cec78b0b3915c67b185709d9719ac50b92610e793a9626686e69d371e0c3c28e6a957b1c0455e4e3fad6217c271dce6b2ad63a926dcc7af1b71310e62186f70dea1bcc61f4c43988631cc37e8e3c98871be437d8c429c2b298c74d4e0d9b8a27d2703ce071c1a384c9798e148c7f14ec31f4d8b9b1634ac71d8c3f2b2238fa761cd15182a3774abc8d749b8f371c6eb4db19b6231ca756cd571b5a3ab463495791d6136c66d88d62941b28347354eb99cba11747184ea388be118461d4e1b9cd2117471d4db788be118470d40ff81fe0d6c7574c37986e384a6d8cec91cd63b14ac88db681ff3abc4578db118de03fc75c41e38126026406b80e503c534e6aa78a128d9b1b3469c4de59d460acc15691469a47348c6f28d129d6b3c8c1568a829d473d741528f6e9ca3385c6e885371c0538e628e85549c170ce4af142a7854e3c8a6bfc05d1afd37de7058df7094a12bc8e84e0ba3923e2425491c483733c9c79184a51fba000470581b920893876af584c093c7278c83984a520e9383e25784a92371382e82a84a520ad326e2578c9a8ddb1bb43758be49bf337e4299853b175937e65ee8535174d0a9e0de82a7150537de7c584a11f191ba692e86e89be74974a8594889be362241988a429bcb14dc68d4de1876234c679b8d31281a3ce26ecc039055218bc7be91bf09423dea66cc62f1af10d7666c835c9bab32f429d8e269b97151425d93d4869f155428f853901ca0d3a374d50b0dd1181e30395189b930a947b84dc5800e1b8a6decf9b2c2a3e8a59acb351a5528ce1a182ea9447285c91980070cd6498250bc6e30dca026450949fd9ebe4584254915e9353016c24049579466285c4fe89a912ae3f5c5114d678d0235fa366c2a9055a1b3269ccd39056a359a6ddcdbb07620eb48544dbba12a45fa6dad16d094a45ba6c2d9191b071b3c84b48a1876234aa01cc039114135febc684809af70ad415982ad228535e67ad8f5d09423d62450cd791edd1b3e3678de31142380a665ce0119962bf2242c48522e935e67b484a11ed51b367bf8f870d9a3dd2317c2ad007300e425784a9230900e6317918c806f00e401b80009acf45948bb91709aa33dec2508f7c99b34d0c66c4d399eaa3db2698c4af094a42da64bcc970bed346629d8ca89a2303dc9f180009a1f14743264d0d8e0612fa65eccbd1d15342e3be84569a07535ca85946e99db36541698c4a99c71184b9f95b299b35b4c70b47e18e021f82665cd811c2e) (q (ReplayFast.packedGroup 6 0x3b0a142c5d12975001e3548007050a08e2117cf991351052e0c081171c72193207fc4b109463e2a04ed131086e46b203dc3fd080601ec11d83a3049e097c12e809d2a9e03fc17886bf045e052c187842715be1cd44fa8dbf1b6238146ef8ead124224042e196e30a761f8c49e874f2a762af46168d40861f27d46df8e06845f0c3cbc040ff813a01ec1ce825d04be093c1d18403080a0ff435f80ff045e4f74179c4810eea3e5a117c23b045e01cc26c86af1c0a248447582f3065f5694031855885e7332ca818af91afa347c6fa8e11065e37f2117c23b0296054c2138f6b3386018cc3595a501ba3b2c08e811b022e36ac0d78ed5037219541178f571cae2ca45978adb165a1e141e2422f845e3ac45948b2f0e0e2cb20a5c6a50e222a146828b3929a211847ae88ed0f521da445f8b1d1b6503fe03d824f04ba0e8c7b89780813b01ec12f824f04760ff42138403080a1544621809d1b7e0bc435f8735029603fc23d8a53166236c47028ead1bbe14ec6c5845d239103fe1fe8405080601ec12f809d0746093c12e839d0d7e03fc40b847f061e112c3d285908297306438840ffaeca15442ca94a5002e15ac2b6856703620394c898957093e0b1c3ac409d880601ec12f8c43080a5d942a8825d049e0e8c11d83fd084e1afc03e80ff02960274529891f11d2054c7b58e050cf63c1a0a9cf5508a219ac796414b9886363c3d487af2a76368a07fcf710b2901f623f988f097619ac7ca407b80fa553c07f83a50efa266403d408188ee31da03dc08101fe0e9403e954f02961afc39a87790efe0ff420186171b7e0e1c1c28427080a27d41798adf0f4e170403d807116660b24160834b0a721164028818302a612ec7ed84fd123e2404296889d121a12d457d8afd016e2be229cc50109fe670c08b853880f703fc1d2877906e201f4aa7814b01021afc39a83fd084e10142018dbf05e61dfc30b8adf13ea0e1c1c2839505421a2461b835d120245647c991a3121a31f403d46898d1211647ba81ab1b7e1e9c2e089f51256247c9078871117654ec71f8a2713d62e72344cf75084e36fc179953b02de264c0c284e391aa5bc2179d6a905e5020607f83a5070a1df403e954f080610141fe8f2101021afc270cec31daa1b8cbf98f3681032ccc028808130d5104e4f58b0e845f1bcc37d8aba81ff1b1435f80ff07fa36fc0aa953b027a01f42138403080a27d47b4822f08b226a4358822b0f7e2b7c48f88bb0b0a1574bce8e7f2dce39f2117c07d080610141178b33010a1404119d72509fd08be1fe86bf2a76055407f840313ea3da403e8427045e13e44c984b709b20d746f58a4d1c0908be1fe84050d7e54ec0aa80ff1b7e100c4fa8f6902a2051c1cf807d084e14b4ce1816f00c613fc25b85190aae21fc06e82cb05de0a7c1198adf045e5bc40c6422f827a17043d287810ab624042c6890d1cea1d2c68540ff82aa01f4aa783fd080610140a38151142603fc599808530d63e5c20940ff80fa1afc1fe8405080605540a88147045e553c50982cb2fe63b5407f803108271b144d443e3afe603fa179c6a50e22341459c89ea845f480c69c8a17068e371207fcb1f06d60474280407d880610141fe86c50d7e310c1178dbf0e6a03fc1d2877f06e21de41c387a70c2e175423d8d8f2a7601f46e686bd09c101f66218dbf084e15446c78a53125621c423d85c113262ccc0c182c900fa3fc41f18d9f0aa2138c6338a25239101f639a8dbf084e01f45848eb10fc227ac59540ff8d7e08bc20186c5188615441fe8427027a54ec0aa841314a603fc61b8deb085e38141ae868881ff10141fe86bf0d8a04f40aa841308f654ec11787350806310c2a8842702a202ec4c9817d0302309424e94d7093603c48ef803105e603fc2718eac932737dc24e849b01e2037c0188f38845f100c3628c430d7e15441fe8427080a54ec7b4822f074a1dfc3bc877d070a0e1c3d38ed50b82037407680f109ee02e40d5816f013a3f6c71f8e1d0b2a06141608a53132636145684a538f062e2474d4993923e22ec58489eb17462c0a117c3fd080a100c36286bf2a763da46218427027a0554601807309b23c1c48f8a531176051c4c98f090f4e1ddc117817302fa0b2416089ba845f19b40188fab098213546c1818d09ee48e41178dc49b0750cc09482010be1264e20186c51886300c039840502aa136448f88bb0d7e3c1c529813d07fa54ec21381511e121b6c3d38ed50eee037407680f1132652c4315816f1c7e0b046c14c038d8a055423d83fd0d7e54ec7b48551084e051c6018031093637dc0c08c25ae6230948e484a72389309625184ad23a1300e362815508f610141fe84030d7e54ec7b48c430aa2109c0a880bb0db602747b18f2d1daa37dc07680f109ee060431584c1146a477c25b8e8b184a3a1236dca130db6025c50b4849980661ec42496809f5b05bc0c24451a97a3d54228849309813eae07880df1b8a0dac117c22f05953e96a0e92612ebd26ee7d08903920610dc4dd4fa1a1060ec488c4f259e92449c252912496c72d8c84242fba33a454c17d901e9d873b2c73ccf871e720d1c1654e6d8c165bca3a7c4370e9d377e6ca8e6d1cd2534c62547bf884e2b7c4fa8e750f7d30a66148dde9ceb3c94b6796d698533b0c6144d0b9cea39c447c8e7898cf1184574845f1d46) (ReplayFast.packedGroup 6 0x1b1c05f80b929320aec12787730f3a0e041c683cb0c921a2421193cb0132116a05fc0b9080605cc05f94990ee60e0433d95050f3a0424090924b057600542e0838d143d0486c1880b8817f1dcc3ce8381017e212441e40bf870202fa05cd84b0d8a340c23d80b90242020c16383a50efe1df41c28387302a07ae357803282436094363924b0f22340c2a886c5309611ec00a80b90242176420182a10456061412b88d129b608ec127825d2eca0e7416281b90b321e0408f865508f6310c40b8437144e3544596835b13c607ac7738f5682430a841ca9913030605e427b82a311a234c439b8df704ba0e7401c8de1133a0f6c090886b101650a205cd24b0b821b1400a984b08f61b1cc1285511a061e4420186e90fc202e4512823b058e1f44526c1b904ae18dc40b8a278a7614d458047d191aa1f42512c4030f22609492585c10d8a0054c2586c7074a16541c2838701061cac50fca1713771bfc62188fb0f0626ec6d4835b13d663c473849bb93321eb43b387af175236224ccc78313d65574ab08c3b19fe312247dcda511f6255e3c28e4c91f7310c26c890d11f63abc71e8b2d143e31ca47dc74b2aba14ec63448d188060e943bf87790efa0e141c387bf14b23dd416584d102de0adcbf9839b0309165620183a50ef21df41c287bf0fc2019c16540bf88060e94127825d0b2a1cac05f88498ef619acaba45958eee1dd42ca988f09761b9e37386e10e5e541240ec0510975205e21b8433237e50846fb480fa8424a023f0c0db01be1832241c25d26f2120c01586488c6f2c845878b070c6e2cb23eecfdd209a00023e8d251101d1efe14f844315a91dbe90d82730f951d6606e874f884a177a395c2eb111203b4078872f11a21f4226ac6e30dca19ac26a46e9835e07ec0fe87cc8db73abc37c8e348da3416c0298063016613e406f970482e7097ca4c8b8100b60ff40aa81472d7a05cc6e546bd88965542359c19d0b321a522b8c25d049e0e043d18571079e0f2c335816d033a119223fc47f311e12ec7a746af8b323bda354c45d08c22c0a2f0c381079e4c842f046a780561204c0b46a594263e5c0194173a34a2224bf8817307911a56b8598070be11a4601984d306c51a2650b809714261b4401945e187020f2ca4c83fd2626178206cc62501b119ee3ce8421260d192612785991d9a11922f0c3cf02e705cc165401796a2005c3c092770bc115b6b9d98dc8aab195c348454f8a561302270c66532051366621890088d73abc37b8c6882131c6c084442991f6637a1f1d7c30a9d0d3e3c198f084af3d343ee84af04ad0c3eae484cf09810bee2fc86ff159d02be057805e85e7177437442e781e20a7a117c8490e5508b61cf82fc845754f4c89818483a320743f340078d8e001a0a9c6fb0de631ba037c06f0b2a093c12e8f7080f719b436d4067afe60daa003c3fd084e01ec35f80070d4a054c36285cb00ce07442eb87a70eee1de42c883a504ba0b1c0c5818f090207ccc5741d1880610141fe83a300b6175c0aa847b1352074411586a680cf1b1420183fd00ce175c3d387770ef216441d2825d0509054e1fe80070d4a1afc03d842708061014362815304760e8c127825d08d6175c3d387750f1208b439a97e906ba30a48e7906f0afe4782116c46b0d5e1a9476a80dd016608b437f86e3059a13643528e0500e61ecc7ab887b0ede195c1f08d7c845b13643578073045a14b4ab080732aae385a116c4d90d5e01cc280822c82a7001c20186c50d5e0ff435f807b02a6175c3d38789085e1cd421386a506ba3c340398e052aba360470b86951c25054e00384030d8a1abc1fe86a50d7e01ec213840505f61e9c3bb87790f12163c1d284d902a60b04164817302fa19342fc87bd137634920a9c7a70eea1de42708fab09820c3c37183e3234a0b9c32992390595001e35f807b07fa109c20180070476093c12f822f02a636fc4fa82f10b963da456f8e071c810b8e214849c82a708bc003839d04ba097c12786bf00f60ff4213840302a60a142e58f6905f60b1c07fc68901fe3cf2142d3dd05e611ea117c007074601ec2e894ac800f01ec1a7807b0b961afc00384590d8a0ff42138403080a019c0aa847b13523da411586b115be39044fa822f1b7e1724b738e96845f36fc7508d47163236843598e8080cf1b1420183fd02aa08bc23d400780f60d3c35f80070e6a01ec2e583fd084e100c2028f69050a2ccc0be82e3030262d408b864d05820b24b19851d2256155426f8066850b0ff420186bf0d8a01ec2e582851ed2001c2138993316a15b43248e3b0d1219ec7204689a38a3e2425591ca8cf71cd407f84611cea47822b6c07b0b960bec2b3c64d08a35f14b2b42fb8bae01ea04fc2fb013d001e03d8007069f0e943bc920c829744bc21b91aa800f01ec2e586bf07fa109c2018405073e3da42288b3302fa001c27f814b05c5001e0be8b33297a001c1718181022e14642aa864d09be0b0416496332256019e03384a30139019e8e291cf22a6407c87d9179225e019c86742e382fa0b8a003d4bd0132013476586d9000e175c0a38c2500663e5c1a744518b963da4213899308a2159c37291a52f7e0cdc16545679d86147c33684c088a3109c2e58f6913260c3c28c83e30eea48321f1c6e307c646942aa811d05950f8e37191a507c60b2a187c6d9000e)))) (q (q (ReplayFast.packedGroup 6 0x1ac4a8b86210456100c084849102a21d3c06e9247131108ae362824f04ba1664337853c8213001c0ed806f00fa1b1c14295170d620e94084822a850b15040a741dbb04a001a03ec3ab050a01bc0ed84031f321e5c36383b30ee6051c1d18d3900fa17821d9c7970d8e01bca4c954f06690eaec1881da86d71bdcaae428580de076c2018f990f2e0e04362924b30961dcc1429817066a52640a381750a861a9219ac2bb071a1192197c257086e0b6e8df8e0f1aa1076e20181da851714ec31c89150ea1076e00387910d8e01bcc12954f03b61dfc3be839f073a3c8452c8083099e16520edc007304a612c3c886c70d8a01bc145825d03b50a2e142828b065e1f82145c0b330d5097e3ce881482db4f740b6803302e7575403282dc82db00c414386d104710586aea84fe81fb1af434140fb8efa11a423b868280df101403740b98a6a306a037c3fd01fa02e400383810f2e01bc0b68161051615bc94a86950e265272037c0b9000e1e5c36280fd070201bc07d8173049e0974c18956f0b3215b42d5417381fa02e40038797070201bc07d85e1050e0a2c94a877302ea1acc1e640fb800e1e5c1c09499049e097415d8173079e1e04a19987280df02e407e806f0746001c3cb86c70702100c2f0828b00fa4a543bd869502ea0f32037c0fd0172001c1c087970506100c36286c718865264037823b049e0974bb28483252a0aec1638173079e0f2c3c0943308165f349ac865501f617c42fc952704be3d5c13cc7a90f5e368a12fc1df045e255c3de422f8f163a3a0efcbf103722cba0b6c007070256d42b79499049e097c0b688992e7664320b6c0072a9a526412e824f0f460e042b8899d051605b4359949c82e716640ce97b281fb54ec07e4161800e04c61d185e0820f0e04a4c824f04be097400b40fd8172001c94a80fd0172001c09883810f2e05d415d83ce81fb02e400386c7020e04c40ef98310aa2051c3b986c508f6100c94d879731ae04f46d58381074e0a841ca85e1050e4a547d282c10b8205fc0ba8173079a102c0b08c6501fa2404575893d06b65a7453197832c7d058639a8161291a39d20efc155026105ce311873504ae1b3c1ae914082c33e74828902e8263041c05c80070702100c1d382a1072a526411d824f04be0974bb286c70f2e4a5414182bb058e17041e783cb2866067400b847b0ff204c479181b907b600dc52541319b564a6cc188e330c6e2cac57b8abd11f5041e08383a30172001c0f080b9000e041c20186c70f2e178403e814700f5041e05c80070702526412e879705760f3c1e5935903fe10ac0788349142e04c4372407d850e0a2c76a406f800e100c0b99499049e0974037847f00f902fe4969468817354ec20180b9249605d40c08d030d8a00540aa847b304a1b1c2a88d3102fe095c0ef85c1017e1e4415083950ede10dc0b083a707020f3c1ed82bf10de46fc6a8810725bd05862a8847b04f203f421b816081fb1e0c3c280fc82c311ec2a8964b1256248443888eb02c211544f5835b1b6e0cd4611416194da192416d82bf114102fe20180be8243522c90240bf8172051c0a898d70d8e609492587910aa206040bf8175017e04841c083cd079e108c14382bf2962047c34487c702c217ca090c0b902aa1b14c128d0324961b1c2a8801508f606040bf825704f202fc0ba85c10f22051c0a8813d02421efc1178de1074227b44ce42798f5e09e457483279da63c4c2548f0e84f336b41048ae6845f3dd43df82cb086653e44c94121870a19b43c0855b08f634c4621858d01fa1e0c49088eb1a4637841d983ab2406562c3718e710dfe266207ed72f161502fe362801524961b1cc1285511a0602e40aa847b030205fc12b81751a62077c1508395017e0e9c1ed99bd10d502fe05c86c5002a492c36398250aa2340c0aa847b030205fc12b81751a62077c2e0879131ae04f41508395017e1f84397836b024208ec39b8de107b610dc40b886f0cea3dec80980fd25bd048673c82cb0062495495140b9880602e409083810f3a19ec3b99499294202ec11d824f253609e4193822f0d8e492c68182c70576177c00a93dd071a1fe421181ab037261cc2d58a090cb2259213cc12107021e743b9949930961ba411d84030176528400a828327ba1b1cc18924b058a0b1c15d85510b821fe408f8a4c824302e420181210b4a4a6c11786c7304a492c3c88d03002a11ec2a885c10ede09e411d82c5058e19243278ae90f5e38ca327c5c908aa317450e83551df5192616d8e1b141a3ae429d8f77237e33b41aa845d187d0b6e3cd929b05b61e143cd892b10e23a446048d4085b739ac72e8c3116163c44b4b42798172100c3c8876f2496170409085a5045e609423d80150d8e4a6c1d2822b0efe0dc41c3804b0306643425b827905b60d6c2308ea308be38843278e1e85b7172422a87af1de63bbc7708edb05b63be222ac9eb1db109e694d879b04f2386c5068eb908aa1e1440886a888ab36546258b0b1a6a33b420693db04123ba213cce2904f2115474242799cba2c2c1048278845708ac20183a50ef20e141c387bf1eea0b2c0b782b7030a187c27b839a845f15a411794a48b4b097ca50877f0ef21df41c38683321a111c26b987b0a4a1f22090c6c70806612c3629825249600542e089bb017d04260418468817f51bc2d292808173) (q (ReplayFast.packedGroup 6 0x24844f588eb19922714626404b8b9e012c338888708f61afc68180831a061704083408388461e74041808502f60f242fe94ff079e108423380f32aee115a103c35b06aa3a8a083c671002a1e743da8965013e15cc2308e18813f19c400a855108f60c9c033c78331e227ac73885af1cbd012e2e788870096001c338847b12ca1e0c3d286bf00ce0604599818302f60f242fe94ff079e102c4ec83f5051a1f74083883b04f263c2033c8870d7e1e94003867112ca019c165823b013e1a54146865708163d5cb3a835c813f1544338847b020e497c1c480730ff20a0c1974067910e1e941c686bf000e012c3388965040e3cfc1628067071259d41e787f9081605d404f828d851a1ea4039834d8ae65e1a146c6950cae0d6c3c1867109b224847ab893d11d65a743768573048a311204fc67108f6017c1418551013e0c9c039409f8ce211ec3c1925f131e63c42468a13145e20ec2d5920b0fb9019e79f8207069a0e342e0867112ca1e0c98981ab07920f2c0ba817907165fc4033835b0d2a0d743f784d90fc6236c3a687070c9d019e003867108f6259415087830fba041c04f883b08663bbcc78404b910e019c04181810096060c0bd867112ca173c1e481d903f653fc2fe80070f061e9435f89d9071a0f3c9549299071617bc38984b71b7e2484719898f11fa0d6c34a959d12ed019e3388965110e019c165823b0b9e1afc146869529a223ac20087ef8f0624841aec7a90f5e15cc3f7428d8802041e13c925e80cf3cfc16287a50d7e019cbd984012625019e4438f3f131219c42009313079205e40ba8013000e0e341a689650f060a340838dab25520d74486891f06b61a54474874d03b25344380810f00ce25da1aecf3f13124c4c6d592a90792263c0ba8179128e0762146c99d110e3cfc4c4834d0ce225940038783080238fc98983c9079605d41b8838b2fe2228c233899906b61a5432b889306ba3a8c230845f15d239d47128e21081e0a321aecdbf12020d74b38499d9d963e1a4ccc99d1f0e26624cececb1333224c4c9cdbf131f38cc2e48976914719c423d81cf00bd1a5633888a308c61a524c4d7b525424c4a2dcc5f50c4901dea438f2f00ee525c41f81fd0b7125de2d9824518b925963638c4292af133c2ac95a5146600740314899848a1e0c44c494b91ce22e42c085870eda42d2061c6ff0185251e08781672842004a41cc839290d248e5cf84611775241e93a93df022e1402482c8bf163923ee95783ce84df00a400c826e91a319cc85f876d0b02387a23ac0f106925aaa211c42308e9035621580d491970144240454f8a9e1b82450c4cd0065226648f8c391ead08a611482ca912f03c4264886310df132428f84f890d75c64954484b8a325bc2424c61f0e6256da174d6230dc60ba4019424f849e63fa2e9c4cf31bd0d8e2e9865282c31bec0b0431b8552533a17dd70905f6587a0d2d56d0a92133c2ac84fd00ae02ac18d83150eba0ea41b181a503dd0dd637986fb1809041e3c189012086212c122810686e70dd41b9483d871e123240bc7a91b71205637f8e5a901300546e847ef95d235ca3f0c65711d223ccb7e94d08fbf1ea46c646db8de61b6a29fcaf11bc61b3c29f8d768d2b117c6ed46698da233dc37a8cb88ae719c434a448d8cda1232155c02f0ae5077615581dc8adb19a42b647d18ef62ffa20ac52508291f3e3358ea48f4715ac44b46ab87fa1aaa3b9c0d710111cde19a93a48e5f1ebc5624713ab1228d20eec5070fdd010e0ee804281a71e2c06946ed997e33f442e8c7e8da31be43e746b38df21bcc723469588c6117c60a46898726575233dc241037915c62b888ca8ceb343c32945e18bc238ba32cc9472eae1bfcc20464f9c5e3a346f78905163519266308ab318ae31541bc44659172119231bc7af0f56365a2f0ce2b2f56361a2d2c77b120d164e0de8fdb1e46417c541456d8716164a0b9c56d02e516561aa98cc8ae31bac37a8b048adb1bdc37a8c0c8a8733440c98ac08a831ebc5c6450f8a76380c29a8e3685c3649471f4079899e3cbc03c84c10a5603bc22d4137899e3cbc03b82e1006616642fa9487026e502207bc92301ed120e93a93f9063d063e0c7818b03e605ba23fc7790efe39b2235c4cf1e5e1304765851f10c11196508890085bb153416e4455856a10dc7a243b38dda31c21d5c3610b550d964a58976861b025c04980d701c60c3219ac00727610aee143862506ca0394287428781b651f2142caa30e022a9212ec14702a200ca127c72f0e5a03ca115c785296d076e72186f91d8105ce60b86fd1a5904c60988b0882db1dec140868282c309047ab41538aba2efa0a7c8710fbd04c62ae8b1080d3118c03441098df21bcc69641078f5a1ebc60f407d899e5312037c98f209d001e35f8006802f054c2354007aa760ff4202807d000e042400b810702aa051c3cb877308060e0445486c70d8a01bc098828705763b5caa7816c82631e5c0984107802e042400387970d8e0e04201807d0d8a01bca4c825d0576553c1e581072f9a4f741d980b302c1005e084807d000e100c3cb838111521b1c362806f2496005cc258773028e05d41e782870576553c0b686b10065005e3cb86c70702100c362806f2932093c12e954f002e4f740b98334821360c4003c07d0d8a01bc00386c724961e440a781db050a) (ReplayFast.packedGroup 6 0x1e9c2e08584804315f4443840507020e543cb804b0ce20e9c11d83fd2932078409e814705fa1e9ca9d85c102fe05d40c08911079e05acbf7834510ca5c2c21580ef00d6008435d84452fbe156c4eb85d900860a242a086fb168d010e12082af056610bc7958f491ef63ccc7a0845f024e010a144c3db10da1fac5d78583117a22e444f88db17260cbc230852d0c82231c25a40218ce21b24144869d0042156c4fa8dbf0b1a2ebc1208c468afb15f4443953b0f2e1e9c2e0804b0b0a19cc33cc3d9194919ce1ec86730df62fe2339c78309b233022c2cb930f062ebc23081070df62d0a1bac04b0f2e1614925953b0b8219c400a836704d61e0c2af83750c9e0f643398ef10b5e27ac666455f89262f042af9043121a41745e4458580961e5ca9d85848ce70d5c1a88c048b0b16143d3466b87b25a422c2c5850c9f2f041ec8cd28b0b17041b3867104d616141ba864e8cb30f64658437587b20dd2327c78307b22fe41a88ef1123e3d5c45d876d194a2c7466045858926157c5e590430f52243492f892320ba2e4a2afc55f167d15f63cb82450f4d12362d98243091909162e7804b0afa09041228b588afb2fe41218b428ac31e0c083824724bd157e3c184d9168115065d98bd91da22e5a294c7a90a8108ce11985508a431e0c26c450f8f16393a26cc461020d124e37986fb169d12362d98245169911063cb886907910ede8a882b51ec10e5e2fd8bca86b70eec7b0430f861e0d6a1aed111055a3d121adcd7b16ce3d4a187c2af054a0acc7b241a1865e005203dd25f1eae195c34a4077834201ec03b41a1861e01eea4b81a100f50c9e486893d02d10c1e13c846101d50bce3d481e88557157415542c58f5209e2155c69f2c260e5c45e88eb0ced01a63c1806884b311045fe409f8f5e09e2025d8312a76012c36386bf14ce221c52b8a4704b2118404f404bb062012a147c8e511ce483c4868168851b242c36541db8a76076a13cc6f313d5091e3d4891a847b1bcc29d8639122a1d2a103c7af0b5d012e363804a8107020c339404baa761afc0258887047a081c123846104b301cc33880150de61e0c6f4892112561f8c90781691bdd091e7258dd30f061e5c3798e4f0a76071472a924b0b8216bc3d783ff1b21081e0258207110e394a11ec88700961afc11e8007048e118403986f30f0624844758de92e8e540a123c8870096392c11e800719821bcc6e98c47048a0d5429d90432b4d08f6729820788c237b20f4c78b0e0e2484294955683b71bcc3c181c58f5204e63839560825f2734903404baa7604bc35f81390096027c7438ac50f5e0ffc6ce409f8de61e0c0758ac51262247c45f88e9013e1db4b31409f963a37a2025ce8b000e04bc02586bf02723a6404f924b0b82101c66d86570b92252c46d81c50cee23b445f9839163107161cc8587118220ac74e8b1907fe08246d08641253a071429681e91d01027e2e4809f0f623a846f686570b86336c0ed867711da22fcc1c84071631076e1ff85c30f16195c1cc83970b0e1a7c45b855b2f3a3a747f98da110e256fca4b4139aa7604e204fc78331e21ea4039809f1a0104e609c81db0de61e0c7438bfd31e223b43d48769117e16042e0924b1d19076e00386f30f0603ac48f88bb124223ac562925f2cc60c1c3b68b1c82730a8409c86fb076d04e613c87670ed201cc33988ed117e2c74745412f8096221c35f812f0de604e472f8bfd11ca239c907890d02d2399492585cf1c9505a6383820682731bcc3cb8783047a14ec09c924b0b8216bc3b3966311da239c470890d0c725b843a54139847a14ec2e486f30f06076c0b485cf048e12f406798f11cee1bfc70481391e5d091e7398e6f0f5204e449894b7061e238421b924d1cb108f60398ac51bb5076e29d8e55097a393a0afc55b107104e633587fa825f54ec72941078afa1d9c3b48c630cf103ae3b3876900e603ac58e409f8b86019c85f80838ed2241447640678f0652341cc857c8097221c025835b0d7e1a5437987830ce2019c0398dc7124224ac3f1920f0272020c23185211011020e6e087db1829019ea9d81068097012c03385510ce21bcc37c86db0106492c2e78e2c81071bcc37c8dcf110e388c2e18a41147e19c4b2580070da21ec423d83a70d661afc0ed86570f1638b40b485cf055642cc041915b04b209347418a13092652f42604083848e08f41cb869f0abe15849de815e80cf1e5c2a88671110e11ec04f924b002a17042e786bf1a06019c19382c10105027e44386bf2a761544338847b025e0a3404f925e851b1ea4039850f1e25027e0038783123e22ec49087e3115623ac56285c90ce619543b6828d194e0a3c2c28399013d0a3e70f86591bb50a36339876d0caa16044688ddb0cb239ba097c5510ce211ec13c87a900e63c4c0978ebc84f31e0c49088eb217e3a62103cbab2d39012e0259294820f118422f8e18813f5a44675404b910e012c2e78671020e00543ce828f0b82154423d89651a060afc16082db040e027a083c5cf020d04e6420874d0e0e2022083c797051e09d42e0867112ca001c3c182c1020e0d6c34a8657027201cc7ab8c2b048a33040348ca082733a8c230845f1c4a04e465a410784f20a341c48283020d0a3613c91a5020e0bcc4c942798f0601ccc788c330e0a32b2083c5510ce211ec3c1832731e2))) (q (ReplayFast.packedGroup 6 0x19ce5ae82f317b119aeabe8ce88c9354ec443858905ae1adc33586490ce31bdc2de466b8b860aec5d746498e820d9c2de835520ba243426d853b0e8215f4a5b8f01316a3bf44188ecf094a1194183c307177916f65fc83d916851626a9d802105ae157e66a83d917850b5e01086c70abe612ca9d86c51d261b14010924b0b823a1400a82ab0a76316490383550dee243468c82d70bf25cd46cf455f8d8a157a0f4c7a90b121e140f44589998a0bce3c382f28b0b1e143c38ca28aff18e4a6587b88afb1ea428845618f52071470a93288abf54ec01088871d0a00846f386c700423a4c010855f0042316415585610f523a522b0c9210fc641722afc6f718b1089e113893a85bf013c0bd82de8a870b6c15782b51af10a960de82a5150511e62c6847886b737941ad86cf197a14d46ea435d86ba0a941598f468a830a9401c452180be0d821dbc3b705660abc7c243bb973206e4550435b86b60eec6e4450f878205ec18744db8f0a1e1c66044798a1e39d4aab42e18efe0b82238cacd120239d4b38436f8f0a0dba231c50f1cea4c3c72d436f8f0e0dba1bac46f08ee119a19fc79708f21624238871885871c1c76342ab8f0a1e1c66342a79cba38c45148dfa852b5fcc51142458f4265e412283ca85130a541e09804848b1e8410f888126de158c65781ff08ea10aa0d0c8990afe1c12025d2192545008602586710f2e0084014801901c609141c081a10d761e9c14c83cf02ea09be50d83a483431e5c3d38245080660c41228887080a008433880190056120406b80e50aae54ec24b804b010e038c1b680e1042e00a413694990d9205d448981a103390916c18802101c6038406b8093004e00640148095009619c413788870512091435d808705320c3cbfb840702b2085c15383d9129d09163cb87a7009619c4010826f061a221cc18824506e90a26010953b00962602010d8310041091e3d4819a80870f642d940218042100c02142078f2e1aec3d38175033f0e0447d891082bf5bb467841078de6067a03dc6f305e5010e025953b0086193a033c2071765010ea9d80670cf201ec033879702be1e9c2e0953b00421aec025867108c2041c1ff83d919ae32643d7833f00d216cc65b871b080e51bc02185f919a2150c46441078f2e1e9c2e0953b00421aec1ec8cdd07fe335c3c587a91932103c19f80690b6632dc2038ac10412533408385f9099e521c2f9921508b501ee033953b110e0aea033d53b00962e4c010888702be1aeca9d87970f4e1704123804b00ce2d643cb833f08c21e9c2e0953b0096252c46d8bc70e3651bc2fc840706f22a72033cb59179611843d4807b178a195c1558bbf08c2252c3d488db067e019c37c8bc7174a101c54e84cf07fe05041bc8b850e1617e4161415faa76221c025864f0512118c0af84d987b2336a0afc66b02be19e2231c2bb05110c1e1ec8cce85770f6466042898096091c15d8289179219c4183801485130aec1448ba1060e2fca18dc6f301d6066a144c2bb05122f2215dc5c317250a261628b92848f012c5d7423b87b233ba103c3d91989067e3c587070fc2243c3a682af0635050e23095a90285066e566876d0c25057e23095a90a76050e44d97790969041ea5494cd0f16335a03dc78b1789010e0cd84cf09b61b22010c57d0ce2008492583fd0b820e0412f80152a76221c0258783008601ec35d8005024e030c230809f0482041a04fcb87013e2f72061c7831cc62ecc6c982410f5e5df4490836b01863982093cc491842027c637407b8ce20ff41c0825f2a7610143cb86c9136a315c7438d9d16262f0432b85bd02863a240af8e26808715f4338802124960ff42e0838104be0054a9d8887080a1e5c0258783024e01ec35d855f000a067c26c878306a2410c486905d161e010c6cc419f8ce20054290819e800b27d4621866531a61ca40028f2f0c4907863c18106833f1e0c6288c1d0de6081a03dd24b0b8219c400a879700961e0c36489b5033e1bec26c804b0f2e19c400a924b0b8226d40cf86fb2eba01ec31b8d8d1cdd01ee3388015033e1bec82188db0e36057ca37807b0bf21ebc1bc8ae4833f1e0cbae8c4708c2041c37c8c3d18ba057e38d946f03360aea093c57d0ce2008492583fd0702097c00a953b110e10143cb804b047652640f0813d028e0bf40bf817503020f3c09386bb05261a7435183670fb251bc40d832e824f1e5c1e791a524961704338801500961b242d28a21024e1bec1208a7f13d62eba093cb43055e049c6718c5c824f1e0c6278c1d1562010e1048882804354ec2be8021024e1aec33888870f06010c94a85c102be0ff400b975d0ac2410c4868e4b08c201cc7008c2f1bfe24841ab80c30e99057e02181270d7619c4443840507021e5c02587830b820ff4bae815f00e6067c4988f571ba6158445f86550eda116423185830f0204f41d28881043e15e46f589571b85057e3c1815f0df6158423082472d6a394a0afc78302be118408386f318bd057e3c18c511562091c3798810824f221c3cb87a72a7617041fe812702be01cc6fe8f6d185d057e3c18c570df613641238d8d1cbd049e093807318561bec7ab86571bd1049e3c181270df6136472a87df1c9d049e20287832eba311c23081070df2316c5598c5d187a195c33b88ed117e238458e815f0c91010e44387970096) (q (ReplayFast.packedGroup 6 0x5ecc6df84c508ae136c25b815f05c3376433c415f95c6248445582e109d619cc0af42e1865e2e3a14ac1ad016e07a444380af00160574125943302ea05ec0b28797006a17042a886830a8a177400987351b7e102c98992990a1e1d8c5d78bc102a61582125d43302f605942a8829901ba03c419c9743093a18ac3b1824b04f7150c36783b6849724bc0b2829901e218ac24e8dbf02ea05ec3cb80350b822ebc5e081530db50576a19817502f6058c05b8797006a002c0d681e9110e02bc0ae824b04f6099403a83ab192e107c75a81b9172501d62a883a706de107c39a8eb51e462a0c01b831706221ab403a87e50fd64b3443692b907b616240a087c308c62ef213dc5210d05092e0ae943302ea05ec0b180b70f2e00d42e0800b015e15440d681e9110e197c6f9854504ca0a540f584c5059e36ac0dc8eb50b0a0b44367859b171d0576a19817502f602dc3cb8035001606b405785512fbe0efc3ff9535050622c4167403589ee05e40ae82993091002e3cb87a7035a0ffc05b8887015e1fb40ae800b030a1e7cc95400b816e057444380af24e605eca19835b006a512c02b800b107e223201ad43302ca49cc3cb81ad03d202dc266803505c20eaa01ac7ed05ea00841d3803504ca107c060ceb51e462a0c0de821b049620d441b92cd0fce09ec060807486b750cc0bd80b702ba17040d681e9110e02bc93987ed08b215443cb99191b560dd423785310ae2512c06e82990d020d6a2b8c4cd1d6914c6098857107b225e2237cdab08b211ba266c3bf0a621ffa1bac4cd089207a4330801f286606b405b8887015e1fb44978e1d01be02d4340855106b60dd2266cdab286606b405b81e9110e02bc93987ed08b215443cb86490af2099402b87ff06b60dd4237cbc915c62ebc0a98acc86eb0e9c32f8e1d27ae03c406f836d153a3c8c356859282bb13dc0bc8299121102be3cb81ad016e07a44438375252a057405783ff2d3e1a0c23387450d6211bc2668907030913363cb84f711aa494414c946f079e133439c446f87fe1ac434181651d6e4f5c229846e859f0cbc16745bd87b22afa262c32f0d3d0aee19782ba883f2a74113c3d91581057605b81e90f2e0dd40d68887015e5a7c34184670e8a107c0ae818505724f7c1e783c907125f320aec0b70f2e06b40f48887015e5a7c233837507fe05ec3cb841f005e5a7c2e08ed732321e5c0b2822728665a7c0178ed70e8a1a0c26282d10b7a0ef41df864f316a309c0ae81b91625193ea3f80670f0a0b440af87351b561bb45e08dd931061404189867107b25eda2dec6590d05089e34187cf044e1334a3d83ca898b50ccb4f802f1dae1a0c35983bd098a0c644618500898b13343a2843b09be008437685bd316a309c262815d0aae03d4385912d0c9e2c6a385cf230372222c3ee46ed997a44b22dec7351b5616f4098912d041224a4798968d07b22e0a2dec7350b7a0c1c89689292d1a0f6455444cd9be6133461346b38d061e5c32cd5d508dd158632c84db0d66158470a85131bd1158626d87070f161584aab86eb162d1b6e49782992fbe5ef4c3e80dd01e2155c36d8659997a2f2432c85138a261daa36dc4db0b7a1ace18386b30da30cbc57f46b38d6622942888cb31252144a2dec6d10ac23854896456189b615842de46d18c9e44b22b0c5610d671bac54587428ac31584452827c8b7b1c1c72484630afe1d248e1446f863a13fa20fc4f711aa549c0bc82990e7a0f3c1e48389083d119e23385bc815f0dd433085a50cfe058c0bd8175015e00ca1bac46f06ea11dc2de469585725f341e446718ce21a545ef86cd1d751a564958bc1241e1b34b4e8eb28ce31bac3a18b250b660504730464f8bf62c422a0c54119b11926233847d091e16f60198163071a5f7c1e645139b7a12a425791e6891f198c129868283d354ec0f480b7aa7602da06ac7f701a90936126831e816f1b1c05b41378cbe5a7c09b40b78d8a02da05cc78b091d02dec1881ad080e00847498887016e11ec2a880210556144c5f880b91d2a492c2e08e851c9a2c5471498ef10221174789451380421afc66a8e8f31de0bca05bd831035a101c01088870d7e3a4c010851317e23a5492585c11d0a393466a8b151d1e14ec10481410c82236c46f882311721f8cb7485830b0e02dc04d972d08b2569474845138a2633547478e910dd60bca289ce851c9a335458a8de71d1e170c0a0853b298e15fc0c885f90a262ae20d6d831035916263fa8beb20cd034e5de8bb701a62ee22afc8290fad11ae32f846a89df197c6e244d98dfa13ba16bcf011dfd09463d1884d04a263520d6c2d72a7606b415dc679172506b615d81ad2a760b5c32486c109b10aee16b81ad2a7616243608bc8835b06b4a9d984b05ae193c2af924b0b821e5c1ec8357057619c429d8ca90b5e17e4b9a85bc85771e1415d45bd8f5e32622afd24b0b821e5c33887d30a7616bc3d785bd06aa32a42fc9735170907a6010855e835b0b5c01081e90d2a06b4360869f8cb22e7a34ac2d70d2a1adc0f48073110e161434f83d919662fdc63c8cac8d3f2cfc5cd8ba116aa1bdc179469583d20b5c01081ac847708ec5ee41e983d20b5c32486c12a7619ae26c8bc88c930084a9d855e83d30b5c010864902be19ac35b888700ce1e143d489970dee24040f483d9064e33aa0f4c1e917b1) (ReplayFast.packedGroup 6 0x11140d5953902ba156c4eb816d08b2162c07c9775008617e40338073085e28642c68d751bba2e446eb82d301823bd403c406780ce160c45e88b90fc6236c05b858d01a633d474440d38c720de429d8b18816f1ebc3d589c3143a41746d74067ac92394c72585951a31011e681924b0b82100c360800706ce221c3cb838107fa0e9412a82670d0219fc0ae85ab0f020e3421183cf07961fe4374855b0af2114cc18817b084210ec373806501b2369c27c85032eca2b24493832f00ce1e142c68acd120224ac486804715ea2bf4576891d1169011e02387851e463c9c5418eb5027e1ab42748a7b0d1a0882033caef0e2a017a01ac037001600d44438151028e0d841d180070f2e0e0436083673062051c09e83fd0d061e9c3c0858b0d7a17040c0817502fe156c23583cd079e03544548dbf0e6a102c94c827503f617cc25b806718f616340698e751cee366c62980c101cd019e1b380670b1a160c4bf88bd116e23d490785092d3a3a72033c7351cea5924685847901a60d5c7814035b0621e5c0058381006e0e9433f87810ab6095413385ab05061e9c34086c1000e100c1b383fd110e067c2338035286605ecaea94c500ca13e4bb28ac900ce1b440dc8e5100bd019e033832f0f0a14fa032c0650aa102ae0dc8063065d019eb2487350c4639d4231930f1e3d00de0058381000e00843cb9831110e019c3d385c1080600dc1fe825f136a005468180ab027a081c0c0817502fe0bf400983cf088a54e42ad8a210f3602dc94d812504ae14b4ba582a70b1a53dc5da80c11dd50496153858d04122c2a05bc8ef11c62c7c19740ab8f2e019c0058403006e340c00a89b50702097c3d383fd0042221c00383a5033e22040bd817928665b14055976503722c52055c8ef11c64bc41974037b06200843cb87a70b82221c1c0800707fa205c055813d02ea0bf44888013079e1114205816b2fde4a64bef82910ab6035443289d72e1617cc25b8e95045e00dcba2875d0dfe1eec49e88b90b06393201bc9570a0214b401b8a31146e160c45c88db256a3a1201bc58d006d02ae3cb83810f4e0ff4c188007074a067c0b28179286602ac05b880308565f349fa40ab87020e943cb8887000e2204b6287a707fa067ca19817902f605940108283306202ac71f877b12ae001c1c083a5033e50cc0b28021016e4abc4019381001a0eec07eceb5162902de0038381074a00841e5936f2a6a0154057c8b1162902ae00388812d8a087c3d385c1323215e419a80550a020eec0ef852d0eb608bc55c912d08164abc4a18eb51645019e00580070d9100de73388f91cd1004e3ba85a4801760c40d6840703d21b04a9d81e90d6e1e5c3d381ad03d2002c247866300260cfcb5e4013835a07a400580b70b821e5c018848f08b20e2c1298663005a007417a8021074e641c0ac801307fe097c3c086bd0356156cbba813709b6010c2fc85e7015613f495692490aae21fc0c280dd063e177ca9c850f006e2a9c0338a9e81570e2c12980ab062a03cc148906080cf019c092807980e62b343ea8aee80cf14ec31c88db11721604b5986370dd616ba021d46d28dd004e2e0879708b203f403c878107fe36fc2ad80af0026019c0218acd0dd608ea021c04317b502be1e783cd0fee54e4bd784830309004e33585c102ca05e40bd84db08b250cc6df80af0026057c092c6eb0249057e2388b9301830abc22a40af89e24e02009cdbf0a76116400986eb2d66160445c88db0c7217e422d94b300be2c5a009c57d159a0c1a005c1e90d6e54ec0d680b703d2221c3cb80af0aa2002c1ff924b1a060574211838d035603040099275030606040518679044e02963ee8f270942017a051d24b0b8215443cb815f00be37e41688b8f0a6e2e7a02fc93502c6434a009c1ad016e07a444380af001603043cb815d071a0ffc21181ab2496170468185510026593c02f80a3014a16f418e8eb4814b0c5c6ec40a38aa2057c5c981b906320cba02fc1e90cfe06b41328797071a108c0d5924b0b82154405b83a7126613dc46a817906fa0b84b27855102be2e4c69882db007237e405280a303d6065c7bb938700bd028e9288513062207b47bb80a3270e3d0a052d073205a06ec883405f99363d0a009c1ad016e07a444380af001603043cb815d071a492c68185510d061df42d2836100261fe40ba805f084202941b682ba81831e5c0ae838d07fe108c0d5924b0fda1a04060927502f6060c24183cf07920b341b8840b052a0a941134295a49617042a8879702be0a5418981631bf208241684163926a551c82440c18fda1e5c1c683ff084606ac92585c105ea058c06083cf079206141b8840b040a24cc304831f061e0b3414a8313972637e43208bc0852b236c43983e1170903063f6924b0b8215443cb8021074e05e401b80573212504c18783bd0fa651a42fc80c105a201cc5c7859b173d03066fc80c1086e092e21991b0818344a42189132806f3c8c01b80c082c7492c2e085510f2e057c6f283d91586597c565415f8fa62a5454b8a99154e2a7c3d786f50b5d0576bef97bd2501002e3cb87a7035a0ffc05b8797006a002c0d681e9110e05742d2868304ca119c3a281850d2a48ea0aec0b70f2e00d400581ad03d2221c057855102c605ec0ae809b04960a54132831306325d0c233836101ba037cbe68dc5093a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3c41a843d0a0e223c24441d3800a32041eb86c516a906e63628c7e820f00140db8073000e074c4f28b6b06ae07a468d81071a4a0054c2584030d6e34546058d1f0f0a1bdc1b594b70dfe1c0429b928128de348468983fd026e080c32f8a43049e0dfa083c00503a6001c5b581b703be347408381b9247e347a0efc403000a074c0db8c0b03be1adc68f41df800a1c1c3c581de83d300140e981b7304a483469287890f26347c20187071816077e14683fd2fa9074e00381b707ae074c5cb9825241a2e843c4879308222e6c2018707051a2cfa0e9c007000a0f5c0db807303a6077c5d0801530962e443c28403167e0dac37f9861250251bca448a4307fa04dc291820306fd077e1eb800703a62e6c0db841125da25144428403167e607c1048405152d074e3c981b90f4d06ee0aa94ac8373173c0b641ad8f261b220cec005084d05b60ce816d1949067600283d31a2d065ec75988909c105b6002800717260f5c68b416b93fa457425984a71eb5049e0e98408818711341fd409f850214f2033cb5907a62dc2005c3fd016e100c35d86b7080a492c1d2877f0efa0e1c033982500164a04b7b946f1272149cc73859f0f31002e92585c1002a1e443948a7f3096173c00580c31791019e1d2877d0efe492c1fe80b708061aec1b38405061e609403392812dee51bc49c83f50a4e639c2cf85b880cf1a6c39887292496060c93a83a5070a0e1c3bf84030d761adc20283fd1062612c0bd809f321a019c40e850080cf27d493a924b0b820e9400a83670f220ff423d84d7003e021c06d942b00ce029450e8a27123a0b5a05bc331016d027e3c886e92496170435b8015030a173c98b883100ce369c39598e880cf027c0338197024e1bec0b58b270cf62f720b5c2090825049e59682091d5d019e1b380c300ce2ad41048c6880cf1bdc033835305ae14ec1eb8d5681871e0c37985af024e09e4061409f86ce05b40ce87830de616bc09380c306aa05ac04f419d86ce067455a8c690a76017a0cec6f700ce0d4c16b904b0a762c8a0b6c367032e05b45f283d71ac5065e60b83d7169d05b637d816d13d62eea0b6c24106a2444a0b5c2412225059639387330d91058e2e4848c82bf1004177415dab6219dc2d98243169904fe20097e8826f037406d8424824b0ec488d40fd83ea07dca3440d981da0362073d4f90676036606d836c81ab2da45bf40d381e20caa060cf8b094e3e3204ac09516860d545e440b7a5020ca4a3740af8f061e145da40abb386206c15b40a381ba4fd204ac3571881024e2e3971f250101e6791805f09523c9a03ac91d154d01ae28584e680cb535ca8587c8808f147c39e40358a564d42010c02d003609c2009c6dd0e7d0016a9d98310026101400283fd0702001c07280e301c2035c04c80930032025c04a8021322600d43ce924b010e2974c8586c108061adc1b687392b7a0f3c0ba83651d6a1b344b44035806a1e840028013080a644c1c0800701ca038c06b80190042221c35d836d0aae021c03586b700324f741978a2c806b001407280e1002606741c0800701c6035cade8ac6802754ecc1880050042004c36386c100c9004e0028021008e019435b800501ca00ac010804700ca125c3cb990b01c6038406b8099012a56f4009924b01b2545c01a95490bfa17d201ac00500560064443847d1ee6035c0728557010e038c1b68093004e0254c898159059e3ad40514013800a011c07280e101ae038cade8019010e00a401a83ff0026260201ac00501ca03843158021008e0194c8580d701c656f44438019010e02640498027012a10ac01a97b3061a17dcaa784073226056403a406593aa0f644c640478d8a00140108a5c806b035c072855701c61ce407095bd0032025c014826900260da4c888991133626844c3897b1e521c3429d91a880270da4134830e80170ecc0334005aa76004c35d80050d6e004a002c0130f42002c1c08007000a05440a38155006a492cc12825f0b7606040ba817f002a0bf465787f705261a7435187d92b6e206c143836d065d00d600584030016001400987a1070200d4657804382ea1e9a01ac0210016001c002815530622f0c0098367028e05442b184050f420e04149936f0d4609743ec86bd0c461e9c469818100ca09ea002c00b080a004c3d08381000e00841fe83a50806087c44080353096492cc12825f0b8200140d5801500860f2c3fc82df26b263a43cd804700aa03f4033cbd715422ed45f287851021011e01083fd07020e943d0804307964d64c74879b24961fe400384031102612cb628015043e101412f81ab304a00141b38a1b066a275c424806b008e37642968063037200dc585822b1659011e0558aa080870e041d2800708062204c2596c5002a0d9c10f83fd0f420084cbc82b9234a1a5c34e86a300aa1e0494095b70af20f043e8861f030a13fc9be82db006f00dc1a89290806f2d241aa8be4806b002c003840306ce0e041d2888107fa101400987a1004260c444387a72d8a091402a804f006a32bc1e587f902ca50ccbe69359085608cc078847506921404035866530e6083c1dd86cd1d6a2caa01ac021080a001c20183fd06ce0a244898179286602ba009c00b080a002c01b84030702001c3cb86c1110e00d492583670b82011c09e818102ea05fcc18814704be084c0cf8013079e) (q (ReplayFast.packedGroup 6 0x12dc20080190d8e140405a939307f6030c1c8805b00a2029c3ab93930dfe1aec08f861b02de0c3c2df8b7b090a2dda08fc7790e7e483427b40a78eae061408f80a6816b014c280809701f2012c1fe80250996180404d9973098e0ffc00c86c70eba4fe40a4939b02ba037408c816b0f8a0fa43c080b509221aec93b8fac82d75b741fd415d81e65fb4636979482931d7436383ff02925e8cbf6414980a614043ae93f90136025c07c804b07fa00942658601080200641fd80c30722016c0a481192fa505263bc85010eba4fe405387a7030a191410b40a7a79e05bc23f816a80a7026c04b80f900960ff401284cb0c020ffc20084f3166605740a480530eba043c58f95e100360642029c3ff08022ccc00c939307f6030c1c880a700a606460b7860b02d71d84a12415d809613cc04b80f907fa00942658601098e00641c483770836106411080a7021e15b43d085ab0d261d720a4c3ff012e03e42008b330096026c1fe80250292043c58f88a7030a2ccc2658601042e1914b83818e82930ffc04b80f908022ccc02584f301360ff401284cb0c02131c00c875d27260fec06180a700a603cc3918185042e1914b838f5902d605b204dc09701f2012c26383ff0d8e03b430c931901361d7435d873e8137025c07c86c700960ff401284cb0c02080c1bb997301da0fec3bc95e3071e1df41ff840100324c6430e81f70402186430885f90a5a13cc278809b03a641f43d387a90b8209d40a48937014253dc2d886f0829306f42df8895061e2dc204dc1492949012e04b80190096026c2a680ed034e09e40ef85f281371aec02588e30a920a0c9c083f107fe025c363804b0a92238c141809b270210043aa875b07da0d2c002829b30ba00742b4806327ba13fa050c209126d026e3bb85ef0f2a5fe2025c0970d8e0ffc20084fd10c20374087875d03521c8404d9669053208c420d879d2e66012c1fd409b87fe025c07c840107fa13f4430810d021e06a43ae8721303650d427c805708b22ccc04d86c703da06440f592190f820fc43c0865503de0284187815d17ae2f8c5af8b4928b21e1c2af415d84d2209447490bf02ba27144024269a8b22f02050ca9d014209a438b83d5000a2b6a134c21915560f4c0028aac83df07bc5518b2904322ada0f7c1ef0142082463582191d5507be5f48b4b16c22f843d58704835313f41ff809701f21004430810f0eba09a434e81a903d717bcaff8772835313f427c8057012e0ffc07c840110c2043c3ae82690d3a07b40d4869924320fc41ef40f9899e25bc1d480f90dca07ac0d3871f03de238c1da4019803255a43534279834e5dc4557426989fa2184110c10f2f8d025e36383ef04d2133c13c997307fe131c04b822104f60cdc753875b07364c64a9787910f2a0d8c315427b899e131ccb9827b0eba13c4b89427ba34e558c3c0879126d908862008269099e09e4cb983ff099609ec07680db0c221874176801d2a5e02cc00e84810a021e94110427b87de09a4267827932e60ffc26584c704f60b9419b83430eba152414082838f225e52140d7f90f2a1e0435d866e84f7025c176801d2a5e09ec3e096b884f703cc471875d021e5a6213cc3fd004909d651b8a2b26522c4a134c3eb07e617d42b4857504d213f427f85490a8e120400e827484d30ffc20083f307d609a40598861003a15242a382758eaa17d43bd87770be63cbc3e595fd01da4e0a134c3f30bea15a43bb83ef05b909961e1835e84bb197c3bf8779070e3dfa07dc38706b203ea129c7850f0e3212127c00716e1092630d9468848b4c6409442338c0e231a115c40306cd08766b88d6b0e0235ba0e8c23317d502d6925842d2c4207d40c6403ba49600ecbd185c7317a0d1421686a3003a16dc04382448077094c12798892496092401d839507fa03548aa97d1080644ac0e884051f1e2a3c12e8b3302fa0a5c1d2906d01da50aa01dc24904a6093cc44924b20fa08748d091b322aa5f44047832304be0c7c1ff87a7295e1ddc3c9833105360a748f0801d005a00c40f380dd01da03c4119816f093e2fac8e984070eba145493a81ab016a13cc7c791010a9208ac01d8101288e0ac210ec24f2496035410e824904a6093cc44840107fe097c00e8ffd01661e9c06e87930539097e59d83d31679087691f829a83a300ec8d0821d23665f440e8960684bb08c41d2817d2255093e129824f056a0acc124914e84a748fcb36424f849e48fc14d829d003a0374043424f9f060abc7af8249a47e599a122c005166d090e0028d3307a60f5c6628007176508ee2d4989484671c1c3818be8845f14ac3e397dc845720b431142278dba486a110d24b0a3a491cbfc97b10d8e0804427420b9066082a10dc7830de624aa109c79128de4fb43e5420f9f0e203a103c3d316ad07b62fa95ff0b3107ae0d48690832f1e440cb86c883d313c4914848b0aa24ed423d988f2ba652fa0dcc68108f503067b381b90181077e28e87f082771dec3be813a83a71e0c15541b9896612ac8e841079ede3e3479d937b1e8501ee2ec8622809306dc083807b009102e6383878d241e23c4b4e83ad0aa901ee3c3800507a60f645b586c50d7e005468e8d1f00f63492024c00519020f5c5aa81b908221e340e98cab0de61afc656870725da195c979859d051e42fc146893f01720124479821b0492) (ReplayFast.packedGroup 6 0x5ac03883fd2d0a06049c79275080608fc1d2942b00be07d453f80af1786118462782430faa2a6a0fac2a5146e2c243c2846116461e6c994405f896a1f7444d8a3711ce017c58590bf1619017ea538b1480331b0400787552502492c2ea85cf28de080c40d840527e2010400386bb012653643ad816b0f6a006402f8b7101d22cd42b9845d1a69017e1eb82f700be10dc8b681d987624272074c0e91ef60ab48b640e98552141200cc00f0eaa51bc92592810406173c40d840527e2061436085d50082001c35d809329b21d6c0b58019042652c419083a3061e2dc40748199086e2d8c1d88f47094a44720ccc12507623ccc252909e824b36d47b240e980be10dc7bd916d213a03a4879405f824a2d8a020c007255a0ff423d93750d6267644d48184801f001c35d816b2496010400794d9000a024c36087910f6a173c02f819903b20804112817502de006c1c383a508061cda0ecc039000a1d046f08d3116e218bc6ec8f9f1e861d5c9e48fa910261454199868b05b1066602f924b0b9e001c35d816b0082003ca6c80050126536c0fe8de116e237643ab92810676429a02fd8252496173c2ea80070d7605ac020800f000a024c3c8817b030606041fe81f5070e017c202943e80bf492c0c08007030649d40ec805f02d6010435d800502f617542e780930d8214040cc41f5800e49d436083a5080a100c9ef804f0a021cdc14385e900be066656b81f72b1d041e8be91692126066486d400f800a0ff4c25879102d61aec020946f0eae001c0499469056e03f40fd86c12496173c68181071bb2060493a805f001e14040fa81f78d522c22083c6bb1a0651bc3ab80410d8205ac00381f5065e0bdc93a850080831b043c8804128d20ff400282b701fa07fc083830b2eb211ea083c0070d760014049804128de1d5ca3486c124961e442ea85cf080a041cc9583fd026d041e002810707fa0a8c0c24107800a001c248817f249e379408381f707622dc20fbd11f086e45ca083d089086e4282020c005304a1b0492585d50b9e4dd4202807f008205e40ba94248083492c36098250baa173c23d840500fe137c9ba80070d760014049827504d200141fe943f00821d5c940820329f1010600386bb249600142e78b7101261b043ae95410e4a05941178221020e07dc0bf812106fa03d402041079f4210c489440418b7e041c68887e70fe6010421883ad22e501068128041236101fe23d8007325601fc1fe82870d62120213ac0071bca09a62018d7e83eb00143c8946928de1d5c8dd8437227a07d460041ad835a4832132c02d004e11b49ba41bd8f064e5a0dbc53b0de656a4ad340258ba252fc2b480250ba505b61ab88b481ff3da407f816c82ab0824549412181fa085a07dc07d03762d9203ec07d07fa2e2a03ec07d02a2051c0aa8bbb036e06f45ee85c30f0a04f40028b7d06f610343d783dd080a2a9c4cd839f08060e8c5a784d927b62eb45f782651a721a945f286831be2116411c8587059a048203ec07d17761754a56407d88062d3c0028b7d06f610343d783dd080a2a9c0de8bdd036e266c3c284d927b62eb45f78f9904ca2f9407d83a500fa53145e984b70326514c93e989084cb101455381bd17ba06dc5a784d9175a170c3c2820908c2124cabf8acd0b9a17e42ad948717a509460028cba847f00641e8423b800a41f2118d80f04a10896100823a844310cc48141ef8f0a11920f6c0310d5d07ae37b947483bf1bac686405d80ba359a0dec5cb179106ee00296d4835308440d3d53b0bae60c4329864d08a248b4427801b040205ba0d0d53b02d90646024816b8d8200520b1c1932186528a0aec3ff0095052632b86f30e0e24f449f894111ce23cc3f18bfd0d1e12843a5411f8f1e1c1c208828c81f354ec66940c38ab20444ad240b58d8e02845ae40a7814200145ba83d316b9028600283d707b2322a04dc7ad0f6621ec3b297fb294617fc3b882251c8a125204bc6f705ad01e65f581d11231012e0258c9d000a01e2025c007170e0014025407987a63422029c5d50375012e1eb8d08804b0734a4b4023afd61c7200cc01907fe0ff436386c104d5006636083fd012e03e4363804b0996009430099730032008c1c483770786105c13b826480470094cb980230ef21e4c2e383fa80471aecc2e40198136025c07c804b07fa009426584c707fe100400c86c700a62a44011861b0c1e1e44bca80f33096238c35d98830142180400a80a700f2043408c88ef061e11640b18bc2814f49d403f848111dd01e612b84f5135201e2011c3ff012e03e4363805307fa012c01284cb0c020014200809b0bf2131c00c80a70d7602d40619707023e1744329802302320f8a011c5d108da48343ba8022823f047c5fa8b70823f1ea4b0f83d707a624f440290cd16ad030e05387a9152217e4315893701421e5495280c32d5216c2061c1d30de22fd4abf8b7716a62dbc0d08b3c816b029c3d48a910bf214b42a497f9126e0284952863d03a62364945920f2c3e1bc2053c63317ce31d411f8cf880a70014029809b012e03e402583fd004a132c30099730bf2131c1ff84010032029c2a488e327e21d543ad834b07d2107431587950f02195435d92a50cde49dc0e9801d02b206f451b8a2b12563d5c9078adb2c3e2cba053c0530136025c07c804b07fa00942658601098e))) (q (ReplayFast.packedGroup 6 0x3c003840500ae07d42e785c10f22014c04f80af076602fc3d5805f08b20bf423d89a907061ac42d780aa80bf001c9258057080a065c05f87ab001e0ecc3c88053015e030c0ba80150d9200cc05b85cf00be1a6c92e93cd0a4e4a040ca941d04060e0cc6e86248187003c00386c90066015c10280f50015017e003924b00ae101404f80b703ea17043c8800f1bc2230c02f84030b5e00e2019c3fd006502fe552820917b5017e092819903b101061218583117a1f8c02087508067017c0a38151249605d42e7946f057a51a405b840500ae17043c88053001e001c15b80e7026e0384ce181fb017e100c1d181a102ca112c17e941300661adc430965520c102fe003877f070a0e8418781a1013e378422c84bb0bee20bc055c243009639ec54f8bcd116e064c0a7409f82aa2dd202fd46900ae08143c883fd125a061202bc405001e01240fa924b0b9e17043c88053001e001c00280b700ae017c04f83fd00de05440bf814701fa17e405f86ff057a14ac12b85570aa2230cac280ab01ba030c2018f250d620bbc01b803308d2418205fc00500ae017c04f83fd249601bc0bf80fd016e0d740a885cf0f22014c00780072502084c09b80d30406038c078924708d2006412b86b100ca37e435b82f72279027e1d1924b0b9e1e4405f86b700ca19fc133825500be015c002800f000e0ff407482a3013d03a61fe924b0b9e003c3c8818504ae03f4a12953d01560e1c2d540bf80be015c1d180be806f00dc11e824301d200e2069c1370406491c21280d304ad03f692585cf001e1e44a3782b7057a670c12b40bf801e001c36480050f220ff407e818501ea02fa07ec005001e001c27b82a303ee027a07ac007030a1fa4a12409f9266138c16d84311bed017e02b924b000a02dc0fa85cf00a6003c0038183030205ec02f83fd00de48ec9c7804f01ae037406d80df026e084c00c82bd00fe100c93a9505043e06ac29c80a5144e041c89e912905520bda03fd24b0b9e084c15e800f0f221adc33f809f03da1d3a037c00f000e0e94005877d0d061b2202bc0052496173c3c88053001e001c02b8181325601441fe80dd01b60adc03f86b70d02100c3a783a5070a097202bc007001e08ac9258005016e07d42e7800700ae14ec037830f178101be3c880530d020e7451e4057800e003c3c880532496173c0fa8005016e015c03799c308060ff402e82b7061e491c06e82130dfe2d0c0b583551dda0daa037cf512252447c1aa8007072a01bc88a808188060172037c6072c0d015e9258005016e07d42e0879100a6003c003818301fa05e40bf893309c6048446a991309ee0df41fe8057056e1bfc04084df00de06e4121804b08060c3c3c287af06d62d1a040c5f90dfe0ff49258005026e03d422c80b703ea1704040853b0c7e0a2c18288dd11be22743f184b50e96344437b87e501ee202c00090252bb23f3a040c79100a6003c00387c7122202dc0cf840300ba002c1d280810d91067e0dc830f174d015e92583fd0f22014c109819f0d6e015a0fbc69b042507d600281f4833f001c0bc817f033e52620fac00f2496173c6a3800707ae03ea0cbc00f000e492c36485cf0e52065a0b5c78515e63baa02fc3fd00bd03a623080e882cb0d9c16d8dd91bc203ec1aa8b3c82a708ac18740b7800e0ff405b41319bb2012202fc00f000e5914073833d250101061ab835118dd00e61aa8b4680331e44306400f8f22001c0b5924b0d761b04007852d0032060c93a8041012600e402793df0baa173cc12818101b6017c68183fd056e100c20289070e6e4864052815307ae059201cd24b0032001c3c886bb0082024c93a8183001e14b436085c102d60ff401c95410baa173cc1284050302340c1d2877f070e1d7439281f5026201fc23d85f12b8104c600392750a5a1404052813102c907d6a1f83f528d1059654c8533153d04c620183a5070e1dfc1fe800724ea14b409884d7003e021c06d942b014a0f5c0a9cad30a662b62098d29b321a0cb46d380a503ee2c240988acc81270e040bd83ce8083492c003809305720604a4c4019880a1b0435d8791000e01040a980930031054e443805680330ff401c984b001e14b4aa086c10082116400c800700be0c3c5da85c9177101061fe80190082001401c800f0a5a05ac00386bb000a024c6ec924b0baa2dbc19781791bc1010635d924b0f22010200cd24b0d761e4400c80418b9e019200cc57b0d821aec3c8800700320ff402b803900be024c18798250081017e360800704d1015e1c082fd147a5262020c6c100320ff4007852d249605ac0038005007255043ae872502ca173c002857b26ea11ec22c8007049e0104a34805f0c42100c358816f05de12045708057095201c402e82fe80e3001c5a1405fa8d217e492585c1000e054c75b92510b02080445c822111b63e8431d840d009501063c8857b000a4dd415199d9045a061201cc75725020cec1094019801e14b435d924b02d6001c00280930072173c00c824f1bc20eb40bc8df707fa22441974019a496173c00386bb001e14b40b5800501261b046ec85410eae4a042018007043e67641d186aa801f001492585cf001e1d5494086c1000e010400c817533b21c24016801b04dd0106360800f0eaa4a0492585d50b9e51bc101881b080a4fc402080070d76024c32185f90b82) (q (ReplayFast.packedGroup 6 0x224057875d2ffa1b1c98d92791fa102be05b94c914c9022629b8089135626f479785fb13610226045808f03d6214c90780af159e1344a6484d30cb61782022c08d0116023c0744009811a023c0fc90ed008a0224065800921d103a653c804b136629dca51947303d500260448a430002101c00480ac819713cc28c870f09a900260fc808d011e0022056c08d0116023c53c804b136629cca51887710ae0c2420280f88113023c04690ef0002022453c8a750e061c3453b86bb14bd0226046808f03f2101c006800921d10116046808f21da149437f81f90002101c046808f03aa431c007863521d2004627981110aa5003e046808b011e29e402589b32d0e528c3c5887714be215c35d81eb14ed002631a81d5218d000620381b5017a032c0638089011a023c3da800b0f2203a4abb8001001251a4a378415001e07e48768005026e1a2400890c7008a003426e90e90bb218d430288d7041501160fc808d011e1c6ca5c816721d2437c31a89b306aa29da007c6dd0edd002600080e92aee101c3c8808d011e0114004928121c202b4002800e815b023c04690e103f2083436c81d502ce02b486340a98dee5182007c00b0d12023404781f90112003c31096eb03aa02a486380f3067a02b621a90de801f5db41c9925a8013000420380e9008a07e4abb8791001602241018009001e186cacf95d724b602a421c8392801f02340478001080e03a402281f90012003487487c721de080c2058ee52aee1e4400580890c4a02b4c3980a901e6003c19d842121be1d1c4dc8a8713b60dcc9ed8a0a815b1f443c08005011e023487783930652435432d8a5f31061a2c872400981d2101c00080450f8e023c04690ef0f220024371808d011e19943368a5f3106439434590d5000a1efa004c04503f255dc0da8009018e0224046808f0c3657b487181d50dc61354863866d015a13cc35281d721d204ec82081450b4243aa022d5770f22023404591a50ede1b7c36e92810406627c1bf89250bce02a43128fd51fce169cb90960d1fbd00060748791080e00043b786dd28de4a04111989e800303a40e795770016101c0da80090116023c07a85eb020a07f4af281b3020653bc43597271f9600b400d812b0cbe09c400081cb1ff63fb4091880d100e011207ad46928d607ec002842481d3101c07481cf01ea101c3c8808d0122023c873876f0682218c048808d011e439c20380f5111208dc3c8876f01d21c6c0ea816721a210dc87a40f5880e03a43c8808d0122023c94080f521ce43fc3b791a7041a07540b390d1086a43d207ac407039e03a63c880910116023c80589270ede03a4a3492812bca469c52c40e981160244047900b124e0014a6a40e78f6e283c072c40d01c700144fd40e1811640a452a8a690bf6294206bca810daa2a22069ca8d081e282a061ca69081e280205fc08d0122023c535804b04865beca5140b7811a02440478a8d141629bc42194a2815f02340478871015e29c4a518a02815f21c493d808d0122023ca4085e507ce283a036c40700d9026680290390d1640c204bd70f2e224aa2036c4050bae02644e389a30802270405789c9016e276c04b806d139502de1089492815f022c05b89d3015e276c35d8a5f0cae08643638970815f1bf4045808f015d02de37e808b011e1b044ed80af8a6a07ac1aa88550ea502ae42e8a5e813310042e589ad1402022c047967b10ee215c18481eb07b20262052c9a5013f1e349434099813206a43628a7c81331b04363898a812f1ebc3c2808b011e07ac37b9216812702340489453148901feaaf86d280eb00144f0406f800a2542032ccc9000e2eda02fcb6f0d7e34da02bc0991141014632b8160809f037498f40418dea1be46b140398cfe59aa01bc265311d00d61d783b123a6110c8c740198936127401882e6802b32340a08ada801f139407987cb06761d72005d82508061e449258019030200d41fe800f000e005400583a500de1b241c2992b00a2037406d825d0e9d00569258007001e0d9c3c88019030200d41fe9275080a015c10281f50b9e014c91d938f009e017406b80dd01b6037c09b8213056e189415e807f002a087c0d58539014a289c48e824a806b024c15c94988033001400c40338d364f34a37401980ae08143c88033003200d41c38147030a0e9411293c6806b00d407880ef214e5dda01ad24b0b9e1e4400c86b700ca00cc05b8057040a003c00381a1006e100c01a83fd00de15140ba816533861d649234035800e100c1b38035065d00de003924b00ae101401b809f006602dc2e7800f07fa00e4ce188c3248e05bc02f403980321a04003924b00ae101401b81a10b9e02dc0fa800f072a010420180390a762f0201cc03922e63e0404b8233229900e601c820900e9017e09b82208083001c1154037a496173c3c880190d6e019401980b7001e001c01b868102a500de003840306ce0c3c09880358aa2670c923811103c618942868358803300cc2fc924b016e07d42e785c10f22014c00780070d920054061813d02a2051c02f8019006a02ac29688c308060c3c19a855b032a1bfc01b828b008102ae003822b1bb20c3c1d0832a806b03942b180348033017c061800f000e492c3648033016e10142e7879100a60bf423d89a90efa0e0c1d080350d620c3c06c801880bf030c9258197002a) (ReplayFast.packedGroup 6 0x59ec1f2840b01c6002c12489ce8023293c00589ca80070024001400d929a001c4a4800507ae2542004c00107fe54ec4ae808d011e516c410887129462802001c3ff0006012c2e58a00800700243d48001011a022c04794a310f221c4414800d00221e1c001896128e2217c1218a3b0baa174a001c08d011e528c43d89452f56297c000800307b21afc4a440038f0e023404794a310f6251443c882910e21ea404594710046001442f80028047009417d983113d10046046808f294621ec4a297ab14be21c400885cb0806273a008c7a90d6e086c539400d90f220a443a88e9001a008c00884030169004643a88e90806069400886bb138e02ac4e440238806276a006c00d14ee60c41e989f8801b000400689610d8206944b186bb12aa02ac4ac400d811a022ca3886c107b200343638984801b00040d285d70d8e10a44be40098012003454384030b660f643638994801b0ffc0068023011a023ca5184031381008e00683ff0122023cb3d80230daa2812011c3ff00120034b3d8a0b0d860f644ba400d80120244047887711fa515436b8a5f08060034008c9db0d82274a006c00d0d7629f2006c6b90d7606ea004c3ff000202440478009001a259c03f800e801b0234048808f28b6209c41088fd10e21b4ca518a0680130ffc0068008801f0004046808f2946254a006c091011e1b4c47e894111fe21ec04694a32e2e012cc1889e0801329d42e58a60800301b4000400387a6279a000c401000a000c000808d0122022c213800d141e27842088008801b00040018427011a0244045800d13f61034004400d8002000c213808d0122022c2078009a1fe073c8114003880a001400480030bf20234047800d1382027c4df400d880e000c2fc8009000a0034046808b011e0f4c1ec801113c225cc1f2887710ae1b1c0f589f8801b023404780a5134d0026000800513f60f4c20289de8007023c00680090006022c0e7900e801b0004203808d011e003452f800f004601144d989a70bf6528c4d88877115623f403b86bb137101de048808f28ba1b4c4d584cf136d01162038001001a297c00780230122022c0478045009617ec50186bb141607ac4298859241e23dc456868728ba281c26789fe808b003c0068a5f00120004203808d011e0f9443b88fd00ee01149728a7528aa1ad45394077800200240068a5f001e000c045808f000a1aec2139007039252e48908635233d008e046808b011e26f450783e510ee215c0f586bb1519003e00480030046003a006d53b0019008e20880050023103c4f0400f8002022c04781cf001e06740739006801f283c045808f202220040729006801b00040068a69011a023c3c596871401003634298830012000c000800d0392003c073808f224200448cf86350159003e000819c801b022c047887d0d163ffc073930d200d00260018001080e022c8d282272e1a002404b85ed0c2e1e543cb87933106297c0e78099001a003c801868b2041003e3db8a0f081a27ea006cf692055002600181cf080e000411386df00120034007804500065c340459029207240cc069853b0a6e1d1c80d97f1066e0d9c79f801d0d7e58a48cc80771429003e8d2808b0d765ff405b8a5f05d602640188f54801b002436f8407044e4694001808b0a32004400686bb14be52f404c400d880e02ba004c40700060004004800d001e008cce196290dbe5c3411385511e5e53bc3c0879501860382011c5190dbe0004b868407044e469404586bb14be1d6c31480892c52008c051855325f20bac1fc8117005a1e543cb87a5039a05bc0c340238d76297c000808b1e5e53bc0e580230f021a2c3ca80c3204102268d281f100461a2c8109015086a3fd2011d0011fd610d4801400f8dbe000c2038227001e5ff43ae82eb0d8e00b411a8023263249e49549629159e0734a9784c30f2e1e940b78188801f003400486df080e000c000808d011e003cbf883671e7e08d400396290f021e543c98a6514be1c1c4de8a0f0152277a007c40700020114b86808b001e022431a80cb0e8e072c7f740cb8b9e2992044c08b001e18c480c90270e8e034a007c08b202e40943db80d306aa26f2006c1cf0005002600181cf000600342038001001e089c0458009206a18c42e790368013000c0458407044e002428c86df044e0224057c5570aa2670c06e8f2f2331022604580ae801b022c2038001001e089c0e78edf1dba003429681cb1ff2022453280af8eb610dc80e40898cce26b2006c227011640d431a800983963fe2001c4070012089c2038009234a0004046808b0112057c09f82f101ba03c401882372a3a196c52f9883015e035c00180cb0d1600347ea40d784e602340619104819709ccbfa91a5011a000c34590db21ae43643a387b70eba2a32001c2f1046e09cc04680910116023c7ef90fd00061edc34180d6815f443c86e868b221502260048001080e023404586df01123f9488780ad0022443405b816721f21d1c05740898012101c8d2808901960cdc08e93ea8197023404580cb00223f6421b8fd08023146400840cb811a022c42586bb03aa297ca5e8fd51fce1a2c7ef408980121b7c203808d011602247f180b702ce43dc21b81d521a502de3ae97fd0d8e4c6a056c001080e02b2044c0090dbe101c8d28001011202b602286c101590226046808b0c6a)))) (q (q (ReplayFast.packedGroup 6 0x27c2e18025177e172c5e6409f80a6028a03ec053000e02840d0800b001a1ea4003807d004a27ac37d8403168901f603e8007013d01f6201807c8147001c050c025176101f600286c1001600340038025168a01f45b986f700a62ec43c283c50d6e2f4204fc025179d02760128b5a813719b4016801d03ce0ba42044099822e190c9234097822e147cac14093895a0682048c4ab0341023e25881a0811b12cc0d0408b895e0682044c4a90341020e23081a081031d144d4407f8232085a03ac0750e1a1c0476440779d7e2af4760407585863b12024c04901f1004623085c30022066a039c7cd0a561f2a036c09d086210cc893401386865adc009406180da001c0308cd680db00945e24061800a0f4c6a1400180020182028c65d26e90126024965f1869012e00589f6804b0f5c01280490d820094002806d00921aec68f80730a5e0144c8e4025800a012c01283d90b96321a025c0250b96001490687931a860a84012804b0f6a01d4906879300a6175c2e5800500fe121c697878500ee0ff42138d0701fe0304040830f08061d6c1b3407f854200940258075241a1e4c02985d70b960014697878500ee1ed400283fd05c6109c6838f8b055a45ea03bc00531120cc414d83fd003a00b42018d07142e303ca988d4480eb48343bc81a7103e05f41d2404b804a0014025800b0b963522025c00500960f6464a404bb04a009600283d9004a01d40258c9480eb0014012800b2a763522012d53b00ea009400286c11a8d01d60368025000a01bc00286bb2a76350ca9d80051a82100c3d48051181d01bea9d8d4680db0f64002953b190d009600283d900de001401285c100ea170c0364075804a170400294af1a5d00963a0807700160f6400280250aa201d41218d3d1a4e14ec3d483570dea34bc2e78f17296d01d63a083d9004a1544150800500ea34a429d835708060d9c0b982d680eb001422e953b1a7e1bd403a816c80ef0f6400280a1190a170c0128c8302da1bd422e807583de2432037d53b00e901b6a578d3e804b54ec037806d000a009403ac053190d009600280251aba355c1628242804b00146a08005004a34ba037c00500de11cc0668c8680df54ec03686b7000a321c6978d491a86100c3c287a90e0e0dac607406d800a012e005924b0b9e321a022c5fb1a7d009629d85c30285003e006800b001e3394011c0052ef5004623087670f62020a007c011001a002c0118011004a0034c12800f001a641423086f303361ebc075815c804b00340058025008a2fec1aa800d0016003c0db982501f101160068025008a00146084045801e00341aa81b7000a0f4cc128d4a804b002c011c25119850046c25800c801f0644006c0051aaa00341eb8bd4801b001c67380052e01002627898268007492c00585cf00060f4c1eb8b588007001400183d916e1000e0058c868003000c0008009000a2692004c001000600244d1800707ae25b2004c003000200141e989a480030004046808b011e0024003800d001e07ac42c885b1052245ca2d80f928e2090c35f984b14be29e438386ca801f0024003800f0d8e276a007c00507a6003c004400d80120034008808b011e07ac42d89173062609435f8a5f0d961c1c011401187a660c4007c6c713f100360028009000e26fc00398250d7e1b1c4ef8a5f023e276a004c001001200341028209034e2612006c001011a022c0e08009011e00144b9882110e248144ba83d307fa25c2004c0050116023c0048241001e00340f583d713e61b044fc400f800a0004102820907ae069c4f8400986a2022c0478303001a0f64004400d80022164414808d01160702004c00500120f5c4df4009800a003404583d713f21b0435d800913e50036005800106a2022c047830310b220a4a2d8853241e00141eb843313f627c4b4e920d0f26297a004ca5f0cae0862000c001001a000402240038012612c007800900161ed40018001011a0244045802513a2253407c80110aba082425c4025800a009400780032a7601b4025807480db29241218093118a516a025c08d0122022cb5d402580060004046809112be256ca2988cf10f659ec036400fb04a00260018001011a0244045800914e225ac0078a4f28a6233c41594710049003e00492a514d100260048003001e012c0378243000a27c41e9805301f101be535808d0122022c2bd9453017e233c415947107fa03e2025c06f001e0234048808b011e01dc03f804b2946058c43c855b1052070c09e98210b96291203fc0770122023c2ae8163009501de36280031306000c20183d913a101be001806f08062744c18807587a627ba037c06f00ea54ec52d407585ea02f406280c7019202343c186f90136012a037c08d011e01bc467887b2946012a037c08d0122023ca2985e30bf2100ca9d804b139e291451c8a5b28c21744379977314c9012e1ff953b1401003e02588cd001d012e001800112be0234048945312b64a944ae400f90f20ffc00740098806002402589de80470f4c4fd40038006008c0718023000601bc4ef800707ae267a011c06f0046002c1ff89c080df0f4c01183ff00e901b61ff895280470004001802312d6002c4a6804587a601ba011c00300460114012804b87a6038a022c00b07ee03e41e9800513e1009620189de8047000c046808b011e516cc32882110e2) (q (ReplayFast.packedGroup 6 0x534000829d00ba44bc08386a32261000684180ed01e20c840a78339068e52c489b91232272079486581010a2e09fc0009131007a4f648974011800e00fc06681670012002c2e080e900d20374076814f0672101410b91df224606340088403012901a6003923f053900fe066807102ce420c0128009001610141fe88d52f6242ac0ae803f02fe071c3d38777001900fe026807102ce40ec8418009080a13dc003840324f2426c1fe8ee3211e00941ca8f3525ea2dc403f87e524e24b8c42390991f9a0c9401f933505f201a437780f680e30024003802502ce033420280a107fa100c5b88dbb07623e840bf84f724f201fc4ee927125c6459c80182f900e103a6003802500122f02066c2050012001c012804d030a0534063cbc1000e20ba050c007001200940298baf02062f0202ec2970d6e645a004c167000a00242e5800b0bae48343c983fd009a109c02e868105c6023e05080c71f16023c8e940c7820a041c7c740a1a3963e2404891c480bb172c026920d0f26175c002800b07fa109c01280530012001c0d680c70806152402e80a0818f11ec17b91cb1f12024404691c5316a472203cc00b000e031403c8bec801301342e5840500fe033402985d7241a054410a879305c6100c00486470146031c3608481027611ea063c0050016001c01280fb00c22d0c5b8811f179500262eb84030b9648343c982e30eee0ff403f80cd038e014c002800b084e0134003864b01d2003400480f50d8201f41b38095018d03d623d8549035903a621380fe808754ec20283fd00fe051c074804d000a002c213807b02ce00940ae91031f22455c0b28043236a581c3f2880b225a05c430190aa808701fc0a3840500a6001c002800b07fa109c07a80430f2659b42018245212d010e7058043212d05760058007072e2f0207ac007000a002c1fe8427004a03a43bd80f508a611242018683163e13fc17b90fb239a176c8e3407f880a01341fe80050016001c1d284030efe1de41c3953b241a05ac0b6807f00fa057203fd31900fe3eb20aec403000e00945a1800b00f60e943bc87a70b8200141fe8427000e14a40ae8bcb0bf6455c8da8301086e3c2cabf416d81ca003429197b12fa505aea19985f030905760038bc081a7670c2718fac809b001c0698011022e4f7c043804d074a1de4906883081a71014029800724ea001400583fd084e034c9ef80873256013420183a50ef21df428087a70d06060c0ae9925263201f401282f70295057600380d327be021c02683a50ef21e9c0c192752a760ff4002800b02d5034ea9d81130016001c06981a7107d034e0698113000e1944079800500160ff4213800702b903ce0128bc081a7044c00380db07fa1e940c0816d074a100c0b980f30356034c9e3821e82e7002c0c08005000e044c93a83fd02d7109c0b5416d83020014003927500160ff4213942b02d7059c7ed80251539059e1fe80050016001c03e4165804a00141274163884e01847b491df01533a1469f8e8d01523a2a039c2b700e64e74b08416180da04148954141884e05020afd24b02bb01f48ef40238df2008a0aac08923b5054e07181228047008c1a7414f81da4a5a09fd8ed027d0526081809e817f17e42fd80be80e75844039807a828b038c27c4143ab9a163a0a0c07d23be029a09fc64d0cea03f209ec6150a46153a09dc861003e111cc9c4137af462b742ab413187a633ca095c0c10b21049628e96108247030405e40e181c6039a06bc72d01c2035cb3241218942068208ec4a70341041e25281a0820b128c0d041038b86068207ec5d90c5903d62ec857881e717640d740e98bb206c2006c5f10019039e2f9800c81cb17d400640e3899e0032070c4d10019035e30f800c81a715dc00640d18ade0032066c007034d002622380088077001401d40cb8006083a064c6f3048d01e63428078818b1ed40e840ad800a3242034c7af0b59019e29d81a080234ab4002875b245a01340338597255a001406286bb0eb6019c36080110a920094034953b00c101a636080ad00d254ec5e14069800652bc5e58ba50f5201a2056d53b175d004601281a12a762d0c5d78bc317821bec0084067830617542e7802503421b04001806707fa109c06a8baf015a2f0a063d1af21e2176c8da40c5880654ec061c00500cf009403340778016623424040038d8e000a03ac07500ed03062b4800c80af015ca4440bf878e003205ec5ef001902deb1a800c816b33e40038be6815f11740d040ad88c2052a055c5330341029634b86a10f01028e06881a08143068417180d0813f27ac0d0409d869a068203ec02501a9008e22f81a0801f14d40d0400d80fa02840d086c7000a00340078c88801b02740509825001a1b1c9068793000a027c01183d305e6353a050c025000a01f4051409f80fa001401280a1013e1b14051cb5b07a62dca050c6f3014201f4012884519c90286012800507a60284011409f800a01f4b608cde801f339436286bf19be3384007814925d9027604f807d01461b1c04e40a3800a027c01283d301431b1c5b9409f814602841e9809e8147028403e80a519ca028c36286bf19be3384054c7831ef9028e03e80a2814b0f4c05040a3801e1b1466f40a1800a352c0128b731aa61b146a6800f0d7e06840ed8d4e80af079c02b409f813a01f60d0800700fa) (ReplayFast.packedGroup 6 0x1066b4834f1ac5007e02986c5000a4a9435f803b0baa1b1c01e800100de010403c8031003e15ac2e2858f08b2219c045878700f651dc09180bf008a2054370407b8f5200142fc854f0f7a396c218854b016901e602986c50baa01e49068777103101e62ea800500a61b1404886bf012a4a9401e807b008a01e2048c0c1028604aa03cc05323f247cc04881051f4e06fc8f6406f80a6175435f80050d8e4a9401e846d00de026c05f807900f6011478d8d470192018205fc0530d7e001436392a50f5200f439a80611a8e1c1c1938f1d1201026e2ea846d00a61b1495286bf00761b1c3d4800500020b5490694770eee17e42c7845901161e1c72d87bd0dfe152c218809b016b52dc6b6406f80a61b142ea86bf0d8e4a9401e80050ebe01e40379477116604f407e406f805a014c36285d50d7e001404a86c7254a00f4000807b008a01bc83d91f923e6063c08282c701160e648b1407981c6153c0a9406f80a61b1400286c70ebe175435f8095254a00f403d804523f247cc0488fa705820b1c0be883d02c5014e000801b00f24a94061401baa76006c012800107a62d6400d83d300021b1c0298cdb000a1b1c00086c500360f4c0298cf7010600f4037878d08221afc3ca85cb0b9e03e408189430b4647648f585f901a22b7431385b480a71b1400d83d30d8e0004037878d08221afc0ef85b3016a172c07c81031286014c05f8cf30cd2167205ac6c500360f4c000806f08221afc0308cd501060962037c6bf007a006c1e9802500de1b1405a406f800200f4363801b07a6340467e808317fa1cbc4738c9f121a481c1ff8c06803701bc01e8005019a006c6a4878501921afc03040c9838a1bcc3628d40803701bc3c2803d000a00042e586bf0b9e1b1400d80a11aca040c3798f190a21006e3a08785000a1ea43fe80d71aae03246b081030036071405f804081af1ea404186f3097a05246ac40cd8e821e140128005000208ec5b887a90b96029c0288b7b02061ea401280050a221bcc37a8b7716da1adc05f857f16f101be012800500de54ec5b8406f8d8e0014037403d800a0004001953b007a031e66d83d31a8d00f6000984b2a76492c2e080c7000a5d8c0128005019a0f4c5b886bf0d8a01846a0803d01061bcc1cc81e0819b00945ac86bf0d8a018466a865701061bcc075861280f30094002807880cb00940028064819300140988d5e818f609400280bb81f202e61e98d3e816708742a58d4480eb01d40418e74815b000411d40a1800202b407c4095a54a5e7c227408f8f524a942e082310d7e335403087830de604e2045cc8d192612f4647407f990e32dc66d806108221bd42ce4041808204246954079840e2dba032cd3707a60192038c0710d821b1c5da40719cd61b1407d40238f520f4c69b80231a4d01a600280010b965d8a031c001000a5e6a02fc7a9000a00940318d3b043606f4379920f121a05a402f4063804a1ea41e98ccd16ae1afc10d80b9199101760028055800254ecbb1405381060322028c7fd01f5012e3ee8f27020e3c8a021c7bf0595003e06b800e807b020c428403b8f16018200dc0670afd00462fd8b12801f3aa42a8400d801a3e6c7d381211f450036006808b0112479a006d1ed020e47ca005c067001e2e9a000c0052a76012c0004009804a2f1a000c00d0002536c0128167009a004400d80ef03e61274047817500fe0024202803d00aa0c740314009801a006c077849d002201340b380091f12472404491c48013002c006804d02ce006c077849d000e0004008808f02ea01fc13181f3040203b402994db004a002401d930b080a00f2005c04d02ce003400d80ef093a001c0008011011e05d403f81f3040203b402994db07fa0094004800b26325414028803b0d8213bc07d873d00f2017408391d68077127400386c900760bda00dc011009a003400094db07fa00940b380090016001c0b78129312a00b400d802f00fe126c201840504da023c3608179007a02ec059806301ba037c41f8ecb09f249c4bd6867f0dc500f60b380071fb62a72008c053000200440b7812926ea1a0403f4011801a5e7c00380530002536c0128167001203b406d80ef04020044360847b007a432401d403d80a611ec004800709e2100c0738d7f008500ee026800b0eba1cfc070815d1f2205548ea4011800207cc07780ed001a00940b380090016001c07d99c301b21cf47988405018d003600880530002536c01281670012002c00386850d76013401d80ef040207ccce180d9007a1adc02893d908f600340ae91811f2246d48ea81dd23b50036077800c80a3059c0a5403d800200ec0f982010d76004402994db00121adc00380d901de009400582f7225a0574006c0e1001a1cec0ca403b8f2600040b78129312a006c1c3807f0f02100c32e87368023000401281670012001c01f86bb002203ec026803b30aa4ac406e80f1068e155c01e805c807f0a7414d80ed005a05ba008c001000e00ecc2a80f1002100ee03f8175025203b40344011804a001c35d80fb0f2600040b3800930aa4ac406e80ed068e155c0b7989500e2014c1c380510f0100060048007007e004401d800102fe01fcc2a840509ed01c68d591cf0e8e472202ecf931ef21d1c7c6403d820e022c35191d08003001c012803f009a0ff4066805302ce002400581851e96))) (q (ReplayFast.packedGroup 6 0x6a01ec01d006e01743c88003000e670c2e78072803b01743c8800300b200dc003800100c6006cce1804f00be007415b874f2492003c01e8184803b00dc02e800300c6006c003805f009e01643c88045000210041ff84e31e0a061401e800f025a0564b27801d0085018e02e803700b7000c014c0070002173c0144049800201241e9806500b602ac69640618baa001a02fc0030132025ca37405d806e0114003805f0d8e017202fc5cf1d29017605085c10baa173c72a8ea101060c6a007c0030aa2038c00740598d7e0112023c6f3013d011600380010b9e030a020c00116b100de2eb8007a95e001c0204013b386004a015c02b003500d6002825e80570004022401f8002230c009c0450035002e00585510035001e002802b0036492c00980070d8e04dc2e587a70eee1b14213813f006a163c35f801e806b07a41f680e4802752bc015801b0d8e001c35f98b5006a0584362924b002500d6164802b0036001c36380353386595a01ac0070acd00aea5780050a5a001c36380010ca600a601180f9006a016a011c067018d005603183d31ab2019c6b4401380020132003c005000e03c435f86c7249600dc22c80130e6a011c43780230035004e01b8459000e00a446a924b15ba005436286bf0d8e004c28d805d00ea100402c802b020a475a02ec5510a3202c4200889680b301d4200802b23c1004e01b80072496005436286bf0d8e006c0119467297a13240094023802a00a401b805924961b1435f86c700020124011976880b302bc05582428047020c011809c80a702840338d0107a635c201bc6c724961b1400086bf2a760132014c5cb2496005436286bf0d8e007e0008058802b1b1435f86c7249600049528005002a59cc3bb801f0b1d0056002924b000e4a9436286bf0d8e000446a801f0345001e36286bf0d8e492c0008005002a001c90687770b1e4a9400fc4590099001e35f8015012a4a9402980050d8a1b1c92580012de25ec400d802923ea001c00f827d006b019c05c4007818202dc091928902ae001cb444029a54a01ba00ad53b000a1b1435f86c72496000402f800124961b1c35f86c5000a014c01b849d003600a403790b9006a000492586c70d7e1b14002801b00de014c01b849d00d20844030805d02fa0b2400a8d4680df04840264015a0ee3c548e080150e92027a034cd4700cb019c69f406381f2019c67d40618002062c04080a2806f12740bb81f302de00dc051805fade201660268031010601a2029c0050d8a1afc363924b0002014c00d80930542013495285cb00b20184033810300be01c2030c7a901f2016c1e98d57158a356202dc3d31ab50166050810300c5013603080c700621bcc5fe828f0099014e00286c50d7e1b1c92580010a5a5bc4924937d0b9648343bb877500c2031c01880590b1e01a404180cf097a014c38080bd01c63a7a02cc0610a5a11640f480cf097a13043808e9e80a71eb403080c7158a00c66a083d319a900a60188499005101366a483d319b901160128052805300a4c8b86c5008a0ff4a5780c2808b00a4c8b8007003a1b14043842700360114046811d00fa3e2a022c427004a03547c7808923a500a6003801d0146021c91d86c5058200a441e842700b652bc7b440298146006c16086c70592013439a801300522e548f791e523121a2c6b483d319f500a639a811d237247a43a38e75020622bc2e580b307a6336a009c7350242024c03a91f6800f011435d80df0052045406e81170d8e4a5414e80030d82042c026800701b652bc3d387770ef21dd402c83630b1e18ac9da969b0eba004c11c826b07fe050202cc029008a1aec06f8117000e00b406d9295295e05bc0c480032f4600c424c86c1119601bc0324045800a036c0038059008a01bc0c4802d2a9501be0168029003a01342764059a496036c06e8425008a00a408b80df0062016436286bf119652bc24c80659ed2016e02d91d323b204848e5405b80b6474408291c880b7024c08e91c480b300a400e8045022e013400380df01b600b4a9d87a702de1e4c0c4815905aa18ac02c40458052042c08b80452d92001c329804d010a006c0248025001606ea02cd24b01ba5f34220815f01e501160148085248100a600280db295e595c003c03101be001ca578496800f0854014811b0226028c02299170d821a0400380050002044c08d811901ba0a74187801b00a703ec03380a6808b001c95280418002030a014c11b0226028c0868119006200b4014801d0f261adcc8b83b90002164421f8059024d001e022984b0062037c02292a5092e1afc08c810d005a00a494a8053049a085400392a50226046c36286c7252a3b2c051845901ba1e9c00d87750dc6383405d806704c201041e9827c80a71afc0898119240608a2022c11b0226037c01886c5322e64fc051403d80b64dd40ac840100ed00ae68280830e21007e0ad8ea08037006c02e8053254a1afc030801f0056104401e800107a6014c36380050d7e1754952804523b2336c56e93ad0e0e47ea022d2a519b6023c03f402ba54a007c1e9803d0002337200fc01b007a001400f8063254a352200fc0530036007c01586bf00c900ae002801b0002007c129805300561b1c69d402b838a1bcc3628d34803f014c00285d50d8e1b14015801f0ef616442b2875f017d00ae015954500f1) (q (ReplayFast.packedGroup 5 0x8c0068007002e0024364801d0f4a000c00f80190bae17540bc817529b6002c000852d3386013cc4a816f005a04cc3c0867f0cfa197c18780fb0fa6003c3a7840100221bfca3792470222012c1424011aac21eac5e3400f81f6536cb1080ad182600ec06280d5097d003600387a50006002400b85d70baa05d4a6d86c5001a004420380133386034cc4a813326ea1e0493b83ff001e5fe407087ad0061003e039800e8027006c00385d70051004600385d70aa2004a006c6c5000e175c00889af001a21fc009c049003500463628003000e002400f80190bae05e40ba801700020084a1299d90049003600387a50006002400f80170bae17540bc817529b6000479f89af312a05bc43f813326ea006c3c09277002a0514b08800d0022032c02985fb01510046006810f253e012c27d8011082a51bc0294009800e000c2eb80010d7e0024009816e8013005c35f8027000e175400080190d6e074c3c985d70006536c0168133026a59ac3c0956300461994940852d009e230c609830f1b7e02b40288008804f001c2eb8027009e1afc01140278f26005c001870933b204d43c08019000e1adc2ea9375005e009c0ff85d702f205d4a6d800b0002588421280330d7e1a4c01c946f004614b4035924708020c3c08883ff01f6012c5478041025e2a82011c0070bae00aa00cc00300321c24cec8345005a04d40114019800e175c001800100321e4c34b86bf006a004cc4a4035abc61e04076813302dd00c600385d50b820004bb18031008e031a00cc003007e001c00c85d702f205d400b8001057e1b1401a9425004b05bca3499c3004900d6001803f0d8a0afc00387a50032175c0bc8001005a1efc14f804f004b006c037806c8047029414f402180021b1401082ca802f000c0bd80068017001c2e7800b0002005c3798030802f0004063400b8006001c0bd80170016096c022401f8936127401780ef02dd002e00586c5003b001c2eb801e80171adc00b8003000e0074362865f0a8a37c40ba87a5061e03ec2e785d702f2002c23b97cf00065094cec816f00ae51a407680ef0e79007635b8003000e173c00e86c5007d0076165830f01f61bac5e34017800e175c000801d0d8a005a00ec025006a1bdc07d4017800e000ca9d817b0f4a000400b89f5003a006cce1804f02de6254782802d026600843c0866531e61b2200ec0010045000e02286c5000e016400185cf003a00dc00080310f6a0004041804c806f1b1c022401d80c20152001c0070baa00f400e87ad0002074c01b805d0006001c2e7805b0036670c092946f0dfe0ffc06395610cce1bcc62c403d806e0174001803d0052) (ReplayFast.packedGroup 0 0xa00dc00385cf001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41854 : (runProg 6 (evenMask 217) (s41854,get4 s41854 0) p41854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 33] [60] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 20] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h43 h46 h64 h76 h94 h96 h100 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s41854 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3386,Z6960,(R u1 Z4 1)⟩,⟨(R u71 Z749 71),(R Z4387 u43 43),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5203,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2417,(R Z5690 u100 100),Z2417,Z2417⟩⟩,⟨⟨Z179,Z3615,Z7179,Z179⟩,⟨Z942,Z4691,Z942,Z942⟩,⟨(R Z1762 u100 100),(R Z5315 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2602 116),(R Z5793 u43 43),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z340 7),Z3818,Z7366,(R u7 Z340 7)⟩,⟨Z1089,Z5005,Z1089,Z1089⟩,⟨(R (R Z1976 u110 110) u118 118),Z5416,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2826,Z6515,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z587 76),(R Z4156 u43 43),Z7602,(R u76 Z587 76)⟩,⟨(R u121 Z1265 121),(R Z5103 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2157 u46 46),(R Z5529 u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6834,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3451,Z7002,(R u65 Z25 65)⟩,⟨(R u1 Z825 1),(R (R Z4478 u43 43) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1597,Z5228,Z1597,Z1597⟩,⟨Z2443,Z5713,Z2443,Z2443⟩⟩,⟨⟨Z269,Z3661,Z7243,Z269⟩,⟨Z970,Z4915,Z970,Z970⟩,⟨Z1819,(R Z5352 u100 100),Z1819,Z1819⟩,⟨(R u116 Z2648 116),(R Z5815 u43 43),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z387,Z3841,Z7425,Z387⟩,⟨Z1129,Z5033,Z1129,Z1129⟩,⟨(R u71 Z2016 71),(R Z5450 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2856,Z6713,Z2856,Z2856⟩⟩,⟨⟨Z632,Z4188,Z7656,Z632⟩,⟨Z1322,(R Z5137 u100 100),Z1322,Z1322⟩,⟨Z2222,(R Z5556 u43 43),Z2222,Z2222⟩,⟨(R u121 Z3059 121),Z6865,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,Z7056,(R u1 Z41 1)⟩,⟨Z877,Z4543,Z877,Z877⟩,⟨(R u1 Z1672 1),Z5264,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5743,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z3715,Z7287,(R u7 Z305 7)⟩,⟨(R u116 Z1006 116),(R Z4943 u43 43),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1895,(R Z5373 u43 43),Z1895,Z1895⟩,⟨(R u124 (R u116 Z2703 116) 124),Z5854,(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩⟩,⟨⟨Z459,Z3884,Z7487,Z459⟩,⟨(R u71 Z1169 71),Z5063,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2053,(R Z5475 u43 43),Z2053,Z2053⟩,⟨Z2878,Z6768,Z2878,Z2878⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4259,Z7714,(R (R Z676 u30 30) u46 46)⟩,⟨Z1384,(R Z5158 u43 43),Z1384,Z1384⟩,⟨Z2242,(R Z5653 u100 100),Z2242,Z2242⟩,⟨Z3254,Z6895,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3550,Z7092,(R u7 (R u1 Z89 1) 7)⟩,⟨Z906,(R Z4607 u43 43),Z906,Z906⟩,⟨Z1726,(R Z5284 u43 43),Z1726,Z1726⟩,⟨(R u121 Z2541 121),Z5770,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3762,Z7334,(R u71 Z324 71)⟩,⟨Z1056,Z4965,Z1056,Z1056⟩,⟨Z1925,Z5392,Z1925,Z1925⟩,⟨(R (R Z2766 u118 118) u125 125),Z6139,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4095,Z7557,(R (R Z518 u12 12) u43 43)⟩,⟨Z1224,Z5083,Z1224,Z1224⟩,⟨(R u57 Z2093 57),Z5495,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2939 57),Z6803,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4315,Z7793,(R u7 Z713 7)⟩,⟨(R Z1469 u30 30),Z5178,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2318 u46 46),(R Z5671 u100 100),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3328,Z6926,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3415,Z6975,(R u1 Z12 1)⟩,⟨(R u32 Z774 32),Z4408,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5208,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R Z2427 u43 43),(R Z5695 u100 100),(R Z2427 u43 43),(R Z2427 u43 43)⟩⟩,⟨⟨Z194,Z3632,Z7197,Z194⟩,⟨Z947,Z4719,Z947,Z947⟩,⟨(R Z1787 u43 43),Z5319,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2630,(R Z5798 u43 43),Z2630,Z2630⟩⟩,⟨⟨(R u7 Z344 7),Z3825,Z7378,(R u7 Z344 7)⟩,⟨(R Z1101 u30 30),(R Z5012 u43 43),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1986 7),Z5424,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2832,Z6585,Z2832,Z2832⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4166,Z7608,(R (R u76 Z595 76) u92 92)⟩,⟨(R u121 Z1274 121),Z5111,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2164,Z5534,Z2164,Z2164⟩,⟨Z3018,Z6848,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3456,Z7006,(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R Z4490 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1602 u96 96),(R Z5248 u100 100),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2451,(R Z5719 u43 43),Z2451,Z2451⟩⟩,⟨⟨Z288,Z3672,Z7261,Z288⟩,⟨(R u28 Z975 28),Z4920,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1825,(R Z5356 u100 100),Z1825,Z1825⟩,⟨Z2655,Z5834,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z415 65),Z3868,Z7439,(R u65 Z415 65)⟩,⟨(R u7 Z1139 7),Z5042,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z5457,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2862,Z6719,Z2862,Z2862⟩⟩,⟨⟨Z644,(R Z4208 u100 100),Z7681,Z644⟩,⟨(R u28 Z1343 28),Z5142,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2228,Z5563,Z2228,Z2228⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6877,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3519,Z7063,(R u1 Z45 1)⟩,⟨Z885,Z4559,Z885,Z885⟩,⟨(R u65 Z1694 65),Z5270,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2498,(R Z5753 u43 43),Z2498,Z2498⟩⟩,⟨⟨(R u7 Z309 7),Z3737,Z7296,(R u7 Z309 7)⟩,⟨(R u116 Z1015 116),Z4948,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1900,Z5377,Z1900,Z1900⟩,⟨(R u116 (R Z2715 u100 100) 116),Z5861,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨(R u76 Z470 76),Z4051,Z7498,(R u76 Z470 76)⟩,⟨(R u71 Z1175 71),Z5067,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2070,(R Z5480 u43 43),Z2070,Z2070⟩,⟨Z2894,Z6782,Z2894,Z2894⟩⟩,⟨⟨Z680,Z4271,Z7771,Z680⟩,⟨(R Z1388 u92 92),(R Z5162 u43 43),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u124 Z2271 124),(R Z5657 u100 100),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6900,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3570,Z7123,(R u71 (R u65 Z115 65) 71)⟩,⟨Z911,(R Z4619 u43 43),Z911,Z911⟩,⟨Z1734,Z5292,Z1734,Z1734⟩,⟨(R u121 Z2548 121),Z5775,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3778,Z7338,(R u71 Z328 71)⟩,⟨Z1067,Z4976,Z1067,Z1067⟩,⟨(R Z1945 u46 46),Z5397,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2771 u125 125),Z6301,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u76 Z529 76),Z4108,Z7573,(R u76 Z529 76)⟩,⟨Z1231,Z5088,Z1231,Z1231⟩,⟨(R u121 Z2115 121),Z5500,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2943 57),Z6810,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4331,Z7802,(R u7 Z720 7)⟩,⟨(R u94 Z1474 94),Z5183,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2334,(R (R Z5675 u43 43) u100 100),Z2334,Z2334⟩,⟨Z3353,Z6932,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3427,Z6981,(R u1 Z16 1)⟩,⟨(R u76 Z797 76),(R Z4469 u100 100),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u32 Z1560 32),Z5214,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2431,(R Z5701 u100 100),Z2431,Z2431⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3644,Z7220,(R u7 (R u1 Z207 1) 7)⟩,⟨Z954,Z4905,Z954,Z954⟩,⟨(R Z1791 u43 43),Z5323,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2635 u52 52),(R Z5803 u43 43),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z364 71),Z3829,Z7398,(R u71 Z364 71)⟩,⟨(R u94 Z1107 94),(R Z5021 u43 43),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u7 Z1993 7),Z5428,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2848,Z6609,Z2848,Z2848⟩⟩,⟨⟨Z599,Z4172,Z7615,Z599⟩,⟨(R u121 Z1280 121),(R Z5128 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5542 u43 43),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u124 (R u121 Z3045 121) 124),Z6853,(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3471,Z7019,(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R Z4498 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5252 u100 100),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2459,Z5732,Z2459,Z2459⟩⟩,⟨⟨Z293,Z3690,Z7267,Z293⟩,⟨Z982,Z4927,Z982,Z982⟩,⟨Z1833,(R Z5360 u100 100),Z1833,Z1833⟩,⟨Z2659,Z5842,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z424 65),Z3876,Z7454,(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),Z5047,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2038,Z5465,Z2038,Z2038⟩,⟨Z2868,Z6749,Z2868,Z2868⟩⟩,⟨⟨Z650,Z4223,Z7700,Z650⟩,⟨(R u28 Z1349 28),Z5149,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2234,Z5569,Z2234,Z2234⟩,⟨(R u62 Z3181 62),Z6886,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3525,Z7071,(R u65 Z65 65)⟩,⟨Z894,(R Z4591 u43 43),Z894,Z894⟩,⟨(R u65 Z1701 65),Z5274,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2505 u128 128),(R Z5757 u43 43),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z3750,Z7301,(R u7 Z315 7)⟩,⟨Z1028,(R Z4954 u100 100),Z1028,Z1028⟩,⟨Z1911,(R Z5382 u43 43),Z1911,Z1911⟩,⟨Z2741,Z5993,Z2741,Z2741⟩⟩,⟨⟨(R u76 Z480 76),Z4063,Z7519,(R u76 Z480 76)⟩,⟨(R u32 Z1193 32),Z5072,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2077 u100 100),Z5484,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6788,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z689,Z4283,Z7777,Z689⟩,⟨(R Z1392 u92 92),Z5167,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u124 Z2280 124),(R Z5662 u100 100),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R Z3263 u125 125),Z6917,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨Z141,Z3589,Z7145,Z141⟩,⟨Z915,Z4647,Z915,Z915⟩,⟨Z1746,Z5299,Z1746,Z1746⟩,⟨Z2560,Z5780,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z332 71),Z3784,Z7344,(R u71 Z332 71)⟩,⟨Z1074,(R (R Z4993 u43 43) u100 100),Z1074,Z1074⟩,⟨Z1951,Z5402,Z1951,Z1951⟩,⟨(R u62 Z2781 62),Z6359,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u76 Z573 76),Z4127,Z7582,(R u76 Z573 76)⟩,⟨Z1235,(R Z5093 u43 43),Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z5507,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2947 57),Z6815,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4343,Z7823,(R u71 Z733 71)⟩,⟨(R u94 Z1479 94),Z5189,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5680 u100 100),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3372,Z6937,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3445,Z6988,(R u65 Z20 65)⟩,⟨Z811,(R Z4473 u100 100),Z811,Z811⟩,⟨Z1591,Z5221,Z1591,Z1591⟩,⟨Z2438,(R Z5708 u43 43),Z2438,Z2438⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3651,Z7229,(R u71 (R u65 Z233 65) 71)⟩,⟨Z966,Z4910,Z966,Z966⟩,⟨(R Z1814 u100 100),(R Z5331 u43 43),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2644 116),(R Z5808 u43 43),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z368 71),Z3833,Z7414,(R u71 Z368 71)⟩,⟨Z1114,(R Z5026 u43 43),Z1114,Z1114⟩,⟨(R u71 Z2007 71),(R Z5446 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2852,Z6675,Z2852,Z2852⟩⟩,⟨⟨Z620,Z4178,Z7639,Z620⟩,⟨(R u28 Z1302 28),(R Z5132 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2216,Z5548,Z2216,Z2216⟩,⟨(R u121 Z3055 121),Z6859,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,Z7035,(R u1 Z37 1)⟩,⟨Z859,(R Z4519 u43 43),Z859,Z859⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5257 u100 100),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5738,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z297,Z3708,Z7274,Z297⟩,⟨Z999,Z4933,Z999,Z999⟩,⟨Z1879,Z5367,Z1879,Z1879⟩,⟨(R u116 Z2696 116),Z5847,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u65 Z431 65),Z3880,Z7460,(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),Z5055,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2046,Z5469,Z2046,Z2046⟩,⟨Z2874,Z6757,Z2874,Z2874⟩⟩,⟨⟨Z654,Z4243,Z7705,Z654⟩,⟨Z1359,Z5153,Z1359,Z1359⟩,⟨Z2238,Z5576,Z2238,Z2238⟩,⟨(R Z3232 u64 64),Z6890,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3533,Z7077,(R u65 Z69 65)⟩,⟨Z902,(R Z4598 u43 43),Z902,Z902⟩,⟨Z1712,(R Z5279 u43 43),Z1712,Z1712⟩,⟨(R u57 Z2512 57),Z5763,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z319 71),Z3758,Z7323,(R u71 Z319 71)⟩,⟨Z1046,Z4959,Z1046,Z1046⟩,⟨Z1921,(R Z5386 u43 43),Z1921,Z1921⟩,⟨Z2757,Z6067,Z2757,Z2757⟩⟩,⟨⟨Z491,Z4079,Z7538,Z491⟩,⟨(R u32 Z1202 32),(R Z5079 u43 43),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2082 u100 100),Z5489,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2914,Z6798,Z2914,Z2914⟩⟩,⟨⟨(R Z700 u110 110),Z4299,Z7787,(R Z700 u110 110)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5173,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2295,(R Z5666 u100 100),Z2295,Z2295⟩,⟨Z3321,Z6921,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z164,Z3595,Z7158,Z164⟩,⟨Z935,Z4671,Z935,Z935⟩,⟨Z1758,Z5304,Z1758,Z1758⟩,⟨Z2585,Z5787,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z336 7),Z3803,Z7350,(R u7 Z336 7)⟩,⟨Z1079,(R Z4997 u100 100),Z1079,Z1079⟩,⟨(R (R Z1971 u110 110) u118 118),Z5407,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u62 Z2789 62),Z6463,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4142 u100 100),Z7597,(R u76 Z579 76)⟩,⟨(R u57 Z1245 57),Z5097,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2131,(R Z5524 u100 100),Z2131,Z2131⟩,⟨(R u121 Z2957 121),Z6830,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4359,Z7843,(R u71 Z742 71)⟩,⟨Z1490,(R Z5199 u43 43),Z1490,Z1490⟩,⟨Z2401,(R Z5684 u100 100),Z2401,Z2401⟩,⟨Z3378,Z6945,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3388,Z6962,(R u1 Z5 1)⟩,⟨(R u71 Z751 71),Z4391,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5204,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R Z2423 u43 43),(R Z5692 u100 100),(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R u76 Z181 76),Z3617,Z7193,(R u76 Z181 76)⟩,⟨Z943,Z4698,Z943,Z943⟩,⟨Z1763,Z5316,Z1763,Z1763⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5795 u43 43),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z341 7),Z3822,Z7367,(R u7 Z341 7)⟩,⟨(R Z1097 u30 30),Z5006,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1977,(R Z5419 u100 100),Z1977,Z1977⟩,⟨Z2827,Z6529,Z2827,Z2827⟩⟩,⟨⟨(R u76 Z590 76),Z4159,Z7604,(R u76 Z590 76)⟩,⟨(R u121 Z1268 121),Z5105,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2159 u46 46),(R Z5531 u100 100),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6835,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3452,Z7003,(R u65 Z26 65)⟩,⟨(R u1 Z827 1),(R Z4484 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1598,Z5231,Z1598,Z1598⟩,⟨Z2448,Z5714,Z2448,Z2448⟩⟩,⟨⟨Z270,Z3663,Z7244,Z270⟩,⟨Z971,Z4916,Z971,Z971⟩,⟨Z1820,(R Z5353 u100 100),Z1820,Z1820⟩,⟨(R u116 Z2649 116),Z5823,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3854,Z7435,(R u1 Z389 1)⟩,⟨(R u7 Z1132 7),Z5036,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),(R Z5451 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2858,Z6715,Z2858,Z2858⟩⟩,⟨⟨Z635,Z4191,Z7659,Z635⟩,⟨(R u94 Z1331 94),Z5138,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2223,(R Z5558 u43 43),Z2223,Z2223⟩,⟨(R u121 Z3060 121),Z6866,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,Z7059,(R u1 Z42 1)⟩,⟨Z879,(R Z4554 u43 43),Z879,Z879⟩,⟨(R u1 Z1674 1),Z5265,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2485,Z5744,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z306 7),Z3729,Z7293,(R u7 Z306 7)⟩,⟨Z1008,Z4945,Z1008,Z1008⟩,⟨Z1897,Z5374,Z1897,Z1897⟩,⟨(R u116 Z2705 116),Z5856,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R Z461 u12 12),Z3885,Z7490,(R Z461 u12 12)⟩,⟨(R u71 Z1171 71),(R Z5064 u43 43),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2055,(R Z5476 u43 43),Z2055,Z2055⟩,⟨Z2881,Z6774,Z2881,Z2881⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4265 u100 100),Z7731,(R (R Z677 u30 30) u46 46)⟩,⟨Z1385,(R Z5159 u43 43),Z1385,Z1385⟩,⟨Z2253,(R (R Z5654 u43 43) u100 100),Z2253,Z2253⟩,⟨Z3255,Z6896,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3564,Z7107,(R u7 (R u1 Z99 1) 7)⟩,⟨Z908,(R Z4610 u43 43),Z908,Z908⟩,⟨Z1729,Z5286,Z1729,Z1729⟩,⟨(R u121 Z2542 121),Z5771,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3763,Z7335,(R u71 Z325 71)⟩,⟨Z1058,(R Z4967 u100 100),Z1058,Z1058⟩,⟨Z1928,Z5393,Z1928,Z1928⟩,⟨(R (R Z2767 u118 118) u125 125),Z6197,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z522 76),Z4099,Z7558,(R u76 Z522 76)⟩,⟨Z1227,Z5084,Z1227,Z1227⟩,⟨(R u57 Z2100 57),Z5496,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2940 57),Z6806,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4322 u100 100),Z7798,(R u7 Z714 7)⟩,⟨(R Z1470 u30 30),Z5179,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2319 u46 46),(R (R Z5672 u43 43) u100 100),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3335,Z6927,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3422,Z6976,(R u1 Z13 1)⟩,⟨(R Z780 u12 12),Z4411,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1553,(R Z5210 u100 100),Z1553,Z1553⟩,⟨Z2428,(R Z5697 u100 100),Z2428,Z2428⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3633,Z7202,(R u7 (R u1 Z195 1) 7)⟩,⟨Z948,Z4726,Z948,Z948⟩,⟨Z1788,Z5320,Z1788,Z1788⟩,⟨Z2632,(R Z5799 u43 43),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z361 71),Z3826,Z7380,(R u71 Z361 71)⟩,⟨(R Z1102 u30 30),Z5015,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1987 7),Z5425,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2834,Z6589,Z2834,Z2834⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4167,Z7609,(R (R u76 Z596 76) u92 92)⟩,⟨(R u121 Z1276 121),Z5112,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,Z5536,Z2171,Z2171⟩,⟨(R u57 Z3029 57),Z6849,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3458,Z7008,(R u65 Z30 65)⟩,⟨(R u65 Z845 65),(R Z4491 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1603 u96 96),(R (R Z5249 u43 43) u100 100),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2452,(R Z5720 u43 43),Z2452,Z2452⟩⟩,⟨⟨Z289,Z3675,Z7262,Z289⟩,⟨Z976,Z4921,Z976,Z976⟩,⟨Z1827,(R Z5357 u100 100),Z1827,Z1827⟩,⟨Z2656,Z5838,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z418 65),Z3873,Z7440,(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),Z5043,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z5458,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2864,Z6720,Z2864,Z2864⟩⟩,⟨⟨Z646,Z4211,Z7697,Z646⟩,⟨(R u28 Z1344 28),Z5144,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2230,Z5565,Z2230,Z2230⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6878,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3521,Z7068,(R u65 Z62 65)⟩,⟨Z887,Z4570,Z887,Z887⟩,⟨(R u65 Z1695 65),Z5271,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5754 u43 43),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z310 7),Z3738,Z7298,(R u7 Z310 7)⟩,⟨(R Z1017 u92 92),Z4949,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1902,Z5378,Z1902,Z1902⟩,⟨Z2719,Z5863,Z2719,Z2719⟩⟩,⟨⟨Z476,Z4052,Z7508,Z476⟩,⟨Z1177,Z5068,Z1177,Z1177⟩,⟨Z2071,Z5481,Z2071,Z2071⟩,⟨(R (R Z2899 u52 52) u64 64),Z6784,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u94 Z681 94),Z4275,Z7772,(R u94 Z681 94)⟩,⟨(R Z1389 u92 92),(R Z5164 u43 43),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u124 Z2274 124),(R Z5658 u100 100),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6905,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3581,Z7127,(R u71 (R u65 Z125 65) 71)⟩,⟨Z912,Z4623,Z912,Z912⟩,⟨Z1735,Z5293,Z1735,Z1735⟩,⟨(R u121 Z2550 121),Z5776,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3780,Z7339,(R u71 Z329 71)⟩,⟨Z1070,Z4978,Z1070,Z1070⟩,⟨(R Z1948 u46 46),Z5398,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2774 62),Z6305,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z531,Z4119,Z7579,Z531⟩,⟨(R Z1232 u96 96),(R Z5090 u100 100),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2117 121),Z5502,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2944 57),Z6811,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4334 u43 43),Z7808,(R u7 Z722 7)⟩,⟨(R u94 Z1475 94),Z5184,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2336,(R (R Z5676 u43 43) u100 100),Z2336,Z2336⟩,⟨Z3355,Z6933,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3428,Z6984,(R u1 Z17 1)⟩,⟨Z799,(R Z4470 u100 100),Z799,Z799⟩,⟨Z1566,Z5216,Z1566,Z1566⟩,⟨Z2433,(R Z5702 u100 100),Z2433,Z2433⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3645,Z7222,(R u71 (R u65 Z221 65) 71)⟩,⟨Z958,Z4906,Z958,Z958⟩,⟨Z1802,Z5324,Z1802,Z1802⟩,⟨(R u116 Z2640 116),(R Z5804 u43 43),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z365 71),Z3830,Z7400,(R u71 Z365 71)⟩,⟨Z1108,(R Z5022 u43 43),Z1108,Z1108⟩,⟨(R u7 Z1995 7),(R Z5443 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2849,Z6611,Z2849,Z2849⟩⟩,⟨⟨Z609,Z4174,Z7624,Z609⟩,⟨Z1282,(R (R Z5129 u43 43) u100 100),Z1282,Z1282⟩,⟨(R Z2186 u122 122),Z5544,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u124 (R u121 Z3046 121) 124),Z6855,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3475,Z7028,(R u65 Z34 65)⟩,⟨(R u65 Z853 65),(R Z4500 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5253 u100 100),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2461,Z5733,Z2461,Z2461⟩⟩,⟨⟨Z294,Z3691,Z7268,Z294⟩,⟨(R u28 Z984 28),(R Z4928 u43 43),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1836,(R Z5362 u100 100),Z1836,Z1836⟩,⟨Z2665,Z5843,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z427 65),Z3877,Z7456,(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),Z5050,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2041,Z5466,Z2041,Z2041⟩,⟨Z2869,Z6753,Z2869,Z2869⟩⟩,⟨⟨Z651,Z4227,Z7701,Z651⟩,⟨(R u28 Z1351 28),Z5150,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2235,Z5571,Z2235,Z2235⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6887,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3527,Z7073,(R u65 Z66 65)⟩,⟨Z897,(R Z4594 u43 43),Z897,Z897⟩,⟨(R u65 Z1703 65),Z5276,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5758 u43 43),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z3754,Z7302,(R u7 Z316 7)⟩,⟨Z1032,Z4955,Z1032,Z1032⟩,⟨Z1914,(R Z5383 u43 43),Z1914,Z1914⟩,⟨Z2743,Z5999,Z2743,Z2743⟩⟩,⟨⟨(R u76 Z481 76),Z4067,Z7531,(R u76 Z481 76)⟩,⟨Z1195,Z5073,Z1195,Z1195⟩,⟨(R Z2078 u100 100),Z5485,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z2904 u52 52) u64 64),Z6793,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u94 Z690 94),Z4291,Z7778,(R u94 Z690 94)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5169,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u76 Z2281 76),(R (R Z5663 u43 43) u100 100),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3317,Z6918,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z160,Z3591,Z7147,Z160⟩,⟨Z916,Z4651,Z916,Z916⟩,⟨Z1755,Z5300,Z1755,Z1755⟩,⟨(R Z2581 u52 52),Z5782,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u71 Z333 71),Z3787,Z7345,(R u71 Z333 71)⟩,⟨Z1075,(R Z4994 u100 100),Z1075,Z1075⟩,⟨Z1954,Z5403,Z1954,Z1954⟩,⟨(R u62 Z2783 62),Z6371,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u76 Z574 76),Z4131,Z7583,(R u76 Z574 76)⟩,⟨(R u57 Z1239 57),Z5094,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),(R Z5521 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2948 57),Z6817,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4347,Z7824,(R u71 Z736 71)⟩,⟨(R u94 Z1481 94),Z5191,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5681 u100 100),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3373,Z6938,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,Z6989,(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R Z4474 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1592,(R Z5223 u100 100),Z1592,Z1592⟩,⟨Z2439,Z5710,Z2439,Z2439⟩⟩,⟨⟨Z247,Z3653,Z7239,Z247⟩,⟨Z967,Z4911,Z967,Z967⟩,⟨(R Z1815 u100 100),Z5332,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2645 116),(R Z5810 u43 43),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z369 71),Z3837,Z7415,(R u71 Z369 71)⟩,⟨(R u94 Z1116 94),(R Z5028 u43 43),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u71 Z2010 71),(R Z5447 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2853,Z6677,Z2853,Z2853⟩⟩,⟨⟨Z621,Z4180,Z7642,Z621⟩,⟨(R Z1313 u30 30),(R Z5133 u100 100),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2217,Z5550,Z2217,Z2217⟩,⟨(R u121 Z3056 121),Z6860,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,Z7044,(R u1 Z38 1)⟩,⟨Z864,Z4527,Z864,Z864⟩,⟨Z1659,Z5258,Z1659,Z1659⟩,⟨(R (R Z2477 u46 46) u64 64),Z5739,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z298,Z3710,Z7275,Z298⟩,⟨(R u116 Z1000 116),Z4934,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1885,Z5369,Z1885,Z1885⟩,⟨(R u124 (R u116 Z2697 116) 124),Z5849,(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩⟩,⟨⟨Z436,Z3881,Z7461,Z436⟩,⟨(R u71 Z1163 71),Z5057,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2047,Z5470,Z2047,Z2047⟩,⟨Z2875,Z6759,Z2875,Z2875⟩⟩,⟨⟨Z657,Z4250,Z7707,Z657⟩,⟨Z1378,Z5154,Z1378,Z1378⟩,⟨Z2239,Z5580,Z2239,Z2239⟩,⟨(R Z3233 u64 64),Z6892,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3534,Z7087,(R u65 Z70 65)⟩,⟨Z903,(R Z4599 u43 43),Z903,Z903⟩,⟨Z1720,(R Z5280 u43 43),Z1720,Z1720⟩,⟨(R u57 Z2518 57),Z5767,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z320 71),Z3759,Z7327,(R u71 Z320 71)⟩,⟨Z1048,Z4960,Z1048,Z1048⟩,⟨Z1922,(R Z5387 u43 43),Z1922,Z1922⟩,⟨Z2758,Z6071,Z2758,Z2758⟩⟩,⟨⟨(R Z514 u12 12),Z4083,Z7542,(R Z514 u12 12)⟩,⟨Z1205,Z5080,Z1205,Z1205⟩,⟨Z2083,Z5491,Z2083,Z2083⟩,⟨(R u116 Z2923 116),Z6799,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z705,Z4303,Z7788,Z705⟩,⟨(R (R u28 (R Z1418 u12 12) 28) u60 60),Z5174,(R (R u28 (R Z1418 u12 12) 28) u60 60),(R (R u28 (R Z1418 u12 12) 28) u60 60)⟩,⟨Z2310,(R Z5667 u100 100),Z2310,Z2310⟩,⟨Z3322,Z6923,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3596,Z7164,(R Z165 u12 12)⟩,⟨Z938,Z4674,Z938,Z938⟩,⟨(R Z1759 u100 100),Z5307,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2586 u52 52),(R Z5789 u43 43),(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u7 Z337 7),Z3805,Z7362,(R u7 Z337 7)⟩,⟨Z1082,(R Z4998 u100 100),Z1082,Z1082⟩,⟨(R Z1973 u118 118),Z5409,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 Z2790 62),Z6503,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4144 u100 100),Z7598,(R u76 Z581 76)⟩,⟨(R u57 Z1248 57),Z5098,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,(R Z5526 u100 100),Z2136,Z2136⟩,⟨(R u121 Z2961 121),Z6831,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4367,Z7845,(R u71 Z745 71)⟩,⟨(R Z1499 u125 125),Z5200,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2404,(R Z5687 u100 100),Z2404,Z2404⟩,⟨Z3382,Z6947,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3390,Z6968,(R u1 Z6 1)⟩,⟨Z758,Z4399,Z758,Z758⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5205,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2425,(R Z5693 u100 100),Z2425,Z2425⟩⟩,⟨⟨(R u76 Z184 76),Z3619,Z7194,(R u76 Z184 76)⟩,⟨Z944,Z4706,Z944,Z944⟩,⟨(R Z1764 u100 100),Z5317,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2613,(R Z5796 u43 43),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z342 7),Z3823,Z7369,(R u7 Z342 7)⟩,⟨(R Z1098 u30 30),Z5008,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1981 7),Z5421,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2828,Z6569,Z2828,Z2828⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4163,Z7605,(R (R u76 Z593 76) u92 92)⟩,⟨(R u121 Z1270 121),(R Z5106 u43 43),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2161 u46 46),Z5532,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6836,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3454,Z7004,(R u65 Z27 65)⟩,⟨(R u1 Z828 1),(R Z4487 u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1600 u96 96),Z5234,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2449,Z5716,Z2449,Z2449⟩⟩,⟨⟨Z285,Z3665,Z7258,Z285⟩,⟨(R u28 Z972 28),Z4917,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1822,(R (R Z5354 u43 43) u100 100),Z1822,Z1822⟩,⟨Z2651,Z5825,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z392 1),Z3861,Z7436,(R u1 Z392 1)⟩,⟨(R u7 Z1135 7),Z5038,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),(R Z5453 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2859,Z6716,Z2859,Z2859⟩⟩,⟨⟨Z638,Z4195,Z7662,Z638⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5139 u43 43),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2224,Z5560,Z2224,Z2224⟩,⟨(R u124 (R u116 Z3105 116) 124),Z6874,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,Z7060,(R u1 Z43 1)⟩,⟨Z882,(R Z4555 u43 43),Z882,Z882⟩,⟨(R u65 Z1689 65),Z5267,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2487,Z5747,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z307 7),Z3733,Z7294,(R u7 Z307 7)⟩,⟨(R u116 Z1009 116),Z4946,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1898,Z5375,Z1898,Z1898⟩,⟨(R u124 (R u116 Z2707 116) 124),Z5857,(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩⟩,⟨⟨(R Z462 u12 12),Z3886,Z7492,(R Z462 u12 12)⟩,⟨(R u71 Z1172 71),Z5065,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2058,(R Z5477 u43 43),Z2058,Z2058⟩,⟨Z2882,Z6779,Z2882,Z2882⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4266 u100 100),Z7769,(R (R Z678 u30 30) u46 46)⟩,⟨Z1386,(R Z5160 u43 43),Z1386,Z1386⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z5655 u100 100),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3256,Z6897,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3566,Z7113,(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,(R Z4611 u43 43),Z909,Z909⟩,⟨Z1731,Z5287,Z1731,Z1731⟩,⟨(R u121 Z2544 121),Z5773,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3775,Z7336,(R u71 Z326 71)⟩,⟨Z1060,Z4969,Z1060,Z1060⟩,⟨Z1931,Z5394,Z1931,Z1931⟩,⟨(R (R Z2769 u118 118) u125 125),Z6245,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z525 76),Z4100,Z7567,(R u76 Z525 76)⟩,⟨(R Z1229 u96 96),Z5085,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2102 57),Z5498,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2941 57),Z6807,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4324 u100 100),Z7799,(R u7 Z716 7)⟩,⟨(R Z1471 u30 30),Z5180,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2320 u46 46),(R (R Z5673 u43 43) u100 100),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3351,Z6929,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3424,Z6978,(R u1 Z14 1)⟩,⟨(R u76 Z785 76),Z4418,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u32 Z1554 32),Z5211,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2429,(R Z5698 u100 100),Z2429,Z2429⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3635,Z7206,(R u7 (R u1 Z205 1) 7)⟩,⟨Z950,Z4727,Z950,Z950⟩,⟨(R Z1789 u43 43),Z5321,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2633,(R Z5801 u43 43),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z362 71),Z3827,Z7389,(R u71 Z362 71)⟩,⟨Z1103,Z5016,Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z5426,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2836,Z6597,Z2836,Z2836⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4168,Z7613,(R (R u76 Z597 76) u92 92)⟩,⟨(R u121 Z1277 121),Z5114,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,Z5539,Z2177,Z2177⟩,⟨(R u57 Z3031 57),Z6851,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3469,Z7011,(R u65 Z31 65)⟩,⟨(R u65 Z847 65),(R Z4492 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1604 u96 96),(R Z5250 u100 100),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2453,(R Z5722 u43 43),Z2453,Z2453⟩⟩,⟨⟨Z291,Z3677,Z7264,Z291⟩,⟨(R u28 Z978 28),Z4922,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1829,(R Z5358 u100 100),Z1829,Z1829⟩,⟨Z2657,Z5839,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z421 65),Z3874,Z7441,(R u65 Z421 65)⟩,⟨(R u7 Z1143 7),Z5044,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,Z5461,Z2030,Z2030⟩,⟨Z2865,Z6732,Z2865,Z2865⟩⟩,⟨⟨Z647,(R Z4219 u43 43),Z7698,Z647⟩,⟨(R u28 Z1346 28),Z5145,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2232,Z5566,Z2232,Z2232⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6884,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3522,Z7069,(R u65 Z63 65)⟩,⟨Z891,Z4575,Z891,Z891⟩,⟨(R u65 Z1698 65),Z5272,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5755 u43 43),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z312 7),Z3739,Z7299,(R u7 Z312 7)⟩,⟨Z1023,Z4951,Z1023,Z1023⟩,⟨Z1903,Z5379,Z1903,Z1903⟩,⟨Z2735,Z5870,Z2735,Z2735⟩⟩,⟨⟨(R u76 Z478 76),Z4059,Z7517,(R u76 Z478 76)⟩,⟨Z1182,Z5069,Z1182,Z1182⟩,⟨Z2072,Z5482,Z2072,Z2072⟩,⟨(R (R Z2900 u52 52) u64 64),Z6785,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u94 Z684 94),(R Z4278 u43 43),Z7773,(R u94 Z684 94)⟩,⟨(R Z1390 u92 92),Z5165,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u76 Z2275 76),(R Z5659 u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6908,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3585,Z7141,(R u71 (R u65 Z126 65) 71)⟩,⟨Z913,Z4635,Z913,Z913⟩,⟨Z1743,Z5294,Z1743,Z1743⟩,⟨(R u121 Z2551 121),Z5778,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3782,Z7340,(R u71 Z330 71)⟩,⟨Z1072,(R Z4991 u100 100),Z1072,Z1072⟩,⟨(R Z1949 u46 46),Z5399,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z2777 62),Z6307,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z535,Z4123,Z7580,Z535⟩,⟨(R Z1233 u96 96),Z5091,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2119 121),Z5503,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2945 57),Z6812,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4336 u43 43),Z7809,(R u7 Z723 7)⟩,⟨(R u94 Z1476 94),Z5186,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2339,(R (R Z5677 u43 43) u100 100),Z2339,Z2339⟩,⟨Z3357,Z6934,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3430,Z6985,(R u1 Z18 1)⟩,⟨(R u76 Z802 76),(R Z4471 u100 100),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1579,Z5218,Z1579,Z1579⟩,⟨Z2435,(R Z5704 u100 100),Z2435,Z2435⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3647,Z7223,(R u71 (R u65 Z231 65) 71)⟩,⟨Z961,Z4907,Z961,Z961⟩,⟨Z1805,Z5326,Z1805,Z1805⟩,⟨(R u116 Z2642 116),(R Z5806 u43 43),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z366 71),Z3831,Z7406,(R u71 Z366 71)⟩,⟨(R u94 Z1110 94),(R Z5023 u43 43),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u7 Z1996 7),(R Z5444 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2850,Z6639,Z2850,Z2850⟩⟩,⟨⟨Z615,Z4175,Z7626,Z615⟩,⟨Z1288,(R Z5130 u100 100),Z1288,Z1288⟩,⟨(R (R Z2187 u110 110) u122 122),Z5545,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u124 (R u121 Z3047 121) 124),Z6856,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z7030,Z35⟩,⟨(R u65 Z854 65),(R Z4502 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1614 32),(R Z5254 u100 100),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2463,Z5735,Z2463,Z2463⟩⟩,⟨⟨Z295,Z3696,Z7269,Z295⟩,⟨(R u28 Z987 28),Z4931,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1844 u52 52),Z5363,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2693 116),Z5844,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z428 65),Z3878,Z7457,(R u65 Z428 65)⟩,⟨(R u7 Z1149 7),Z5051,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2042,Z5467,Z2042,Z2042⟩,⟨Z2872,Z6755,Z2872,Z2872⟩⟩,⟨⟨Z652,Z4234,Z7702,Z652⟩,⟨Z1352,Z5151,Z1352,Z1352⟩,⟨Z2236,Z5573,Z2236,Z2236⟩,⟨Z3211,Z6888,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3528,Z7074,(R u65 Z67 65)⟩,⟨Z899,(R Z4595 u43 43),Z899,Z899⟩,⟨(R u65 Z1704 65),(R Z5277 u43 43),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,(R Z5760 u43 43),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z317 7),Z3756,Z7320,(R u7 Z317 7)⟩,⟨Z1041,Z4956,Z1041,Z1041⟩,⟨Z1919,(R Z5384 u43 43),Z1919,Z1919⟩,⟨Z2744,Z6029,Z2744,Z2744⟩⟩,⟨⟨(R u76 Z482 76),(R Z4075 u100 100),Z7535,(R u76 Z482 76)⟩,⟨(R u32 Z1197 32),(R Z5076 u100 100),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2079 u100 100),Z5487,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u116 Z2910 116),Z6794,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u94 Z692 94),Z4292,Z7779,(R u94 Z692 94)⟩,⟨(R u28 Z1396 28),Z5171,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u124 (R u76 Z2284 76) 124),(R Z5664 u100 100),(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,⟨Z3318,Z6919,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3593,Z7153,(R Z162 u12 12)⟩,⟨Z917,Z4659,Z917,Z917⟩,⟨Z1756,Z5302,Z1756,Z1756⟩,⟨(R Z2582 u52 52),Z5783,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z334,Z3789,Z7347,Z334⟩,⟨Z1076,(R Z4995 u100 100),Z1076,Z1076⟩,⟨Z1957,Z5404,Z1957,Z1957⟩,⟨(R u62 Z2786 62),Z6449,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u76 Z576 76),Z4135,Z7585,(R u76 Z576 76)⟩,⟨(R u57 Z1242 57),Z5095,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),(R Z5522 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2955 121),Z6818,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4350,Z7827,(R u71 Z739 71)⟩,⟨Z1485,Z5193,Z1485,Z1485⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5682 u100 100),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3375,Z6939,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3447,Z6991,(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R Z4475 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1594,Z5225,Z1594,Z1594⟩,⟨Z2440,Z5711,Z2440,Z2440⟩⟩,⟨⟨Z267,Z3654,Z7240,Z267⟩,⟨Z968,(R Z4912 u43 43),Z968,Z968⟩,⟨(R Z1816 u100 100),Z5333,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2646 116),(R Z5811 u43 43),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z370 71),Z3839,Z7416,(R u71 Z370 71)⟩,⟨(R u94 Z1119 94),Z5030,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2012 71),(R Z5448 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2854,Z6685,Z2854,Z2854⟩⟩,⟨⟨Z625,Z4186,Z7652,Z625⟩,⟨(R u94 Z1319 94),(R Z5134 u100 100),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2219,(R Z5552 u43 43),Z2219,Z2219⟩,⟨(R u121 Z3057 121),Z6862,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,Z7054,(R u1 Z39 1)⟩,⟨Z873,Z4530,Z873,Z873⟩,⟨(R u1 Z1663 1),(R Z5259 u43 43),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5740,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z3712,Z7284,(R u7 Z302 7)⟩,⟨Z1002,Z4936,Z1002,Z1002⟩,⟨Z1893,Z5370,Z1893,Z1893⟩,⟨(R u116 Z2699 116),Z5851,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z440,Z3882,Z7463,Z440⟩,⟨(R u71 Z1165 71),Z5058,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2050,Z5472,Z2050,Z2050⟩,⟨Z2876,Z6761,Z2876,Z2876⟩⟩,⟨⟨Z663,Z4251,Z7708,Z663⟩,⟨Z1379,Z5156,Z1379,Z1379⟩,⟨Z2240,Z5581,Z2240,Z2240⟩,⟨(R Z3234 u64 64),Z6893,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3545,Z7088,(R u65 Z71 65)⟩,⟨Z904,(R Z4600 u43 43),Z904,Z904⟩,⟨Z1723,(R Z5281 u43 43),Z1723,Z1723⟩,⟨(R u121 Z2535 121),Z5768,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3760,Z7329,(R u71 Z321 71)⟩,⟨Z1049,Z4962,Z1049,Z1049⟩,⟨Z1923,(R Z5389 u43 43),Z1923,Z1923⟩,⟨Z2761,Z6097,Z2761,Z2761⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4087 u43 43),Z7547,(R (R Z515 u12 12) u43 43)⟩,⟨Z1212,Z5081,Z1212,Z1212⟩,⟨(R u57 Z2089 57),Z5493,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6801,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4310,Z7790,(R u7 Z707 7)⟩,⟨Z1447,Z5175,Z1447,Z1447⟩,⟨Z2313,(R Z5668 u100 100),Z2313,Z2313⟩,⟨Z3323,Z6924,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3610,Z7166,(R Z166 u12 12)⟩,⟨Z940,Z4683,Z940,Z940⟩,⟨(R Z1760 u100 100),Z5309,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2589 116),(R Z5790 u43 43),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z338 7),Z3806,Z7363,(R u7 Z338 7)⟩,⟨Z1083,(R Z4999 u100 100),Z1083,Z1083⟩,⟨(R (R Z1974 u110 110) u118 118),Z5411,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 Z2792 62),Z6507,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u76 Z583 76),Z4151,Z7600,(R u76 Z583 76)⟩,⟨(R u57 Z1253 57),Z5099,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2145,(R Z5527 u100 100),Z2145,Z2145⟩,⟨(R u121 Z2962 121),Z6832,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4376 u100 100),Z7847,(R u71 Z746 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5201,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2411,(R Z5688 u100 100),Z2411,Z2411⟩,⟨Z3384,Z6955,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3413,Z6973,(R u1 Z7 1)⟩,⟨(R u32 Z768 32),Z4407,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5207,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R Z2426 u43 43),(R Z5694 u100 100),(R Z2426 u43 43),(R Z2426 u43 43)⟩⟩,⟨⟨(R Z190 u100 100),Z3620,Z7195,(R Z190 u100 100)⟩,⟨Z945,Z4711,Z945,Z945⟩,⟨Z1765,(R Z5318 u43 43),Z1765,Z1765⟩,⟨Z2629,(R Z5797 u43 43),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z343 7),Z3824,Z7372,(R u7 Z343 7)⟩,⟨(R Z1100 u30 30),Z5009,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1984 7),(R Z5422 u43 43),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2830,Z6581,Z2830,Z2830⟩⟩,⟨⟨(R u76 Z594 76),Z4164,Z7607,(R u76 Z594 76)⟩,⟨(R u121 Z1271 121),Z5108,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2162 u46 46),(R Z5533 u43 43),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6838,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3455,Z7005,(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R Z4489 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1601 u96 96),(R Z5247 u100 100),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2450,(R Z5718 u43 43),Z2450,Z2450⟩⟩,⟨⟨Z286,Z3670,Z7260,Z286⟩,⟨Z973,Z4918,Z973,Z973⟩,⟨Z1823,(R Z5355 u100 100),Z1823,Z1823⟩,⟨Z2652,Z5827,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z398 1),Z3866,Z7437,(R u1 Z398 1)⟩,⟨(R u7 Z1137 7),Z5039,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z5454,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2860,Z6717,Z2860,Z2860⟩⟩,⟨⟨Z641,Z4199,Z7668,Z641⟩,⟨Z1341,Z5141,Z1341,Z1341⟩,⟨Z2226,Z5562,Z2226,Z2226⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z6875,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3517,Z7061,(R u1 Z44 1)⟩,⟨Z884,(R Z4556 u43 43),Z884,Z884⟩,⟨(R u65 Z1692 65),(R Z5268 u43 43),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,Z5751,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z308 7),Z3735,Z7295,(R u7 Z308 7)⟩,⟨(R u116 Z1012 116),Z4947,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1899,Z5376,Z1899,Z1899⟩,⟨(R u124 (R u116 Z2710 116) 124),Z5859,(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩⟩,⟨⟨(R u76 Z469 76),(R Z3927 u100 100),Z7496,(R u76 Z469 76)⟩,⟨(R u71 Z1174 71),Z5066,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2059,(R Z5478 u43 43),Z2059,Z2059⟩,⟨Z2888,Z6780,Z2888,Z2888⟩⟩,⟨⟨Z679,(R Z4267 u100 100),Z7770,Z679⟩,⟨Z1387,(R Z5161 u43 43),Z1387,Z1387⟩,⟨(R (R (R Z2267 u12 12) u43 43) u60 60),(R Z5656 u100 100),(R (R (R Z2267 u12 12) u43 43) u60 60),(R (R (R Z2267 u12 12) u43 43) u60 60)⟩,⟨Z3257,Z6898,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3569,Z7117,(R u7 (R u1 Z101 1) 7)⟩,⟨Z910,(R Z4612 u43 43),Z910,Z910⟩,⟨Z1732,Z5288,Z1732,Z1732⟩,⟨(R u121 Z2547 121),Z5774,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3776,Z7337,(R u71 Z327 71)⟩,⟨Z1062,Z4973,Z1062,Z1062⟩,⟨Z1937,Z5396,Z1937,Z1937⟩,⟨(R (R Z2770 u118 118) u125 125),Z6263,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z526 76),Z4107,Z7569,(R u76 Z526 76)⟩,⟨(R Z1230 u96 96),Z5087,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2112 121),Z5499,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2942 57),Z6809,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4327,Z7800,(R u7 Z719 7)⟩,⟨(R Z1472 u30 30),Z5182,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2332,(R (R Z5674 u43 43) u100 100),Z2332,Z2332⟩,⟨Z3352,Z6931,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3425,Z6979,(R u1 Z15 1)⟩,⟨(R u76 Z795 76),Z4419,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u32 Z1557 32),(R Z5213 u43 43),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2430,(R Z5699 u100 100),Z2430,Z2430⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3642,Z7218,(R u7 (R u1 Z206 1) 7)⟩,⟨Z952,Z4904,Z952,Z952⟩,⟨(R Z1790 u43 43),Z5322,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2634 u52 52),(R Z5802 u43 43),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z363 71),Z3828,Z7396,(R u71 Z363 71)⟩,⟨(R u94 Z1104 94),Z5018,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u7 Z1992 7),Z5427,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2839,Z6603,Z2839,Z2839⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4170,Z7614,(R (R u76 Z598 76) u92 92)⟩,⟨(R u121 Z1279 121),(R Z5127 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5541,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 Z3033 57),Z6852,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3470,Z7015,(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R Z4494 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1605,(R Z5251 u100 100),Z1605,Z1605⟩,⟨Z2454,(R Z5724 u43 43),Z2454,Z2454⟩⟩,⟨⟨Z292,Z3689,Z7265,Z292⟩,⟨(R u28 Z981 28),(R Z4925 u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1831,(R Z5359 u100 100),Z1831,Z1831⟩,⟨Z2658,Z5840,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z422 65),Z3875,Z7453,(R u65 Z422 65)⟩,⟨(R u7 Z1145 7),Z5046,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2033,(R Z5464 u43 43),Z2033,Z2033⟩,⟨Z2866,Z6733,Z2866,Z2866⟩⟩,⟨⟨Z649,(R Z4220 u43 43),Z7699,Z649⟩,⟨(R u28 Z1347 28),(R Z5148 u43 43),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2233,Z5568,Z2233,Z2233⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6885,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3524,Z7070,(R u65 Z64 65)⟩,⟨Z892,Z4587,Z892,Z892⟩,⟨(R u65 Z1700 65),Z5273,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5756 u43 43),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z3741,Z7300,(R u7 Z314 7)⟩,⟨Z1025,Z4952,Z1025,Z1025⟩,⟨Z1905,Z5381,Z1905,Z1905⟩,⟨Z2740,Z5987,Z2740,Z2740⟩⟩,⟨⟨(R u76 Z479 76),Z4060,Z7518,(R u76 Z479 76)⟩,⟨(R u32 Z1191 32),Z5070,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2076,Z5483,Z2076,Z2076⟩,⟨(R Z2902 u64 64),Z6786,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u94 Z686 94),(R Z4279 u43 43),Z7775,(R u94 Z686 94)⟩,⟨(R Z1391 u92 92),Z5166,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u124 (R u76 Z2278 76) 124),(R Z5660 u100 100),(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6912,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3586,Z7144,(R u71 (R u65 Z127 65) 71)⟩,⟨Z914,Z4639,Z914,Z914⟩,⟨Z1744,Z5295,Z1744,Z1744⟩,⟨Z2556,Z5779,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z331 71),Z3783,Z7342,(R u71 Z331 71)⟩,⟨Z1073,(R Z4992 u100 100),Z1073,Z1073⟩,⟨(R Z1950 u46 46),Z5400,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2780 62),Z6319,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z545,Z4124,Z7581,Z545⟩,⟨(R Z1234 u96 96),Z5092,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2121 121),Z5505,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2946 57),Z6813,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4339,Z7814,(R u7 Z725 7)⟩,⟨(R u94 Z1478 94),Z5187,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5679 u43 43) u100 100),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3359,Z6935,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3443,Z6987,(R u65 Z19 65)⟩,⟨(R Z808 u96 96),(R Z4472 u100 100),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1590,Z5219,Z1590,Z1590⟩,⟨Z2437,(R Z5706 u100 100),Z2437,Z2437⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3649,Z7224,(R u71 (R u65 Z232 65) 71)⟩,⟨Z964,(R Z4909 u100 100),Z964,Z964⟩,⟨(R Z1813 u100 100),(R Z5328 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2643 116),(R Z5807 u43 43),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z367 71),Z3832,Z7412,(R u71 Z367 71)⟩,⟨(R u94 Z1113 94),(R Z5025 u43 43),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u7 Z1997 7),(R (R Z5445 u43 43) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2851,Z6673,Z2851,Z2851⟩⟩,⟨⟨Z618,Z4176,Z7627,Z618⟩,⟨(R u28 Z1290 28),(R Z5131 u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5547,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z6858,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,Z7033,(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R Z4510 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5255 u100 100),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2472,Z5737,Z2472,Z2472⟩⟩,⟨⟨Z296,Z3707,Z7273,Z296⟩,⟨Z997,Z4932,Z997,Z997⟩,⟨Z1871,(R Z5364 u43 43),Z1871,Z1871⟩,⟨(R u124 (R u116 Z2694 116) 124),Z5846,(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩⟩,⟨⟨(R u65 Z430 65),Z3879,Z7458,(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),Z5053,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2044,Z5468,Z2044,Z2044⟩,⟨Z2873,Z6756,Z2873,Z2873⟩⟩,⟨⟨Z653,Z4239,Z7704,Z653⟩,⟨Z1358,Z5152,Z1358,Z1358⟩,⟨Z2237,Z5574,Z2237,Z2237⟩,⟨Z3231,Z6889,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,Z7075,(R u65 Z68 65)⟩,⟨Z901,(R Z4596 u43 43),Z901,Z901⟩,⟨Z1706,(R Z5278 u43 43),Z1706,Z1706⟩,⟨(R u57 Z2509 57),Z5762,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3757,Z7321,(R u71 Z318 71)⟩,⟨Z1044,(R Z4957 u43 43),Z1044,Z1044⟩,⟨Z1920,(R Z5385 u43 43),Z1920,Z1920⟩,⟨Z2745,Z6031,Z2745,Z2745⟩⟩,⟨⟨Z486,(R Z4076 u100 100),Z7536,Z486⟩,⟨(R u32 Z1200 32),Z5078,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2081 u100 100),Z5488,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u116 Z2911 116),Z6795,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u94 Z695 94),Z4294,Z7781,(R u94 Z695 94)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5172,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u124 (R u76 Z2287 76) 124),(R Z5665 u100 100),(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,⟨Z3319,Z6920,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3594,Z7154,(R Z163 u12 12)⟩,⟨Z924,Z4663,Z924,Z924⟩,⟨Z1757,Z5303,Z1757,Z1757⟩,⟨(R Z2584 u52 52),Z5785,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u7 Z335 7),Z3801,Z7348,(R u7 Z335 7)⟩,⟨Z1077,(R Z4996 u100 100),Z1077,Z1077⟩,⟨Z1963,Z5405,Z1963,Z1963⟩,⟨(R u62 Z2787 62),Z6457,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u76 Z577 76),Z4136,Z7587,(R u76 Z577 76)⟩,⟨(R u57 Z1244 57),Z5096,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2128 121),(R (R Z5523 u43 43) u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2956 121),Z6824,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z740 71),Z4358,Z7829,(R u71 Z740 71)⟩,⟨Z1487,(R Z5196 u100 100),Z1487,Z1487⟩,⟨(R Z2347 u125 125),(R Z5683 u100 100),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3376,Z6941,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3449,Z7001,(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R (R Z4477 u43 43) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1595,Z5227,Z1595,Z1595⟩,⟨Z2441,Z5712,Z2441,Z2441⟩⟩,⟨⟨Z268,Z3656,Z7241,Z268⟩,⟨Z969,Z4914,Z969,Z969⟩,⟨Z1817,Z5339,Z1817,Z1817⟩,⟨(R u116 Z2647 116),(R Z5813 u43 43),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z386,Z3840,Z7418,Z386⟩,⟨(R Z1125 u118 118),Z5032,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2013 71),(R Z5449 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2855,Z6705,Z2855,Z2855⟩⟩,⟨⟨Z629,Z4187,Z7655,Z629⟩,⟨(R u94 Z1320 94),(R Z5135 u100 100),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2220,(R Z5553 u43 43),Z2220,Z2220⟩,⟨(R u121 Z3058 121),Z6864,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,Z7055,(R u1 Z40 1)⟩,⟨Z875,Z4541,Z875,Z875⟩,⟨(R u1 Z1666 1),Z5262,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2479 u64 64),Z5742,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z3713,Z7286,(R u7 Z304 7)⟩,⟨(R u116 Z1003 116),(R Z4940 u100 100),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1894,Z5372,Z1894,Z1894⟩,⟨(R u124 (R u116 Z2701 116) 124),Z5853,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩⟩,⟨⟨Z447,Z3883,Z7469,Z447⟩,⟨(R u71 Z1167 71),(R Z5061 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2052,(R Z5474 u43 43),Z2052,Z2052⟩,⟨Z2877,Z6764,Z2877,Z2877⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4255,Z7713,(R (R Z675 u30 30) u46 46)⟩,⟨Z1381,(R Z5157 u43 43),Z1381,Z1381⟩,⟨Z2241,Z5583,Z2241,Z2241⟩,⟨(R Z3235 u64 64),Z6894,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3546,Z7090,Z87⟩,⟨Z905,(R Z4603 u43 43),Z905,Z905⟩,⟨Z1724,(R Z5282 u43 43),Z1724,Z1724⟩,⟨(R u121 Z2538 121),Z5769,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3761,Z7332,(R u71 Z322 71)⟩,⟨Z1053,Z4963,Z1053,Z1053⟩,⟨Z1924,Z5391,Z1924,Z1924⟩,⟨Z2764,Z6099,Z2764,Z2764⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4091,Z7548,(R (R Z517 u12 12) u43 43)⟩,⟨Z1220,Z5082,Z1220,Z1220⟩,⟨(R u57 Z2091 57),Z5494,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2938 57),Z6802,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4311,Z7791,(R u7 Z710 7)⟩,⟨Z1461,Z5177,Z1461,Z1461⟩,⟨(R Z2316 u46 46),(R Z5669 u100 100),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3326,Z6925,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3613,Z7173,(R u76 Z178 76)⟩,⟨Z941,Z4690,Z941,Z941⟩,⟨(R Z1761 u100 100),Z5311,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2590 116),(R Z5791 u43 43),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z339 7),Z3809,Z7364,(R u7 Z339 7)⟩,⟨Z1088,(R Z5001 u100 100),Z1088,Z1088⟩,⟨(R (R Z1975 u110 110) u118 118),Z5414,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2825,Z6513,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z585 76),(R Z4154 u43 43),Z7601,(R u76 Z585 76)⟩,⟨(R u57 Z1254 57),Z5101,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2151,(R Z5528 u100 100),Z2151,Z2151⟩,⟨(R u121 Z2963 121),Z6833,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4379,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5202,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2415,(R Z5689 u100 100),Z2415,Z2415⟩,⟨Z3385,Z6959,Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41854 ok41854)
