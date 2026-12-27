import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s23547 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026920777309929483) (lf 155653) (lf 155653)) (node (lf 102816082649251) (lf 9150485875051465343020) (lf 102816082649251) (lf 102816082649251)) (node (lf 182524098199620) (lf 7305793433487435923464) (lf 182524098199620) (lf 182524098199620)) (lf 2023635)) (node (node (lf 42333143932933) (lf 1117021359777448042) (lf 42333143932933) (lf 42333143932933)) (node (lf 12282388627) (lf 8043744286519220420662) (lf 12282388627) (lf 12282388627)) (node (lf 14564368595) (lf 891795196571336726) (lf 14564368595) (lf 14564368595)) (lf 3244303)) (node (node (lf 116558702723204) (lf 136349911810076) (lf 116558702723204) (lf 116558702723204)) (node (lf 855787295844221098) (lf 9150566955237920948296) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1810593) (lf 972878681561825336) (lf 1810593) (lf 1810593)) (lf 3473749)) (node (node (lf 10805829783) (lf 125356808634426) (lf 10805829783) (lf 10805829783)) (node (lf 117111478853827) (lf 134699302060040) (lf 117111478853827) (lf 117111478853827)) (lf 1630363545429098570) (lf 136348502523928))) (node (node (node (lf 1597579) (lf 1026930675263766600) (lf 1597579) (lf 1597579)) (node (lf 130304007577771) (lf 8486322028001467220020) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731147) (lf 7969669056758351577100) (lf 7449731147) (lf 7449731147)) (lf 7986667575)) (node (node (lf 1187975) (lf 954857684640038936) (lf 1187975) (lf 1187975)) (node (lf 9002857885867424759972) (lf 7896107285733515526202) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 972895731106496662) (lf 7969822190140798730272) (lf 972895731106496662) (lf 972895731106496662)) (lf 3277089)) (node (node (lf 18143619768329) (lf 8486403079600620503068) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819325103) (lf 9150611993433217990732) (lf 12819325103) (lf 12819325103)) (lf 15772442787) (lf 3424613)) (node (node (lf 2885984291) (lf 126457528238156) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167501956) (lf 1103500666968145956) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 16175177963) (lf 11543085067))) (node (node (node (lf 11074117765) (lf 1080976070084001868) (lf 11074117765) (lf 11074117765)) (node (lf 3288719399) (lf 8855355988668131672116) (lf 3288719399) (lf 3288719399)) (node (lf 1679505) (lf 765688909446594572) (lf 1679505) (lf 1679505)) (lf 136905708437720)) (node (node (lf 3288473613) (lf 918844280247222296) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 9150566947541339553850) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384981) (lf 891802892481642532) (lf 14564384981) (lf 14564384981)) (lf 3391797)) (node (node (lf 120407060603027) (lf 117659287601196) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819308721) (lf 8855491114249139077204) (lf 12819308721) (lf 12819308721)) (lf 65428391796839) (lf 3359091)) (node (node (lf 55528894341157) (lf 136353804124246) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 5903588682303826657288) (lf 1646665) (lf 1646665)) (lf 132507192090799) (lf 15435874315))) (node (node (node (lf 9740205138888510980100) (lf 1026940568519524363) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702701) (lf 9150422830154240180278) (lf 11879702701) (lf 11879702701)) (node (lf 14430150867) (lf 6789149499130388987926) (lf 14430150867) (lf 14430150867)) (lf 991345)) (node (node (lf 1269907) (lf 1080981565829988376) (lf 1269907) (lf 1269907)) (node (lf 1405154423445291032) (lf 7896161336625625464904) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 120960977551514) (lf 972870984980430890) (lf 120960977551514) (lf 120960977551514)) (lf 3547567)) (node (node (lf 10537361549) (lf 128654940913716) (lf 10537361549) (lf 10537361549)) (node (lf 13624713411) (lf 8855473108646722584676) (lf 13624713411) (lf 13624713411)) (lf 1071983720075411622) (lf 9059893259)) (node (node (lf 1368103) (lf 7379508371979579588652) (lf 1368103) (lf 1368103)) (node (lf 14564270217) (lf 6272631650169745866760) (lf 14564270217) (lf 14564270217)) (lf 132507192107185) (lf 1116987274916986924)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116992772475125814) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633913991695816810634) (lf 9150539918246993887276) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14832738507) (lf 7453376393276635529224) (lf 14832738507) (lf 14832738507)) (lf 1728691)) (node (node (lf 81000834017446539126980612) (lf 12482723864) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 8486484158687564480566) (lf 1482805) (lf 1482805)) (node (lf 14564368581) (lf 6493992588950267789338) (lf 14564368581) (lf 14564368581)) (lf 3227927)) (node (node (lf 116560313417860) (lf 7379508363183486566428) (lf 116560313417860) (lf 116560313417860)) (node (lf 1548475) (lf 9150611991234194735176) (lf 1548475) (lf 1548475)) (node (lf 6913040483) (lf 891820484667686980) (lf 6913040483) (lf 6913040483)) (lf 3408215)) (node (node (lf 12819095703) (lf 112163608428616) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182403) (lf 1103483073842315286) (lf 125908377182403) (lf 125908377182403)) (lf 131407546245347) (lf 819740903416971292))) (node (node (node (lf 7158066364012550996100) (lf 1080973871060746312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 8412553066105004310580) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695943) (lf 6272586616372495335436) (lf 1695943) (lf 1695943)) (lf 16712130743)) (node (node (lf 1302667) (lf 954862082686615576) (lf 1302667) (lf 1302667)) (node (lf 30239992635415) (lf 8633977048683239768122) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108003719927611542) (lf 882793494203629600) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260711)) (node (node (lf 48929945346057) (lf 9150503880653881835548) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819292319) (lf 9150666036628746534988) (lf 12819292319) (lf 12819292319)) (lf 1603338648727339044) (lf 3408231)) (node (node (lf 11208532131) (lf 117661971955796) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 1103500667370799146) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175177957) (lf 12214919222))) (node (node (node (lf 13221798021) (lf 1026937272333533268) (lf 13221798021) (lf 13221798021)) (node (lf 11879702695) (lf 8855392017465150701620) (lf 11879702695) (lf 11879702695)) (node (lf 16174882961) (lf 828739304229896204) (lf 16174882961) (lf 16174882961)) (lf 2007277)) (node (node (lf 9731940489) (lf 1026930672914726936) (lf 9731940489) (lf 9731940489)) (node (lf 105015642742935) (lf 9150620990736868098106) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 855775195645329446) (lf 16711885013) (lf 16711885013)) (lf 3522869)) (node (node (lf 6862900449933387776138) (lf 128654404042796) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685090977) (lf 9150566962934502342742) (lf 12685090977) (lf 12685090977)) (lf 56631493189671) (lf 3506547)) (node (node (lf 125905692565667) (lf 136354072559706) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745223) (lf 7305541231908302716936) (lf 57730333745223) (lf 57730333745223)) (lf 16175194287) (lf 16107266160))) (node (node (node (lf 109960827576454) (lf 1117012563684425818) (lf 109960827576454) (lf 109960827576454)) (node (lf 16174686353) (lf 8043681236124437119030) (lf 16174686353) (lf 16174686353)) (node (lf 14698602707) (lf 7231952421693516349462) (lf 14698602707) (lf 14698602707)) (lf 3326211)) (node (node (lf 12013723795) (lf 1080989262411497496) (lf 12013723795) (lf 12013723795)) (node (lf 16711622837) (lf 8634031099575349706824) (lf 16711622837) (lf 16711622837)) (node (lf 14832853197) (lf 882802290967740464) (lf 14832853197) (lf 14832853197)) (lf 3408201)) (node (node (lf 14832378013) (lf 109963377180726) (lf 14832378013) (lf 14832378013)) (node (lf 14161600707) (lf 9150666049822886068324) (lf 14161600707) (lf 14161600707)) (lf 62129454243941) (lf 136348502523915)) (node (node (lf 1035923583015338118) (lf 7379517379178834346028) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 7231871349203642138632) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974947) (lf 954862082686615563)))) (node (node (node (node (lf 1335429) (lf 1116994971498381370) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 8855473077860397006892) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 8781541966586139164680) (lf 112713566560397) (lf 112713566560397)) (lf 2007253)) (node (node (lf 112711552966797) (lf 14362001432) (lf 112711552966797) (lf 112711552966797)) (node (lf 169328347856932) (lf 8855464076158700388406) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232775720983) (lf 6789167515727921758234) (lf 52232775720983) (lf 52232775720983)) (lf 3522841)) (node (node (lf 84023517546408279781031942) (lf 7379517370382741323804) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1548469) (lf 8855491107652069310536) (lf 1548469) (lf 1548469)) (node (lf 15504023779) (lf 8781560013969997512772) (lf 15504023779) (lf 15504023779)) (lf 3473755)) (node (node (lf 10805829789) (lf 125357748158536) (lf 10805829789) (lf 10805829789)) (node (lf 125908377247941) (lf 1103472079396962336) (lf 125908377247941) (lf 125908377247941)) (lf 131407411962027) (lf 963856087935844363))) (node (node (node (lf 4630585349) (lf 963882479503720524) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 7822320306140008218676) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 7969687071156861091852) (lf 16040714439) (lf 16040714439)) (lf 16577781975)) (node (node (lf 1433735) (lf 1116991671687872536) (lf 1433735) (lf 1433735)) (node (lf 93696104730989123407855654) (lf 9150503897146556252218) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603545) (lf 7453250307880231714852) (lf 48934106603545) (lf 48934106603545)) (lf 3375405)) (node (node (lf 48932092911641) (lf 8855473069064303984668) (lf 48932092911641) (lf 48932092911641)) (node (lf 12819325111) (lf 8855401042256591503444) (lf 12819325111) (lf 12819325111)) (lf 130307497681061) (lf 3391851)) (node (node (lf 11476983971) (lf 128657088397396) (lf 11476983971) (lf 11476983971)) (node (lf 127007486189767) (lf 1103490773510832196) (lf 127007486189767) (lf 127007486189767)) (lf 15906676909) (lf 13422878792))) (node (node (node (lf 319495) (lf 1080980468130512980) (lf 319495) (lf 319495)) (node (lf 12819226795) (lf 8412697181293080428596) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 972854492306014220) (lf 5839167571) (lf 5839167571)) (lf 1941693)) (node (node (lf 10805715081) (lf 1117002666804314136) (lf 10805715081) (lf 10805715081)) (node (lf 9076626847213796245654) (lf 7822338331533634011208) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 972868785957175334) (lf 1794139) (lf 1794139)) (lf 3277113)) (node (node (lf 8043618172539877081226) (lf 102266661453876) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466222612640) (lf 9150621006130030886998) (lf 104466222612640) (lf 104466222612640)) (lf 108203214782563847118798886) (lf 3408249)) (node (node (lf 125905692565637) (lf 136354743648356) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 7231799291609604079624) (lf 48933166948361) (lf 48933166948361)) (lf 16040943791) (lf 16644137080))) (node (node (node (lf 352267) (lf 1080989264223535204) (lf 352267) (lf 352267)) (node (lf 3959857203) (lf 8855337975369133785142) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 855766399552307222) (lf 14698569875) (lf 14698569875)) (lf 3227913)) (node (node (lf 12147990675) (lf 1080992560946429976) (lf 12147990675) (lf 12147990675)) (node (lf 32439015923739) (lf 8412679177889687191624) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810589) (lf 882806689014251576) (lf 1810589) (lf 1810589)) (lf 3391821)) (node (node (lf 8117414157133615939724) (lf 126456051843126) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8338874188302428700867) (lf 1103464381204840456) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 62129454243913) (lf 94560952975371)) (node (node (lf 58827831877675) (lf 8855274919476792344620) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314784459) (lf 7305676339897124077576) (lf 129207314784459) (lf 129207314784459)) (lf 811059) (lf 1080962874132037639)))) (node (node (node (node (lf 1335431) (lf 954873077803057163) (lf 1335431) (lf 1335431)) (node (lf 1351106279510458404) (lf 7527091336166825705524) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14832738445) (lf 74773770780680) (lf 14832738445) (lf 14832738445)) (lf 8121147479)) (node (node (lf 7527046286980976582794) (lf 15704342552) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12148170917) (lf 8855491097756464660534) (lf 12148170917) (lf 12148170917)) (node (lf 103367511405016791359471638) (lf 891797395594592282) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3473693)) (node (node (lf 963857191810515078) (lf 7527172387765978988572) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12685058205) (lf 9150539935839179931724) (lf 12685058205) (lf 12685058205)) (node (lf 15772475619) (lf 1071964470836527172) (lf 15772475619) (lf 15772475619)) (lf 3342687)) (node (node (lf 10805813393) (lf 136352864600136) (lf 10805813393) (lf 10805813393)) (node (lf 7822338331541218279556) (lf 1103475378200330276) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1071986469458690218) (lf 1053928084040663068))) (node (node (node (lf 1122437) (lf 1026932871938015243) (lf 1122437) (lf 1122437)) (node (lf 8707709976289488486540) (lf 8486403092794760036404) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16174932169) (lf 738667311682322444) (lf 16174932169) (lf 16174932169)) (lf 8121147497)) (node (node (lf 1695919) (lf 1080963973643681816) (lf 1695919) (lf 1695919)) (node (lf 93696104730988573316399126) (lf 8412679170193105797178) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526426865737) (lf 792723701350400036) (lf 66526426865737) (lf 66526426865737)) (lf 3522861)) (node (node (lf 50031738724379) (lf 102266124582956) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292319) (lf 8855464092651374805076) (lf 12819292319) (lf 12819292319)) (lf 1099008066820260004) (lf 3539307)) (node (node (lf 15235113123) (lf 125358687682646) (lf 15235113123) (lf 15235113123)) (node (lf 8486430125394151096454) (lf 134703462809670) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129856929895) (lf 14362435670))) (node (node (node (lf 1368199) (lf 1026938369496236043) (lf 1368199) (lf 1368199)) (node (lf 16040583343) (lf 9150639001836842729524) (lf 16040583343) (lf 16040583343)) (node (lf 5839151171) (lf 7231844335302459260950) (lf 5839151171) (lf 5839151171)) (lf 2015470)) (node (node (lf 1319057) (lf 1035944469373550616) (lf 1319057) (lf 1319057)) (node (lf 31339772813337) (lf 8486421118188385828936) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733373595) (lf 7453340383171314171946) (lf 121510733373595) (lf 121510733373595)) (lf 3473723)) (node (node (lf 156132798865434) (lf 117659824472116) (lf 156132798865434) (lf 156132798865434)) (node (lf 4765294659) (lf 8855464095949909688410) (lf 4765294659) (lf 4765294659)) (lf 135805726941383) (lf 3187075)) (node (node (lf 1026915284114751620) (lf 131957099724906) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512069) (lf 7231844327605877866504) (lf 13490512069) (lf 13490512069)) (lf 1974385) (lf 1053936877918584843))) (node (node (node (lf 1400971) (lf 1117019160754192486) (lf 1400971) (lf 1400971)) (node (lf 12550840499) (lf 7896161326730020814902) (lf 12550840499) (lf 12550840499)) (node (lf 186922882998354) (lf 882787996645490710) (lf 186922882998354) (lf 186922882998354)) (lf 3244301)) (node (node (lf 14295474309) (lf 109961632350236) (lf 14295474309) (lf 14295474309)) (node (lf 105016045559979) (lf 9150548940839411433544) (lf 105016045559979) (lf 105016045559979)) (node (lf 12913148743045081579550) (lf 891813888269008952) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3539277)) (node (node (lf 6375612447) (lf 109963645616186) (lf 6375612447) (lf 6375612447)) (node (lf 55530505183301) (lf 1103483072902791176) (lf 55530505183301) (lf 55530505183301)) (lf 66527500738633) (lf 116553869885451)) (node (node (lf 96218878664867) (lf 8043681230626878980140) (lf 96218878664867) (lf 96218878664867)) (node (lf 8634058124478226456714) (lf 7305739390291907379208) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2007267) (lf 900819990092513334))))) (node (node (node (node (node (lf 286725) (lf 1053942377691824182) (lf 286725) (lf 286725)) (node (lf 129205167022243) (lf 9150503889449974857772) (lf 129205167022243) (lf 129205167022243)) (node (lf 182524098199564) (lf 7969876220142187741192) (lf 182524098199564) (lf 182524098199564)) (lf 2023603)) (node (node (lf 42334217805837) (lf 11543085080) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824099) (lf 8486466144289054965814) (lf 12550824099) (lf 12550824099)) (node (lf 121510330785989) (lf 7969903249436533407766) (lf 121510330785989) (lf 121510330785989)) (lf 3293455)) (node (node (lf 116560313417874) (lf 7379472334386467536924) (lf 116560313417874) (lf 116560313417874)) (node (lf 855787295844221082) (lf 8486529204579442917448) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1777825) (lf 882809987549134910) (lf 1777825) (lf 1777825)) (lf 3490133)) (node (node (lf 12819112095) (lf 126456320278586) (lf 12819112095) (lf 12819112095)) (node (lf 125907571876035) (lf 134699570495500) (lf 125907571876035) (lf 125907571876035)) (lf 1630363545429098538) (lf 10470121500))) (node (node (node (lf 1335443) (lf 1026930672914726923) (lf 1335443) (lf 1335443)) (node (lf 103915460059301) (lf 8855256909476329340980) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989319) (lf 675616916899020812) (lf 6375989319) (lf 6375989319)) (lf 2040055)) (node (node (lf 1302673) (lf 1080958476085461016) (lf 1302673) (lf 1302673)) (node (lf 34638441930791) (lf 8043681238323460374586) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108004270019068054) (lf 828750299346173984) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3195173)) (node (node (lf 31338296188951) (lf 8633977032190565351452) (lf 31338296188951) (lf 31338296188951)) (node (lf 12819325087) (lf 8855473095452583051340) (lf 12819325087) (lf 12819325087)) (lf 1876069) (lf 3457381)) (node (node (lf 2886000675) (lf 128656551526476) (lf 2886000675) (lf 2886000675)) (node (lf 56630151028807) (lf 134701181108260) (lf 56630151028807) (lf 56630151028807)) (lf 15906726117) (lf 11543863340))) (node (node (node (lf 13221601413) (lf 1117004865827602443) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 9150503893848021368884) (lf 3154468903) (lf 3154468903)) (node (lf 16174915729) (lf 7969786150348663422988) (lf 16174915729) (lf 16174915729)) (lf 136905708437688)) (node (node (lf 2214731785) (lf 954873077803057176) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669463) (lf 8855464078357723643962) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384969) (lf 972867686445547556) (lf 14564384969) (lf 14564384969)) (lf 3424565)) (node (node (lf 120409073885339) (lf 119858310889516) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819308705) (lf 9150666041026793046100) (lf 12819308705) (lf 12819308705)) (lf 61029942616103) (lf 3391859)) (node (node (lf 55528357404677) (lf 125358956118106) (lf 55528357404677) (lf 55528357404677)) (node (lf 48933166964805) (lf 6051162634893771505672) (lf 48933166964805) (lf 48933166964805)) (lf 16175194343) (lf 15704612970))) (node (node (node (lf 79174032212100) (lf 1053962168901124186) (lf 79174032212100) (lf 79174032212100)) (node (lf 16174686383) (lf 7527172402059630149686) (lf 16174686383) (lf 16174686383)) (node (lf 14698586323) (lf 747680008495218710) (lf 14698586323) (lf 14698586323)) (lf 3195139)) (node (node (lf 1466515) (lf 1117010363385823256) (lf 1466515) (lf 1466515)) (node (lf 12416639157) (lf 8043735289215570313288) (lf 12416639157) (lf 12416639157)) (node (lf 990912328639266970) (lf 828759095439196208) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227975)) (node (node (lf 12684861595) (lf 131953475846196) (lf 12684861595) (lf 12684861595)) (node (lf 14161584323) (lf 9150621013826612281444) (lf 14161584323) (lf 14161584323)) (lf 1108012517094375590) (lf 109960223064075)) (node (node (lf 10846928735012479320070) (lf 8412526040109193527340) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 972888033719779464) (lf 6493992579054663139336) (lf 972888033719779464) (lf 972888033719779464)) (lf 16175194289) (lf 819754097556504628)))) (node (node (node (node (lf 1106053) (lf 1026922976333217803) (lf 1106053) (lf 1106053)) (node (lf 8633913990596238000266) (lf 8855401020266358947884) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15906480331) (lf 7969885227341442498568) (lf 15906480331) (lf 15906480331)) (lf 1108019663920054450)) (node (node (lf 95118293082253) (lf 13422362648) (lf 95118293082253) (lf 95118293082253)) (node (lf 1387139475112869924) (lf 8855419040162426601526) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14832804037) (lf 6789140494130157486106) (lf 14832804037) (lf 14832804037)) (lf 3293463)) (node (node (lf 47832447000599) (lf 8412526031313100505116) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107381) (lf 8634112164368642523208) (lf 12685107381) (lf 12685107381)) (node (lf 7181475939) (lf 891820485338775620) (lf 7181475939) (lf 7181475939)) (lf 3359067)) (node (node (lf 1318945) (lf 116561655005256) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 1103489670912180246) (lf 125907840344261) (lf 125907840344261)) (lf 131407546245323) (lf 918820090991050763))) (node (node (node (lf 1089541) (lf 1117002666804314123) (lf 1089541) (lf 1089541)) (node (lf 130304007577765) (lf 8855274923874838855732) (lf 130304007577765) (lf 130304007577765)) (node (lf 1958095) (lf 6493947545257412608012) (lf 1958095) (lf 1958095)) (lf 2023655)) (node (node (lf 1433739) (lf 963869282075574296) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 8855337977568157040698) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 882793494874718240) (lf 1777753) (lf 1777753)) (lf 3309863)) (node (node (lf 48932092846103) (lf 9150539909450900865052) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564855) (lf 8043744303011894837332) (lf 1564855) (lf 1564855)) (lf 1603336999258325028) (lf 3424615)) (node (node (lf 11476967587) (lf 119860995244116) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 134701583761450) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16175177933) (lf 12214255627))) (node (node (node (lf 1105927) (lf 1026937269984591883) (lf 1105927) (lf 1105927)) (node (lf 12819243183) (lf 8412679166894570913844) (lf 12819243183) (lf 12819243183)) (node (lf 1974417) (lf 7969876222341210996748) (lf 1974417) (lf 1974417)) (lf 2007261)) (node (node (lf 10805715085) (lf 1035937872303685656) (lf 10805715085) (lf 10805715085)) (node (lf 7010591510958326464662) (lf 8855491099955487916090) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762026697) (lf 7305793449980110340134) (lf 136903762026697) (lf 136903762026697)) (lf 3359031)) (node (node (lf 8043492070650799079562) (lf 131952938975276) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685025441) (lf 8855464093750886432854) (lf 12685025441) (lf 12685025441)) (lf 65428391780423) (lf 3539315)) (node (node (lf 125906229436579) (lf 126459138850916) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166964745) (lf 630578721601978376) (lf 48933166964745) (lf 48933166964745)) (lf 16040943847) (lf 16643981319))) (node (node (node (lf 109960827576452) (lf 1035953267681312868) (lf 109960827576452) (lf 109960827576452)) (node (lf 1080961229026328720) (lf 8412616117599299239990) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134467) (lf 7305739397988488773654) (lf 14430134467) (lf 14430134467)) (lf 3547567)) (node (node (lf 14161207443) (lf 1117018059967332376) (lf 14161207443) (lf 14161207443)) (node (lf 136351858475188) (lf 8855392028460266979400) (lf 136351858475188) (lf 136351858475188)) (node (lf 14832853149) (lf 909823888060923952) (lf 14832853149) (lf 14832853149)) (lf 3457353)) (node (node (lf 121506840682637) (lf 116560447045686) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235342531) (lf 8855491124144743727206) (lf 15235342531) (lf 15235342531)) (lf 66527500755045) (lf 85763786211339)) (node (node (lf 1035927981531652230) (lf 8855256905078282829868) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416455883) (lf 7305658325498614562824) (lf 120410416455883) (lf 120410416455883)) (lf 974931) (lf 963869282075574283)))) (node (node (node (node (lf 1597573) (lf 918844284206678088) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 8855491092258906521644) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832738501) (lf 909801898499457032) (lf 14832738501) (lf 14832738501)) (lf 2007221)) (node (node (lf 6346382602072256233604) (lf 14630469656) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 169328549208100) (lf 9150611981338590085174) (lf 169328549208100) (lf 169328549208100)) (node (lf 48934106488855) (lf 7453250302382673575962) (lf 48934106488855) (lf 48934106488855)) (lf 3375389)) (node (node (lf 100615985488019) (lf 8855256896282189807644) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548461) (lf 9150639012831959007304) (lf 1548461) (lf 1548461)) (node (lf 15772459235) (lf 972885277960503364) (lf 15772459235) (lf 15772459235)) (lf 3490139)) (node (node (lf 10805829789) (lf 126457259802696) (lf 10805829789) (lf 10805829789)) (node (lf 125907840311429) (lf 1103483074513403936) (lf 125907840311429) (lf 125907840311429)) (lf 131407411765419) (lf 981870486713761803))) (node (node (node (lf 2483134469) (lf 963882476215304203) (lf 2483134469) (lf 2483134469)) (node (lf 6936768500368374268044) (lf 7896107282434980642868) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695949) (lf 6272631652368769122316) (lf 1695949) (lf 1695949)) (lf 16577781943)) (node (node (lf 1695879) (lf 900819985864507416) (lf 1695879) (lf 1695879)) (node (lf 93696104730989123407855638) (lf 8412670162993851039802) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882121) (lf 7969759141945038684196) (lf 66526426882121) (lf 66526426882121)) (lf 3440941)) (node (node (lf 48932092846089) (lf 8855491083462813499420) (lf 48932092846089) (lf 48932092846089)) (node (lf 12819325103) (lf 9150548947436481200212) (lf 12819325103) (lf 12819325103)) (lf 125909316706469) (lf 3441003)) (node (node (lf 12013854883) (lf 131955623329876) (lf 12013854883) (lf 12013854883)) (node (lf 127008023060679) (lf 1103500669115629636) (lf 127008023060679) (lf 127008023060679)) (lf 15906480301) (lf 13690830859))) (node (node (node (lf 581639) (lf 1117009263874179079) (lf 581639) (lf 581639)) (node (lf 16040452267) (lf 8855419039062914973748) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 6272586621870053474326) (lf 6107603027) (lf 6107603027)) (lf 1810621)) (node (node (lf 11879456905) (lf 1117004865827602456) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651826838) (lf 7896125307828606435400) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909840411) (lf 7969786166841337839658) (lf 52232909840411) (lf 52232909840411)) (lf 3359035)) (node (node (lf 1286173) (lf 109963242962996) (lf 1286173) (lf 1286173)) (node (lf 104466222547104) (lf 8855491115348650704982) (lf 104466222547104) (lf 104466222547104)) (lf 131407143526599) (lf 3449251)) (node (node (lf 125906229436549) (lf 128658296356966) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259970569) (lf 7969669054559328321544) (lf 57729259970569) (lf 57729259970569)) (lf 16040911055) (lf 918828887084204043))) (node (node (node (lf 614411) (lf 1117018059967332363) (lf 614411) (lf 614411)) (node (lf 3959873587) (lf 9150485880549023481910) (lf 3959873587) (lf 3959873587)) (node (lf 8043744303020015894674) (lf 7305793441184017317910) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293449)) (node (node (lf 14295474323) (lf 1117024657037197336) (lf 14295474323) (lf 14295474323)) (node (lf 1414164371814629418) (lf 8486466154184659615816) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832804045) (lf 8781532985775163473976) (lf 14832804045) (lf 14832804045)) (lf 3440973)) (node (node (lf 2214846491) (lf 128655075131446) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 1103469878763061256) (lf 1613893) (lf 1613893)) (lf 66527500755017) (lf 109960223064088)) (node (node (lf 58827831894059) (lf 7527172396562072010796) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314768067) (lf 7305703361494888349704) (lf 129207314768067) (lf 129207314768067)) (lf 679987) (lf 1080962874132037643)))) (node (node (node (node (lf 1597575) (lf 954873081494143048) (lf 1597575) (lf 1597575)) (node (lf 1351104630041640972) (lf 7896026217641687826484) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15906480269) (lf 1071931485487693832) (lf 15906480269) (lf 15906480269)) (lf 8121147447)) (node (node (lf 7527046286980775231620) (lf 16107044888) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12685090997) (lf 9150666024534118629430) (lf 12685090997) (lf 12685090997)) (node (lf 119311441748119) (lf 972862188887408666) (lf 119311441748119) (lf 119311441748119)) (lf 3490077)) (node (node (lf 963870385950048390) (lf 7822320292945868685340) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12684992669) (lf 9150548943038434689100) (lf 12684992669) (lf 12684992669)) (node (lf 15504007363) (lf 972886377472131142) (lf 15504007363) (lf 15504007363)) (lf 3514795)) (node (node (lf 1319069) (lf 116561923440716) (lf 1319069) (lf 1319069)) (node (lf 8412634141899923931268) (lf 1103483074781839396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1071986469458493610) (lf 1080949679992307723))) (node (node (node (lf 11074084997) (lf 1053954470104891403) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 8855337974269622157364) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1974479) (lf 6789167508031340363788) (lf 1974479) (lf 1974479)) (lf 8121032793)) (node (node (lf 7600842271574581133446) (lf 1116992771199516696) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091751) (lf 8855401027962940342330) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972287513) (lf 828752498369429540) (lf 48933972287513) (lf 48933972287513)) (lf 3211569)) (node (node (lf 102815008792731) (lf 109962706092076) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819341497) (lf 9150611997831264501844) (lf 12819341497) (lf 12819341497)) (lf 1099004218327990436) (lf 3285391)) (node (node (lf 8338730055520019054755) (lf 126458199326806) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466154191170060422) (lf 134703731245130) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 110620845065368920025317422) (lf 14630871130))) (node (node (node (lf 1630343) (lf 1035945571099918422) (lf 1630343) (lf 1630343)) (node (lf 1450033) (lf 9150666023434607001652) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 7969714098252183502870) (lf 5839151123) (lf 5839151123)) (lf 16510730430)) (node (node (lf 1450129) (lf 1117009263874179096) (lf 1450129) (lf 1450129)) (node (lf 66524279136309) (lf 8633995070778330677320) (lf 66524279136309) (lf 66524279136309)) (node (lf 120410684874907) (lf 7969876238833885413418) (lf 120410684874907) (lf 120410684874907)) (lf 3506491)) (node (node (lf 1279039888305635340) (lf 119858847760436) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5570617411) (lf 8855473103149164445786) (lf 5570617411) (lf 5570617411)) (lf 135805726941351) (lf 3219847)) (node (node (lf 1026919682161262724) (lf 136355146301546) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 119310502125765) (lf 7305631303900850290696) (lf 119310502125765) (lf 119310502125765)) (lf 7584211049) (lf 1080958476085461003))) (node (node (node (lf 1663115) (lf 1080992560946429963) (lf 1663115) (lf 1663115)) (node (lf 12148170915) (lf 8486457137089800208438) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522516036) (lf 882787997316579350) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3260685)) (node (node (lf 14295670941) (lf 125354795368476) (lf 14295670941) (lf 14295670941)) (node (lf 105015911276715) (lf 8412697192288196706376) (lf 105015911276715) (lf 105015911276715)) (node (lf 1576312102153994270) (lf 8781541992974418231352) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3375445)) (node (node (lf 2080595991) (lf 112162668904506) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 1103489669972656136) (lf 55531042054213) (lf 55531042054213)) (lf 66528037642313) (lf 117656804573208)) (node (node (lf 102816082665643) (lf 8486403088396713525292) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058124478159274122) (lf 7969822176946659196936) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2007251) (lf 918834388870463542))))) (node (node (node (node (node (lf 286739) (lf 1080963975187660854) (lf 286739) (lf 286739)) (node (lf 6862972516324592599178) (lf 8634031084182186917932) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495237412451287052) (lf 882780300064096264) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1859795)) (node (node (lf 80999653353768227677749252) (lf 12080021528) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824083) (lf 8855401025763917086774) (lf 12550824083) (lf 12550824083)) (node (lf 14295916741) (lf 972859989864153110) (lf 14295916741) (lf 14295916741)) (lf 3326223)) (node (node (lf 116560313335940) (lf 9150359765465805717532) (lf 116560313335940) (lf 116560313335940)) (node (lf 855787295844155546) (lf 8634103157169387765832) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14765719712) (lf 972881980096708670) (lf 14765719712) (lf 14765719712)) (lf 3539285)) (node (node (lf 10671579287) (lf 131953878499386) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 1103469879702585366) (lf 117111747289283) (lf 117111747289283)) (lf 1630363545428901930) (lf 774704900767711243))) (node (node (node (lf 1597587) (lf 1026930675532202056) (lf 1597587) (lf 1597587)) (node (lf 130303739125925) (lf 9150404814656219037748) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449862223) (lf 6051225687487578062860) (lf 7449862223) (lf 7449862223)) (lf 16712130791)) (node (node (lf 1433745) (lf 1116987273641295896) (lf 1433745) (lf 1433745)) (node (lf 34638441930775) (lf 8412616119798322495546) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076770979996205891734) (lf 7305793446681575456800) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211559)) (node (node (lf 48930482233367) (lf 8855337961075482624028) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564859) (lf 9150621000632472748108) (lf 1564859) (lf 1564859)) (lf 57731139018789) (lf 3506533)) (node (node (lf 3422871587) (lf 131955086458956) (lf 3422871587) (lf 3422871587)) (node (lf 56630687899719) (lf 1103489672254357546) (lf 56630687899719) (lf 56630687899719)) (lf 15906726093) (lf 12080021515))) (node (node (node (lf 1351813) (lf 1117004867103031372) (lf 1351813) (lf 1351813)) (node (lf 7449468967) (lf 7896161325630509187124) (lf 7449468967) (lf 7449468967)) (node (lf 1974473) (lf 792710507210866700) (lf 1974473) (lf 1974473)) (lf 1121531563521802424)) (node (node (lf 3288473609) (lf 963880277192015896) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841255) (lf 9150611983537613340730) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885015) (lf 7453250308979743342630) (lf 16711885015) (lf 16711885015)) (lf 3473717)) (node (node (lf 120409073901723) (lf 125355869110316) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819243169) (lf 8412697199984778100822) (lf 12819243169) (lf 12819243169)) (lf 57731273252903) (lf 3424627)) (node (node (lf 10773132750418740527108) (lf 126458467762266) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259987013) (lf 6272523563778688778248) (lf 57729259987013) (lf 57729259987013)) (lf 132507192058063) (lf 16107233392))) (node (node (node (lf 900799099506311300) (lf 1080983764853276683) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879686289) (lf 7822320307239519846454) (lf 11879686289) (lf 11879686289)) (node (lf 14295916739) (lf 7453250300183650320406) (lf 14295916739) (lf 14295916739)) (lf 3227907)) (node (node (lf 1728659) (lf 1080983764853276696) (lf 1728659) (lf 1728659)) (node (lf 136901614297269) (lf 8412670170690432434248) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810651) (lf 7453367408067613327408) (lf 1810651) (lf 1810651)) (lf 3293511)) (node (node (lf 10805813389) (lf 136351522422836) (lf 10805813389) (lf 10805813389)) (node (lf 15235326147) (lf 8855491123045232099428) (lf 15235326147) (lf 15235326147)) (lf 1108016365720617126) (lf 117656804573195)) (node (node (lf 10847144907794593103878) (lf 8855247897879028072492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 6789140484234552836104) (lf 1663051) (lf 1663051)) (lf 16175177905) (lf 900818890580885556)))) (node (node (node (node (lf 1138821) (lf 1053944574500093963) (lf 1138821) (lf 1138821)) (node (lf 8633913991695749628042) (lf 9150548925446248644652) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13758980237) (lf 891787499318853640) (lf 13758980237) (lf 13758980237)) (lf 2040053)) (node (node (lf 112710479126669) (lf 13690830872) (lf 112710479126669) (lf 112710479126669)) (node (lf 169328549208114) (lf 9150566945342316298294) (lf 169328549208114) (lf 169328549208114)) (node (lf 9003002018649834406084) (lf 738675008263716890) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326231)) (node (node (lf 84022336846697872777953286) (lf 8855247889082935050268) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685107373) (lf 8855473093253559795784) (lf 12685107373) (lf 12685107373)) (node (lf 6778806339) (lf 8781541999571487998020) (lf 6778806339) (lf 6778806339)) (lf 3391835)) (node (node (lf 10625473221738958618640) (lf 117661166649416) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125908377215173) (lf 134700241584150) (lf 125908377215173) (lf 125908377215173)) (lf 130307900137643) (lf 918820095219302428))) (node (node (node (lf 872488965) (lf 1117002668079775816) (lf 872488965) (lf 872488965)) (node (lf 130304007577741) (lf 9150422829054728552500) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 6789095450437302304780) (lf 13893198023) (lf 13893198023)) (lf 2023639)) (node (node (lf 1695883) (lf 1026919677798285336) (lf 1695883) (lf 1695883)) (node (lf 65424633159703) (lf 9150485882748046737466) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603593) (lf 891800694129475616) (lf 48934106603593) (lf 48934106603593)) (lf 3326247)) (node (node (lf 31338296188937) (lf 9150548916650155622428) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564847) (lf 8412679184486756958292) (lf 1564847) (lf 1564847)) (lf 1603338648727093284) (lf 3457383)) (node (node (lf 12013838499) (lf 125358553464916) (lf 12013838499) (lf 12013838499)) (node (lf 127007083520195) (lf 1103483075587145776) (lf 127007083520195) (lf 127007083520195)) (lf 16175177901) (lf 12214951990))) (node (node (node (lf 73735) (lf 1053958868151468043) (lf 73735) (lf 73735)) (node (lf 16040468655) (lf 8855401024664405458996) (lf 16040468655) (lf 16040468655)) (node (lf 1080977173958426768) (lf 882782499758440460) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 2007229)) (node (node (lf 11879456909) (lf 1053952271081603096) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 9150639005135377612858) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885001) (lf 7969876236634862157862) (lf 16711885001) (lf 16711885001)) (lf 3408183)) (node (node (lf 8043618172539944263818) (lf 136350985551916) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416589985) (lf 9150611998930776129622) (lf 12416589985) (lf 12416589985)) (lf 61029808136231) (lf 3252619)) (node (node (lf 99517413499013) (lf 128658162139236) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 5903633718300100444168) (lf 57729259986953) (lf 57729259986953)) (lf 131407411994831) (lf 16644104312))) (node (node (node (lf 106507) (lf 1053967664244621323) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 8486403093894271664182) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 7969822184643240591382) (lf 14430134419) (lf 14430134419)) (lf 3178761)) (node (node (lf 12013756563) (lf 1080990361923141656) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 9150539933640156676168) (lf 1531963) (lf 1531963)) (node (lf 1810645) (lf 972874283515314224) (lf 1810645) (lf 1810645)) (lf 3244363)) (node (node (lf 12684861581) (lf 119858981978166) (lf 12684861581) (lf 12684861581)) (node (lf 14161633475) (lf 9150666050922397696102) (lf 14161633475) (lf 14161633475)) (lf 57731273498697) (lf 1105944)) (node (node (lf 8486322024707295297670) (lf 9150404810258172526636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509478091) (lf 747672311913824264) (lf 129206509478091) (lf 129206509478091)) (lf 974899) (lf 1026919677798285323)))) (node (node (node (node (lf 1138823) (lf 954873077803057159) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 9150638997438796218412) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906480325) (lf 972852292611670024) (lf 15906480325) (lf 15906480325)) (lf 2023543)) (node (node (lf 7526974222789667537028) (lf 15301640216) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101716973740197) (lf 8855473083357955145782) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232641372183) (lf 765696606027989018) (lf 52232641372183) (lf 52232641372183)) (lf 3391773)) (node (node (lf 118209782145171) (lf 9150404801462079504412) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548445) (lf 9150666034429723279432) (lf 1548445) (lf 1548445)) (node (lf 15369789635) (lf 972885278631592004) (lf 15369789635) (lf 15369789635)) (lf 3539291)) (node (node (lf 1319071) (lf 128656283091016) (lf 1319071) (lf 1319071)) (node (lf 125908377182341) (lf 1103489671583268896) (lf 125908377182341) (lf 125908377182341)) (lf 129207851638955) (lf 1026906483658555403))) (node (node (node (lf 4630618117) (lf 981896878281670732) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486564) (lf 8043681235024925491252) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16174932173) (lf 7453223273088327909388) (lf 16174932173) (lf 16174932173)) (lf 16577650871)) (node (node (lf 1433759) (lf 954863182198259736) (lf 1433759) (lf 1433759)) (node (lf 93696104703966975552176150) (lf 8855392020763685584954) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106505241) (lf 765702103586127908) (lf 48934106505241) (lf 48934106505241)) (lf 3457325)) (node (node (lf 10330573028833030774806) (lf 98967589650476) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819325087) (lf 8855419056655101018196) (lf 12819325087) (lf 12819325087)) (lf 130307497435301) (lf 3457387)) (node (node (lf 15235080355) (lf 136353669906516) (lf 15235080355) (lf 15235080355)) (node (lf 127008023109831) (lf 134703328591940) (lf 127008023109831) (lf 127008023109831)) (lf 8855504637150434525356) (lf 13691347020))) (node (node (node (lf 1122439) (lf 981902372551442443) (lf 1122439) (lf 1122439)) (node (lf 12819226791) (lf 9150566944242804670516) (lf 12819226791) (lf 12819226791)) (node (lf 5704933395) (lf 7231817313704694988822) (lf 5704933395) (lf 5704933395)) (lf 134156258083004)) (node (node (lf 1187977) (lf 963886874261880856) (lf 1187977) (lf 1187977)) (node (lf 9076653868811560468630) (lf 8043699260418551283784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224209946) (lf 792726999885283370) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3391803)) (node (node (lf 18143888236557) (lf 112162266251316) (lf 18143888236557) (lf 18143888236557)) (node (lf 104465954111648) (lf 9150639020528540401750) (lf 104465954111648) (lf 104465954111648)) (lf 131407143526567) (lf 3473785)) (node (node (lf 810742502000967812) (lf 131956831289446) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57730333745161) (lf 675614717875765256) (lf 57730333745161) (lf 57730333745161)) (lf 16040911023) (lf 954857684640038923))) (node (node (node (lf 1155211) (lf 1117018061242564708) (lf 1155211) (lf 1155211)) (node (lf 3691405331) (lf 8855355989767643299894) (lf 3691405331) (lf 3691405331)) (node (lf 1744981) (lf 7453367393773962166294) (lf 1744981) (lf 1744981)) (lf 3178765)) (node (node (lf 14295670931) (lf 94568469331996) (lf 14295670931) (lf 14295670931)) (node (lf 1414164371814629402) (lf 8634040106774604464200) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832803997) (lf 7969885253729721565240) (lf 14832803997) (lf 14832803997)) (lf 3457357)) (node (node (lf 2214846487) (lf 131953610063926) (lf 2214846487) (lf 2214846487)) (node (lf 55530505150531) (lf 1103472077786349576) (lf 55530505150531) (lf 55530505150531)) (lf 66528037642341) (lf 112155286503435)) (node (node (lf 58827831861283) (lf 7822320301741961707564) (lf 58827831861283) (lf 58827831861283)) (node (lf 8043708269824413548682) (lf 792708308187611144) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1666396739890462770) (lf 1080962875944468532)))) (node (node (node (node (lf 1204363) (lf 963880280480464968) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 8043600170231632674868) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 5682272791614206427148) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986798679)) (node (node (lf 81605370723245044590002182) (lf 16643981336) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416622757) (lf 7527172404258653405242) (lf 12416622757) (lf 12416622757)) (node (lf 119311441649815) (lf 6789140497428692369440) (lf 119311441649815) (lf 119311441649815)) (lf 3522845)) (node (node (lf 963870386419851398) (lf 7896107269240841109532) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564735) (lf 8486529206778466173004) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 972886378143219782) (lf 15504007331) (lf 15504007331)) (lf 3375461)) (node (node (lf 1319057) (lf 117661435084876) (lf 1319057) (lf 1319057)) (node (lf 8412670170696942895236) (lf 1103489671851704356) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1062978719843958954) (lf 1080949681804935196))) (node (node (node (lf 13221568645) (lf 1053954472319729740) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 9150485879449511854132) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679561) (lf 7453250294686092181516) (lf 1679561) (lf 1679561)) (lf 8121032761)) (node (node (lf 1140957193) (lf 900822184887795736) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 9150548933142830039098) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865689) (lf 7969876235535350530084) (lf 66526426865689) (lf 66526426865689)) (lf 3309873)) (node (node (lf 120407194837147) (lf 112161729380396) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819341489) (lf 8855473099850629562452) (lf 12819341489) (lf 12819341489)) (lf 9003074083391570215076) (lf 3342703)) (node (node (lf 1351717) (lf 128657222615126) (lf 1351717) (lf 1351717)) (node (lf 8486466157489772093574) (lf 134704670769240) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 132507192090855) (lf 15301640203))) (node (node (node (lf 1122313) (lf 1080981567373705302) (lf 1122313) (lf 1122313)) (node (lf 62125695672337) (lf 7379535399074901999670) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107586627) (lf 720658410730946582) (lf 6107586627) (lf 6107586627)) (lf 2015422)) (node (node (lf 1812127763) (lf 1026938369496236056) (lf 1812127763) (lf 1812127763)) (node (lf 66524279136281) (lf 8855355999663247949896) (lf 66524279136281) (lf 66524279136281)) (node (lf 120960977617098) (lf 882798992432857130) (lf 120960977617098) (lf 120960977617098)) (lf 3522875)) (node (node (lf 156132597514252) (lf 125356405981236) (lf 156132597514252) (lf 156132597514252)) (node (lf 6644359235) (lf 8855491117547673960538) (lf 6644359235) (lf 6644359235)) (lf 1108016365720846534) (lf 3416479)) (node (node (lf 8412526040113556504708) (lf 136355548954736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512009) (lf 7969714090555602108424) (lf 13490512009) (lf 13490512009)) (lf 7584161841) (lf 1116987273641295879))) (node (node (node (lf 1155085) (lf 1080992562758418538) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 8855392018564662329398) (lf 12148170899) (lf 12148170899)) (node (lf 186922681647172) (lf 7969885235038023893014) (lf 186922681647172) (lf 186922681647172)) (lf 3162383)) (node (node (lf 14295670917) (lf 126454307012636) (lf 14295670917) (lf 14295670917)) (node (lf 105015911276699) (lf 8486484168583169130568) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810649) (lf 909828286778523704) (lf 1810649) (lf 1810649)) (lf 3391829)) (node (node (lf 6375596055) (lf 116560715481146) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 1103490769484300296) (lf 55531042086981) (lf 55531042086981)) (lf 1925227) (lf 119852807421963)) (node (node (lf 129204361732267) (lf 8633977040986658373676) (lf 129204361732267) (lf 129204361732267)) (node (lf 1679437) (lf 828737105206640648) (lf 1679437) (lf 1679437)) (lf 2007219) (lf 954863182198259723))))) (node (node (node (node (node (lf 548883) (lf 1080963975456096310) (lf 548883) (lf 548883)) (node (lf 8633859947400709554314) (lf 8855392013067104190508) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 182524098150412) (lf 882780300735184904) (lf 182524098150412) (lf 182524098150412)) (lf 1859763)) (node (node (lf 81000833945388945089052676) (lf 12214255640) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6863008549520194945170) (lf 9150548930943806783542) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832836821) (lf 6272631660065350516762) (lf 14832836821) (lf 14832836821)) (lf 3162391)) (node (node (lf 954862087519223940) (lf 6715425576528734748700) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 846779546229620890) (lf 8855464086054305038408) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1859683) (lf 7969885260326791331908) (lf 1859683) (lf 1859683)) (lf 3359063)) (node (node (lf 12819095707) (lf 136351925076026) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 1103472078725873686) (lf 125907840311491) (lf 125907840311491)) (lf 1630361895557480490) (lf 819740897712504843))) (node (node (node (lf 1597603) (lf 1053952271081603083) (lf 1597603) (lf 1597603)) (node (lf 130303739125901) (lf 7379535397975390371892) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695947) (lf 6125012663782550487052) (lf 1695947) (lf 1695947)) (lf 16712130775)) (node (node (lf 1695889) (lf 900818886352863256) (lf 1695889) (lf 1695889)) (node (lf 31339772698647) (lf 8486403096093294919738) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108004270018969750) (lf 7969876233336327274528) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3227943)) (node (node (lf 31337759301641) (lf 9150485866255372320796) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819292335) (lf 8855491109851092566092) (lf 12819292335) (lf 12819292335)) (lf 1603338648727339076) (lf 3539301)) (node (node (lf 6644097059) (lf 136353133035596) (lf 6644097059) (lf 6644097059)) (node (lf 98530627489893313900199942) (lf 1103490771766001706) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15906726061) (lf 12080734260))) (node (node (node (lf 1613957) (lf 963886877550231636) (lf 1613957) (lf 1613957)) (node (lf 11879702699) (lf 8412670159695316156468) (lf 11879702699) (lf 11879702699)) (node (lf 1646737) (lf 7305739392490930634764) (lf 1646737) (lf 1646737)) (lf 136905573990584)) (node (node (lf 3288604689) (lf 981894675969933336) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841239) (lf 8855473085556978401338) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564368585) (lf 828753597881057318) (lf 14564368585) (lf 14564368585)) (lf 3506485)) (node (node (lf 120409073868947) (lf 126455380754476) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685090993) (lf 8855419057754612645974) (lf 12685090993) (lf 12685090993)) (lf 61029808365607) (lf 3473779)) (node (node (lf 99517413499043) (lf 131956025983066) (lf 99517413499043) (lf 99517413499043)) (node (lf 40136939708425) (lf 6493884492663606050824) (lf 40136939708425) (lf 40136939708425)) (lf 16175194319) (lf 16107044875))) (node (node (node (lf 109960357789828) (lf 1080983766665396314) (lf 109960357789828) (lf 109960357789828)) (node (lf 16174686381) (lf 7896107283534492270646) (lf 16174686381) (lf 16174686381)) (node (lf 14295916691) (lf 765694407004733462) (lf 14295916691) (lf 14295916691)) (lf 3318163)) (node (node (lf 10403111059) (lf 1117012562409111576) (lf 10403111059) (lf 10403111059)) (node (lf 16711622839) (lf 8486457146985404858440) (lf 16711622839) (lf 16711622839)) (node (lf 14832853205) (lf 7969876242132420296752) (lf 14832853205) (lf 14832853205)) (lf 3342663)) (node (node (lf 12684894365) (lf 102266795671606) (lf 12684894365) (lf 12684894365)) (node (lf 13624729795) (lf 9150639028225121796196) (lf 13624729795) (lf 13624729795)) (lf 9076870067985174806694) (lf 131950455947275)) (node (node (lf 819750800901554310) (lf 9150395803058917769260) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979623499) (lf 738665112659066888) (lf 58829979623499) (lf 58829979623499)) (lf 132507124990128) (lf 918833289358835764)))) (node (node (node (node (lf 1204357) (lf 1080966172666970123) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 8855464070661142249516) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 891787499989942280) (lf 121509793849541) (lf 121509793849541)) (lf 2007269)) (node (node (lf 95118293049477) (lf 14227767320) (lf 95118293049477) (lf 95118293049477)) (node (lf 1387139475112869924) (lf 8486529194683838267446) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1761367) (lf 6272640667264605274138) (lf 1761367) (lf 1761367)) (lf 3408153)) (node (node (lf 84023517438318590189256710) (lf 9150395794262824747036) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685107357) (lf 9150620998433449492552) (lf 12685107357) (lf 12685107357)) (node (lf 7181492323) (lf 909834883848290372) (lf 7181492323) (lf 7181492323)) (lf 3440987)) (node (node (lf 10625473221738958618640) (lf 119860189937736) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125907571875973) (lf 134700510019610) (lf 125907571875973) (lf 125907571875973)) (lf 131407411962059) (lf 954848888546885643))) (node (node (node (lf 2483101701) (lf 954875280248963148) (lf 2483101701) (lf 2483101701)) (node (lf 103915460010125) (lf 7527172400960118521908) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 7231817308207136849932) (lf 16040714443) (lf 16040714443)) (lf 2023607)) (node (node (lf 1302663) (lf 1080962874132037656) (lf 1302663) (lf 1302663)) (node (lf 93694038668630720082395158) (lf 8855355991966666555450) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526426882133) (lf 972865487422292000) (lf 66526426882133) (lf 66526426882133)) (lf 3195179)) (node (node (lf 48930482233353) (lf 8855464061865049227292) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564831) (lf 8486466160781729382484) (lf 1564831) (lf 1564831)) (lf 130307497681093) (lf 3359083)) (node (node (lf 15235063971) (lf 126458065109076) (lf 15235063971) (lf 15235063971)) (node (lf 118211393167559) (lf 134702523285560) (lf 118211393167559) (lf 118211393167559)) (lf 15906676941) (lf 12483387450))) (node (node (node (lf 188423) (lf 1080980466318344203) (lf 188423) (lf 188423)) (node (lf 11745452199) (lf 9150548929844295155764) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 891789699013197836) (lf 1728595) (lf 1728595)) (lf 1941725)) (node (node (lf 1187981) (lf 1080973869248479256) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651925142) (lf 9150666026733141884986) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117012018962530504) (lf 882796793409601574) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3522871)) (node (node (lf 8043618171440365453450) (lf 100067638165556) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 104466222612656) (lf 8855473100950141190230) (lf 104466222612656) (lf 104466222612656)) (lf 108203214782563847118798918) (lf 3375481)) (node (node (lf 125906229502117) (lf 131956697071716) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745221) (lf 6789077433839769534472) (lf 57730333745221) (lf 57730333745221)) (lf 16040943823) (lf 16643981323))) (node (node (node (lf 221195) (lf 1080989262411497483) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 8633977046484216512566) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 828744801788035094) (lf 14698569923) (lf 14698569923)) (lf 3211529)) (node (node (lf 14161240211) (lf 1117019159478976536) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 8043744296414825070664) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810637) (lf 855785091249979448) (lf 1810637) (lf 1810637)) (lf 3375437)) (node (node (lf 14832345229) (lf 125356540198966) (lf 14832345229) (lf 14832345229)) (node (lf 15235375299) (lf 9150666053121420951658) (lf 15235375299) (lf 15235375299)) (lf 66528037642343) (lf 1138712)) (node (node (lf 1400875) (lf 7379535393577343860780) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 6494019600652427411464) (lf 129206375243971) (lf 129206375243971)) (lf 811091) (lf 1053941278180196404)))) (node (node (node (node (lf 1204359) (lf 954873081225707592) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 7379517383576880857140) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758931085) (lf 972852293282758664) (lf 13758931085) (lf 13758931085)) (lf 8121147495)) (node (node (lf 7527046280383705464964) (lf 15435874328) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416622771) (lf 9150620988537844842550) (lf 12416622771) (lf 12416622771)) (node (lf 103367511432038939215151126) (lf 882790196339834906) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3440925)) (node (node (lf 819742003734659206) (lf 7379535384781250838556) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685058221) (lf 8855392030659290234956) (lf 12685058221) (lf 12685058221)) (node (lf 15369789603) (lf 107759119614020) (lf 15369789603) (lf 15369789603)) (lf 3318163)) (node (node (lf 10805813393) (lf 131954818023496) (lf 10805813393) (lf 10805813393)) (node (lf 8412670172896167502018) (lf 134700912672800) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1071986469458690250) (lf 1053928081825431563))) (node (node (node (lf 9463472261) (lf 1026932874287022156) (lf 9463472261) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 8412616116499787612212) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695945) (lf 7969732107153134878732) (lf 1695945) (lf 1695945)) (lf 2039929)) (node (node (lf 1695903) (lf 963870381587218456) (lf 1695903) (lf 1695903)) (node (lf 93696104730989123407757334) (lf 9150539925943575281722) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882073) (lf 7969786163542802956324) (lf 66526426882073) (lf 66526426882073)) (lf 3506477)) (node (node (lf 1269787) (lf 100067101294636) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 9150566961834990714964) (lf 12819292335) (lf 12819292335)) (lf 1099008066820260036) (lf 3506539)) (node (node (lf 12013887651) (lf 119861129461846) (lf 12013887651) (lf 12013887651)) (node (lf 7896134315035445444742) (lf 1103500669249847366) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1957999) (lf 14362402902))) (node (node (node (lf 1237127) (lf 1026938371845161046) (lf 1237127) (lf 1237127)) (node (lf 16040452263) (lf 8486529193584326639668) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 6789122477532624715798) (lf 6107619411) (lf 6107619411)) (lf 16577847487)) (node (node (lf 11879587985) (lf 1026937269984591896) (lf 11879587985) (lf 11879587985)) (node (lf 1515577) (lf 8412634141893413404744) (lf 1515577) (lf 1515577)) (node (lf 1558295504352788506) (lf 828755796904312874) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440955)) (node (node (lf 1279039888305635340) (lf 116560312827956) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 103366442483872) (lf 9150666042126304673878) (lf 103366442483872) (lf 103366442483872)) (lf 127008828350631) (lf 3539321)) (node (node (lf 1026919682631049378) (lf 136354877866086) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12101532535098123534404) (lf 6789122469836043321352) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 8855513644349823500462) (lf 963864884028997643))) (node (node (node (lf 1269899) (lf 1117019160485757030) (lf 1269899) (lf 1269899)) (node (lf 12282405043) (lf 9150503894947532996662) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522516036) (lf 7969876227838769135638) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195149)) (node (node (lf 12147990661) (lf 98966515908636) (lf 12147990661) (lf 12147990661)) (node (lf 1414162721943142426) (lf 8855401035659521736776) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832738461) (lf 891813887597920312) (lf 14832738461) (lf 14832738461)) (lf 3490125)) (node (node (lf 4228128799) (lf 136351656640566) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 1103475376321282056) (lf 46734412161093) (lf 46734412161093)) (lf 62129454227529) (lf 116557292929048)) (node (node (lf 90068884478223274941366282) (lf 7896107278036934131756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634004080183119200394) (lf 7231952413996934955016) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2023669) (lf 1116991672963498036)))) (node (node (node (node (lf 1335435) (lf 981894679258415176) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 8412535051706494795828) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 6789077436038792790028) (lf 6375989323) (lf 6375989323)) (lf 7986798647)) (node (node (lf 1187979) (lf 900814488306286616) (lf 1187979) (lf 1187979)) (node (lf 12685058213) (lf 7822320309438543102010) (lf 12685058213) (lf 12685058213)) (node (lf 1108004270019068102) (lf 7231952427191074488352) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3244321)) (node (node (lf 7896026205551422750854) (lf 8412616103305648078876) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819325111) (lf 8855464088253328293964) (lf 12819325111) (lf 12819325111)) (node (lf 15772442819) (lf 108858631241798) (lf 15772442819) (lf 15772442819)) (lf 3391845)) (node (node (lf 2617548835) (lf 125358016593996) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 1103490771363348516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1071985919098699946) (lf 1116978478823964700))) (node (node (node (lf 1155205) (lf 1080976068271767563) (lf 1155205) (lf 1155205)) (node (lf 3288719403) (lf 8412634130898297126964) (lf 3288719403) (lf 3288719403)) (node (lf 1974477) (lf 7969759128750899150860) (lf 1974477) (lf 1974477)) (lf 13872496543862660726840)) (node (node (lf 2214731789) (lf 1116994970222805016) (lf 2214731789) (lf 2214731789)) (node (lf 135802505339063) (lf 8855419042361449857082) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426767385) (lf 882795693897973796) (lf 66526426767385) (lf 66526426767385)) (lf 3375413)) (node (node (lf 102814874558611) (lf 116559775957036) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819341473) (lf 9150621005030519259220) (lf 12819341473) (lf 12819341473)) (lf 1099008066820014244) (lf 3482023)) (node (node (lf 55528357404707) (lf 131955757547606) (lf 55528357404707) (lf 55528357404707)) (node (lf 8486466157489704943750) (lf 16442523742) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175194347) (lf 15301959780))) (node (node (node (lf 9739988966106397196292) (lf 1117010364392734806) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1369121227842879504) (lf 8855274924974350483510) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6107586579) (lf 6789140491931134230550) (lf 6107586579) (lf 6107586579)) (lf 1949886)) (node (node (lf 1237139) (lf 1035945568885194776) (lf 1237139) (lf 1237139)) (node (lf 66524279119897) (lf 9150503904843137646664) (lf 66524279119897) (lf 66524279119897)) (node (lf 120960977617050) (lf 909820590197129258) (lf 120960977617050) (lf 120960977617050)) (lf 3350935)) (node (node (lf 10805813403) (lf 126455917625396) (lf 10805813403) (lf 10805813403)) (node (lf 13356277955) (lf 9150666044325327929434) (lf 13356277955) (lf 13356277955)) (lf 1108016365720846502) (lf 3383707)) (node (node (lf 1026919682631049348) (lf 6715425585324827770924) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14564270277) (lf 720650714149552136) (lf 14564270277) (lf 14564270277)) (lf 16175194349) (lf 1116987273641295883))) (node (node (node (lf 42333143965709) (lf 1117021358502264843) (lf 42333143965709) (lf 42333143965709)) (node (lf 12550856883) (lf 9150539923744552026166) (lf 12550856883) (lf 12550856883)) (node (lf 186922882998340) (lf 891795195900248086) (lf 186922882998340) (lf 186922882998340)) (lf 3211535)) (node (node (lf 98966516678788) (lf 131951865233436) (lf 98966516678788) (lf 98966516678788)) (node (lf 105015911211163) (lf 8855419050058031251528) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832836769) (lf 972878680890736696) (lf 14832836769) (lf 14832836769)) (lf 3424597)) (node (node (lf 10805829787) (lf 117660227125306) (lf 10805829787) (lf 10805829787)) (node (lf 55530505150469) (lf 1103500665089097736) (lf 55530505150469) (lf 55530505150469)) (lf 61030076604459) (lf 126452897726488)) (node (node (lf 129205167038635) (lf 8855337969871575646252) (lf 129205167038635) (lf 129205167038635)) (node (lf 42336231399437) (lf 8781478916191355863048) (lf 42336231399437) (lf 42336231399437)) (lf 2023651) (lf 981884783653765174))))))
set_option maxRecDepth 524288 in
private def p23547 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aaa001c175000507de12181f68c8f01146bf40618c1a191a026c04d00c1017e026805e811301b404443a980a60ea2042c06d01090e9e02983a68757014c1d541e580a20792087c04f021d0fa603983e8810f01b404347218ea61d1238dc7530e551bc63a987208dc31d7437846958eba1a52332c74d0cc919f63ac867c8dbb1b8436e46c98dc21b2235cc6e10d711a76370869c8d231b8434847138e361c4a381c71b0e051bde38d86f68d371c6c34d47358e7e1cd2396c73f0e591bd639f86f48dd71cfc37547238e7e1c8a334c75f0cd11cbe3af872e8dbf1b7c39e47198dbe1c62368c73b0da1198e3ad86628d471d6c35145f58e9617d23a3c7490be91d063a385f48cd31d042fa40098cd20022332c6650011198e33180089bbb030c345c04d1bb905ee028868a81bb0374027817a9b9301646e44d7380f235ca6b6c0791ad935be03c8d6e844701e41114d4180b635021fac07b07e9026e03a809a812f01d404b45398c1e14e20f3c05903cd0fde03d83f683db01640f641e980b207a20f5c05903d5083603c820c840b01e4102420780f2081a104c079041134de03c8d36841701e410543b980b60ee208bc057022d047602b811c823f015c08f406980aa01a204ac0750129024e03a8092813301d404c411b80ae046a08cc057023114de30785368a7f183c29f453b8c1e14ea29ec60f0a791236308848c80cb015403242a18c260a82322c60d0c89052e03b814a829301dc0a4414f80ee053a1ddc05b07750ef602d83bc876f016c1db4d5b8c26356a6abc3671aad352e01d8d4a9a470164691422f845e19526efc2591b7937760c6805e9bb706046d6c0571b59376628f80289baf169432a4dd58d8a1ad639f86b49ba70c4c11a4dd18b5e19521dfc05b077d36de2df865e9b5f03642264dab8c0219726d4c1a903b134e603c8d388e87015401d80648e2f00dc02a8dae8d57036c21480ba80d736dc044403d807a01aa350c3e7131d1a2e1218da88d1301e412380ba87f301ec1fc409d813a1a2408743fb80f60fea342c059049202ea164c2c90ac51a0e342809c8cfb19f404e41e38d0607920c7c75d0e8617d2086c04d005e017a001c1210186090400140058e761a840c74003809a043438b86ab03c600140018daa821b0134339868b021919fe004809d0cfe198a6e7c1ab04710af606f82bc8dcf1b7c3734dcd9b2e37026dbcdb7013919c60d581d4831b19c40c64da380b2368a36ac75d0da9372e18e86a69b3b015401c8d9c80c7015403146a580ea033411486a49b9309240f34da38492368a386c75d0e191bf63ae86fc9b8f09c41464dc584e20bd2031c0d300c5370e0cd83529b8309c41454dbf86ae369e0658da69b7b10ac05d4db582721a9a15ec05703120af26bfc29d03a91a9e1388d7e8d3f1d3435346718d3e1d343384111809e027434481109aff0a2c6c982f48da71d7c36946af8bea35fc38e46a58082024a0fbc07100a2068c6da81f70d4a1d6c3574dbb83360d5a6dcc0511b6936de33e87590ce91a06340809c8dc71d3437146e58d561c5c3724db5834607926d9c9d903e22612086c05f0002043233bc08504be19dc3ad86ba80c700e40314db180f61af621380ba8d131a243a686808ccf199c35e4da780ea05946d3417b82f6043233fc75b0cfd053603b814c9b5f03240314dad81be045a6d5c10d00be1a1e34387590cd935fe3af87409a5734ac6bf873283bf01e40ef47318eba1cc215ec2bd022d1a0e355809d0cce1a0a0efc2510411075e0eb801103bd054603b81509b53068c0f1415181ce05426d3c03f0125369602c82551b4706a40f3406780aa019a6d0c05904aa06a40f44d9f8026009c0ea4d9d81a2018a6cdc4bf1275366603b81508d9f170c32d466b8cd61b3a6c9cd930da506ce0d981b50c15056609c81589b2f1d44360c75d0d8136560d680288d971d7c3654d938ebe1afa6c8c45308f1363e08582b28e8b1d142fa470b8d2e1bfe3a986fe8d271c2c3af86929b1b188c32d4d8b8c46190e30686429b13188c3204d878e261c6c36d4d858df6360e3af870a8c8318343204d8189e205c26bfc7530e8935f637d87078ebe1c1a6bdc303060a0a0c1034d79851a35de34b86c38ea61b0a6bac26904c602ea046c4f7011935ce0dc8253040d02360cb808d02e135c618a86549adf09441024d6d849e081a6b5c5ff0bf213243204d69895a359e22884769acb003c01283989897312c10b8ce6844706ac11182049ac70c941814d4980aa034c0314b2986ce352258ecb1d164b2ca42b4857516492ca6594856b16452c765908b1f0ade2c726b0c0ff0046076a6afc30d060d357618986549ab70c2c13c82a09ab302b40598028835b06b40d7860a894318c4250805b085a0ee26abc05b085a0eda6aac0e508e5354e2ff86050945354602a80629a9f037c0804647899a191a6a6c60d0c4619126a5c05501a601926a4c07b085a0fd2253c4a70c0212826a3c5010ca9351625184a10c62350e214805b07b20d7c1dc4d4188520f741db4d3f83a6072c0144d3d89ee0c6c32a4d3b89ee195269cc253041134de0d882049a6b0f9c2c2471f8eba1c7a699c5fb1a6316cc697c4ef0ca934b61f384d69a57142c2fa4d29886e111c05d4d278c0a18042b1855d04ae079a692c46508ce00a2691c1b1049e07b2690c3a507ad) (q (ReplayFast.packedGroup 6 0x7b443e85cb0a3239f42cd47b58f861e663da8c1d0f3207c43dd4c1d815601d400f80770106079c3ce487180f601e43a98075004200342d28ebc90a316dc32f47c38b4235821cfc7a3198a1394277839f0f0607c43da87bb80f601d403c8083187a0f9c3dd439f8f46331427784e50c9e0e7a3cecc2d183a0a9c613439f80f601d4010800d00f201dc33087c30f3a21f4428886710821d4c09c8083073e21c41be8c2e9d8335843cc47c39ac21f0a75fc7471d771c0c23b4eb38b521952323ceb30fa2191c75d87a29d7b107421e839c9d7730ac4314e91898e1232649c529190f1c8c3624c2b862601d403c82671d3920d6137828c8c8f1ebc3238cc509da33623c6c78d027220d2323ceb30c8e0c44175464781523acc3e88cc50c8e30aa632c50b0a5130ae74886548c8f007c05581e70f5a33646f2801f041e191c75d8c65192616843da87bb185619843ce4c2b80ea01e403b81390106321c61582111851324e03d807900ee1e0c3dd87b50f8604e46494c65841e027c66c8de51d7602ac1a0826b0b421ed403d80790f8631943dd4ebb8b56218a75cc66110e1218e33087c88f33218c3cc4eb385d23acc18a819b19113ade1f385809d6b142c0f885829bcb01ec03b84e71bc93ace00e800d05d203fa6c7c6211b1d3ac603d807709ca1382757c451096211e2756c8691d5701ec03b84e09d53188408584b1092e35f66be847899b30074006810098cb07c41f38c6519b133162788ea898cb31941558cc49d530c5403a8077033605c2753c50b03e23a961f385869d4711e4750c28d1bdf1b243824c8980ea007400680771bdd321e03a807900ee309464382131911379623184e2992707c41f38c92815302a46f24e9f862601d40068079003e3574707ce0f04753a762d682389d3707c417b85831d331cd436c4e978e46149a64ac1f102723252431c13910c5358603d80791ac13a562ba87c89d27003400f81d88f4f1e9c3d6466b8cd61d5a6a5cd4b06ad392e3098e4a8f4f0b6c3d34e91803a00343098611020d0ace30d827305b60a3437282b28c4f189c3224e8f8ca60d5a241c0d71d1606a46e486330492076413581d50b52144429b834504ee37cc30582cf090605a46a74e8b84923a2a4cdc9ad13360de44c54e8d836e06e43054e8b835207a2744ce5b063602525e0c073083e19f2063c0c1018e2f02743c03f019a087c04b4e85848e081c13585a10b2d3a0e123821d1d0306ac1024e7f8af215d45864e798ade15cc2b58b06906f015c73c48218a1614aa409c82110260dec41b482186fa0ddc4104e7d8b3e16941fa4e7b8c4e13143204e7980b6129a15bc4310cb10abe15785ed056d19be02281048cc7106c72d409d8cc619ba027c04f013939de319860a9cc310b47304e75845a033404b4e73863e09fc1804e7192c625942ba895c9cdf14242944e6d89da1952735c4ed091939a623484de821303840a441038212003c0814e678e160572732c6050a6d398e2d086549cc30d9c1dc4e5f8b62195272ec5270de21cca1d0c517039214e21cbc39700260e8272dc0cf012d39661b083989caf1b241454e558c0e14f2729c279060d394637e871f0a4e17bc23b4e4f8c6a12a2726c6050a7214dc02483630731392e18886549c931cbc3584e47872214f2722cd931b8d390e37f86d69c83144c2cb4e3f83360d4271ec4e907e2137271dc14309bd38e628b80289c6f01bc0398e1908a61c3c37f84789c6b145c28a80289c67118c26e4e31861a1952717c5c90b8e112c05d41998b9202ea0c9c199032602ea716c2590bad38ae35c821a9c53099c1a94e2783fe1662712c27105ed388e0d582069c4301cc0388e1c9c3f0c9432e4e1d8a16161a70dc5ad1ab9386622984d69c2f0a1c70ac00f03a90f6e1af83db076d384e02180949c230a7402281da9c1f184c30781da9c1b14642cb4e0b849a178c704c42b0bad381e23484dc9c0b06140738148822f061408b4e0388d2139426e4e0181c205fc0af81488ea7168c3a94dff8292053407784dc9bb309ac05c844c87c30f8403445218a4237622acc5530ab2182a6fec34b069a035c6d38165007e08b411480950eb613cc3088df29bf713d432a4df98c5e19621b5c36b06d2182a6fbc24d0cbd1b4636882f29beb08c41cc4df3869619526f8c429077137be08284f502e137b635a82189bd7171c32c4de9849a196a6f3c2770541379600e8116868f0d1c32a4de38c5a19726f0c5a50b3906360c6810c9bbf173c32c4ddd8a2614da6bfc5a11ac316fc2cd43dd87ba01923afc5e50ca91d7619180ba8eb7040408480e305411d660c480571bbd1d4e289859c846716842ce417b846605ea0b9c02d02aa05cc6ee474d84e20bca3a5c429076d05be067816f083202523a4c35f07311d16013839a8e7f06b40ec473d8c1a1952368c6dd0be91aa627986548cf719a435f42e188520efa11bc5a7046908ce35486d105c106be11b8651046502160ea81af0b39001604280050cf51a1e0678417012d19ce01f80cf0125199e339866704bd0d962d3823884630d941b1860a845f08c411740dd80be1a1c06e473b8c5a1962372c6cb0d7d19de18a817083c709040608033042e078a169c03b1aa10b2e165860305a50ea637283a883c701b433b406b80da01aa028c05103c5128625084a28e5701146b046ab80b6) (ReplayFast.packedGroup 6 0xf0402d805700aa063435d8bf9179e2fec5bc83c317ee1dfc6a3849317ad1aee02d8c9e834f069c68383d51a15069e1e881a6848b0f1c1e683cb1a2906361a6850480370f040c682450d760f1c1e5801b1829212600b800b062e212200dc01b1a2530560c682450d7630541e5850502ce33fa63fcc870a5930561e083c70796305463cc813176530561e583cd078e0f0432a877f1a291aee0c686bb048930361218db88eff02cc05084151bca113235dc05b1a360f5468f4167802e002c14d816701fd006e00d800b091613bc1cc4245831a0912351c54d0efd1a7e35186ba8cf3303c1e18c06874702840058e891cb607962d68654811309040cf82170111024e050800b012502260358089074619e434f81e485530aa46054c0580b601546028c01079e303a602c05507860f246034877802e002c07f4849863603fa417c5cb0cb5204e00d800b0c22183c1ce424580aa016c6068c15079230620c6c3c100b6015400d800b031a303460c83c5048a3012371c813105e0de4424418d831a0f1c1e9805b1a3d0d7600d800b073a16bc1cc418d8782006c005818d048a140c6544245891209120c6c35d00b6015c00b800b01861b8c6848cf718fe12240ba810502020a740a9818d19811b8e1e083cd0dc6122468b46e39a2e1a0600d800b04890d761e0801b002e002c1ae8489073a0e6408281010757183c2d78c9086bb015c2818c79024232a21adcbfd078a2fda154cc03078a305a122c39d073216bc67c41a787a634720d2c6c1106904460d381a50cd1001e2a682450d021b8c1d5800706ba0d6c08882ad05521d3e31f86690e9d124e09284930ef521ae43588769cab144429c486b8ae615e44354cf9802e002c08281010acb184c64845618aca17fc2b04cf58b66357264fcc9f07aa0f2c67c4c9f99ea0f34680416d98d2048464f409382da024a707c3f10b2d379600d800b0b5616a41cd4dc38166006c2d585a107ed36066408121195935862d485369a8714242934d3b8626099c1ab4c2f8b623572314c62905ce190a172c62905ca30ba5e6c67b0515189e3138e6e82572f340958bd699f7005c005810106320412679c6c10519324618c8d3a991f0c94646c30906a5322e275865498a7371c36387031d5d30f66f78dc6987716c40e78e55054130be02c805704ee0b42616c5110ac50b2e02c805706560b2a064c64d1c1d00de01b80c8984f14642cf441188220d841fa46df8c5e196a356c1b303cd16ee1878d3a84bb0dbc30541f781c6004413d80fe82c3058408441a389d20fac70340c981920192028c0730afe068c02881e503ee1ab412e86df0b752a661ca80450a79058e0b1810893d70c6c489c17101c23662403c42f0b1e0dbc1fb45538e76378c26085050f06376c16384610c22127c2468d430aa6182a388c7350e21201639786be8bd3185c30c861b0bda17a43308c270e721b746168de3063a201441e83251516297c2728e69026e0bd2402cde30e76096418e883d065e0c9454a8807100a297c2e985cb05e60bd405d8a9903e204dc09c819d13d6244c18d808b1b01309e6138c2d907a2a12614c3091ce5309e6f1873b0b6e0964613883d065e2a5440388050ba6172c05d8a990b020f9c2208a74984f378c195873b0b6e2a5454585cb1c062a641f28580983b0c2432a4bff8b8621e6315865890eb11841f1c6350c150b8617083e290d300e4033452b86f611fc38087050e461b24295828f8be20a3a422c37b1083142c29345eb8bd617b4751483d8c5e0cac32e480988d2137473084a8900719446e147ff8a2214da3fdc56d0a12149c3fbc4010dee1c923fac5390a6e012472c47ef8a1639742c047e78b72143c2c047bb87060e3c01447af8086026a3d3ccf317fe0f1c67d479f8c8e1e7c32186230f3f021461587c90cc21f423cec50b0a52189e72b872683db01d403c85b1039e08ea042c7af0c8e331404286230c8a132466c41dd89da0402055c31d0153188c32e4085998a189c042864701521f843cf81ed09de3ab43f08cc50f3e02ac03c801f00ee04e40ee888103e2324462982a703ce323a0eec4ef0fc201ec0068079003e01dc3a985a510e221d42ce8611087a146432a882d10f20c442b687f703ba070464641ed815202ac03d807500f2007c03b884501061e9c0f888811d6221a409c879d03da1ed628c85cb0b3d1e9e03a807900ee30a409c8eb110d11b3e18e862b0d9d1e8e18e865a8f330c44150478d8c4a190a313c0851012191c313878989923532313ccc519b10e7e2628626810b1e8c66280850f120e7c75887fe873f04e403a807900ee198440387c3100607c46148083087e1fea042c0a90c8e1e8c042839e8f07118431684a2810b33143c18de50c2233143c684ed198a021432a478d9bca218c2d085ab0f31021632883110f6a198403a80770f1a021421f87bb01063b043d38c2c8f77358441e408580f601d4006807900ee219c3fa887d02720b6c0428c2d042a322a3c6c66100f201dc3c688670fea04e416d8c908f1b10fc3c682db0f861fba3c6c07500f201dc6488c3b01061e323dac66100f201dc0f887bb0f6a0b6c64881390f1a10fc43347b58fea10fc3f3439f8f4633141cf87830c8e02a475587b50cc210fc3e447b58cc202b4055807b00ea008403c801f00ee1ed44208867010604e4614879d03e2))) (q (ReplayFast.packedGroup 6 0x182418346e38d1a1a8c039806d0b6216b443786e31c411a36351807300da01c443d868d0b521adc43646f380de01c471246bb8f7a07043d0468d90f616b43ec4585863a200a0adc6030601055e3d285850d46193c037807300da1a34282818b0336100c37c869d02ae056c3cb415780e601b435184030df21ae434e806f00e2169c2d181570f2a1e140e0821a8d1b1614351868d0d761d9c3b285a30de6209c26687188de712ac039806d0de51d96255807300da1d9441186f386ee1bca3b2c4cd0ec91d9e25586a300e601b41be86f3880a1bcc37f847e8d771a8c039806d00e221342d385a30faa212c35bc1c104361aec35b468d8b0a1a8c039806d098e132438c85a30eca169c3b3876906f2100c37986f10d191da6330882a8ecf15dc2ba882a8d1b14b40e0868c8ecb198443947198cc221fa2c2c07300e21c642c247618352079a38cc6a300e601b4371c7370d771bdc20146b1899a3622351c6a30b5e1eca351c7bd00da01c435186b10d7616ac2d2887b0fb638840e08e2b0e711aee358806d00e220fc3e985a1038220ec10d8e491c411ac62d685b3107d1a8e35187a10b661eca351c06d00e2070410d86b30d621b0c3978e210d7617c4284828b0f82198416b878d0d451aee038806d0382086c358872f1c421acc37886c30a5215a42ba87c10d46189432182d7051609bc31487aa8d4721fc2d288428d1b19843ef468b83361412341c2d706ad16162c287e70b6e21e43e0468186160c0233ac24903d519b6011800f03b5150e28985a30a7113ee30482d0892b09e418583028133033c04c4493885e094c2c985d689230114083447b88a211ec2578d7c88f712bc2288498874715dc1d1441f8aee15c42bd8b62883326642b7899287df26441d1c57b13a10d6e1be837b13110be62b485770aea2c3a121cb091cf22c0a111c1ab03b10796272846309bd059e3058231018f147401440bf86be1d2a059c1b11ad902be18b8c3a8143169428f83ef0b2d024e47a88fb038223da043c4f106360792035c1ff046901462298476809f13f432a403585f2088a002c0bf0009006e1e98bb0800f10641a3400180021244027805b00aa001c00d850317b5006e02a801b0a062f6200dc055078a140c5ef40078002124402d8055000e0d6c5fc40078d020004248804f0036016c02a808709fa001c6008c0f00b601541e080351792031c32a8849012500d60bc83c1017e00d4028868b0ca90146058805b00aa006403585e50b4216b42ef8dc317e6081c6088c0904822fc4212854300a101ae05980b10142016c02a804b003211341fe85b30b4a102c1038c0917e2107c121806b042609ac5f94007809e124400084fd00361a0402d80590cea02bc26484c1000e1a342a2849510b6217c2b0857b0bbe13ea003c3c1009e000404384fd003619d4063868b02f2015c02a8bd5179602fc00340c78166028420d83a3089902be34080010922013c00d83c100ae015400b800b020a0a740578545078a2f4424a80c7099e124c29d886b00b601643188562818f13143db40af8002006c02b8055015e12545ea40af8922000402a8c070782013c248800100361a0434586bb099e005c0058105052e04040c584fd0cea108c0bc80b1015e006423d843f0b66169420d840b0cda081c0b88e031b320c040b383410316015402586a30d06031c05f8bc68d4709043514167884605e40b3447b878202cc050844d0b5211ea33ac68b010e195223dc3c10dc5021e00b800b0c261844082400780da013c24880010036125435d84230d0212ac02a804b170211ec32a80870982217c0038c1b0bbe198427d408780aa301c01a83c1002e002c26781050202124c14e81530a761b8c05880a100aa012c1fe843f0b66102c043826b182619d45fa824117811aee02a80170016183426284c9180e211c080837b06ee13c442b8dd110611a8e1218bee8d1b015c02a8bd1078a2f52345c29b062a21da340c0010922016c02c80550cfb2fac5f483c517d913e6090868a88f7005c005848709e20402000c4f907a60004027805b00ae3204281847b195919b63b386610ed113e602d84910002013c02b8c730a06329423dc1210ed911562d487fe80030f341e384910cda013c1e38491079a140c00081211955043e0908c7a8003006c24883c7079a19b424a817d0846043c3b0805b00b2012c667800119d2178c2b086a31a31043e24883c7079a006c02784230cda12543bd817d0956131426087810eee017c3a886fd08f61154229810f09f21c64346466d80ae31ea27dc4c110b9124e02d80570c0a17fc2544491809e0f042448680879f1c14364829282cf1c6427d405f8bd218fa027c04f002e002c27881dc809f015c1e7805f079a0f2c64283c10036124c1e786bb00be0f1c1e683cb092231e441b8d1519da1dfc0b3804f1a8e0484657449180b2334202fc3cf00b6015c02f8c7d07aa320202fc3cf00361aec41b84910782016c5db81670caa1dfc0d3404f8846012c0be84950eca000606282410cfa013c336800100bd1aee35d83ce892312443db43cf80b601545eb805b00aa0f3c6058b7f02ce0f0460b83c518061dfc32a43cf82ce0f04602877f07823014409865487930f241e78c008927124c02d8c1502ce327a60acc1502cf059c2824c1580b601545ebcbf917f60f245fe4493906e) (q (ReplayFast.packedGroup 6 0x3984278819b064a0d4c1808247040e004400c802708e60ccc35185f70caa1d7c2da47678d5e1d9a717c30f066a04ec1814cc186f62b7a4b7c37d12dd1a8e19286a30c2604124b7c37b15a91dde71786588dc7114c22b8b328d471a8c32d4333888210cc05d408d861e39842788143060635e46608777182a0ccc00c86e3011a3b8405d47118e2234b2456c96f143e0b744564de5861e0c946be865b0276379277fcd7506ad3bf62c0871109a93bee318860b018f146c0634ef980920e6c77bc02703b137962e38de49deb15ac3578e6e979b09bc16d8bcc9de71bf423c4ef187ca3872777cdef08f937962e48d751bca02ea776c37d06f62b72775c26f05b23242774cd890e4a3b9e255870300a104fe1878023027d1bb6334871d18c9199613782d90519108613786210e410fa633284210dda0fa2772c50b0b0537560e0821b1baa0a4a771c1c10f391a3e360868e9dc30fac27043af875e129a76fc02708e53b761d785d69db711f442d88409db30f9c2004ed78382329276ac23107353b4e1be8d089da305c4767c03f02093b3612b86ac9d9718742288ebe9a3b0e9468e4ec988d634fa763c62b0cb53b161748d8a9d8711ac5e04ec18b023af62db8c789d770e3c29d4eb38352158a6bec3251af93ab61bb8d689d5716dc32c4ea9835638aa751c5110a753a862d48e549d2316a429f4e898c5a387a72cce5909ad39fe2008e7d8dea1c0273cc4531a5939de0088027073139ce30785111ced35164d78573131529ee30d861714f530466ed8d448ee700043b947e580021f92141c283060102c60588c109cc301dc00f8d789cbb10bc63c4e59826e2fc272bc50f0b72160a728c61b0c32286a058c0b1040d393e4b1857b12a5392603b8079060930461878283005204fe09f8d7886630c3c608813f061e3044198813b02310a0e1418285005135f6182830300f2180c6be4e418172029c1354bf197e2387a71dc32506a138e618e865c87f70fec20e4e2b848e081a6bec3251af60c14129865a866309fc198862f1afa0b52351c3010d46182a714c60f1d6537960cb83529b8716a439e4db98ac6157c218c431076d364e30785af0b7507560d681d482cf18ac0b34cf799ee15d42bd8b0499ef2d942bc8b108f830c243e08cf69b0f16b47184d85804a004c07f451d8a3a182a6bec0b3060135e6183830304a2081a4b7c2db12dd35ce30885ab09e630726b6c1c11285358e36182908e7309bc16c8d7902b91a7639c869d1a3534de318860a9a37020c0ae4d099a122102689c37b108a342675d87249a0f114c67fc451169120de1be883699f3180c321476986fa394238cc5f70bf21572371c64f0e321b8c217876899ef0c940ad4cdf9d4211fa5fccbf90e4933060a283351b56137a658c4ab1b1132a6137861f0cd10e4e29f8539072638e240bc001102d3296137828a993f18cc1684c15861e050c60a4c919d423aba63ec6310766127a63cc6230cb131ce16b8d8a987713343204c358d860a2c16b8642986709bc16d828a84bb0db412e4c1b8106101260ac4df0bf61952608c27f063e0c0a605c60109bd01060208094981308d411c8041180130162f9847c9803033c04a4bf98e0611fa5f9c5b7063a197a5f8c6030d752fb6198862f0cb92fae1be8d6697d318c42ae4bdb86ce10b41fb415b82b619725ebcd5f0602061c0a54bc9862638a2349c6931c312f06316860a976318942b34b7f8ae6272a5b1c2db12e90fee21383fa93d715d42bb8b1290ff0c4c39e40c19c021412044c0c1011121ee6c382f690ef0094009810490eb1cd470e48738026076a438c46b005121ae2fb865890bf364c3a6485d88fa216e3818724909310bc129884890af0dbc426c3610a6d2126106802707f5211e3a886c10dfa0a34421c5f308f11f0619287c0907f1444312855c907711b4305483788a638646c28476822b11b408a8e4e8d271a4c0ae483184ca08f2415ce251b263702413c3a50a9d208e39087330b0d204e1bd8d6890170b6c41a47fb8d9220d23efc1d10a791f6e39087328fb317dc32e47d58dba0bda3e9c2db05be221a1e7c3cf08fd1f1e0d8824f04191f0632f865d0c56124a3dbc2eb06a11ece2b4862689f3030c27c47ab89e227aa23dc61908f5032632480c8848b0de43fd406b8b4e01aa0d3c245034d1e8630888748f2f15ac73f478d88a23aa23c0c4ed1d211dde27587768eff13bc438477b830204622a9c62d0aa51d9e2b48e6e822f039c08b46bb8612358a340c2790d011ade2d18e40806b094401a41ed862e07b20b7c03f02dd1a8e2c88d728d1b093c69b41578c02196a04bc0970b42055c2d1886f0f4a1a8c036807300e2169c35b87da812f055c3e380970d1a01b403985ad0b521e9435d81d718691aee2d485ad0d751a360ab868d0f8d1bbe379880a8dc70fe41fb802706da38ec105468d8d1a025c03680710f4a055c37185a903ae1aec619468d8f4a055c371868d0d460ff4039806d00e202cc2ef842708060fdc37783670ecd1da632786590cbe180417f84de8ecf158439787c10a1e161a04bc7a502ae1d9c067868d0ed21a8c1fe803f012d1dde0a184e08ed31a8c327864900e601b403885b10b5a08bc113886f1962388439b86f7080a149466f47678f4a055c06786a307fa1b8c04b80130ecb109c1fb47198ca2193c0a186f989be) (ReplayFast.packedGroup 6 0xc34035823b019a0252068c0d10e8535de61580848d0b17f4326801f00f2003403a8c4301920212252c6850abd128e25284a2881b103406784270899128e3258de30e76141412c84a31aed1abe35785269f7b378c39d8fbb8a0a3ee6196832f1aed384e575866115d9105e20b8e12894717dc2fd8181094512962fb85fb00ae016c2524fb7897a2372319c63305a93bf61f38efc9f6b09c40f882f69f67169c28c85989f6307fc10181d899df16fc63c4cc7998e31bc1558cee9bf705fc5f845678c220c6c6fd42c58ace3ebc162860a9f5f09543564fad864a0d3a7d5c31d05e51e8e2db87a29f4f06cc7d34fa98b9615723a2c0110e893e9e12a82c503cd3e962e58df8904f16c40e78e548d3f16c429c425f89e60e44246423f8c56172c2af41c587ae1ba402841a18ae2209a017c0c5047e0684017821104be1a7c0e24e118c9e19440b8466783523842086c66702193e8e27284f102953e8627684c1008e123265bc519196d1be607086f89f3f16f47064f9d80f2094c6bb4b3f96a223bc2588b3e9f3709540f34f9984a608321dec42907793e5e1bc85269f2b03642824f93899219027c8c57513a227742b489d68163274405889649f1f19844e745758aea273c2b789ca98db19844ba4bfb8cc226122bac56b0aea27525e9c311053a0d5a098cc6d026204940918bfa826331b45e7813117a531b6097812d024231b27c6c02107353e2e07180fe9f0313b40c58f809f133a341024f87830e0bfc6ff44f982ea13e27c2c4ed0a093e0e7468d6e9f03122428243d987b202fa7bfc61b0c32299a7bec0a3016e1132216c00f08593cd613982f48d131a243408c2905d510b6012839a87c303541f0424f8362093c0f340e781ce3cd21dfc03902090d9e2168367077d3dee0228da887bb036c1ee4f6f8b463dba6e9c5ad1ba53de627284de9eef037c08d4f7584ae07aa7b9c18902393dc621384dc8e7b169439e45bb862216ea6bdc309060a0d4c0bf8d768b770b8c6f3430f809230fa181c30f060617f418280790b7616942d98d7a8d7b05fc03b80d90d7908260bf81488373082410281b90b2d0cfe19f86549edf144c2cc4f6d8b7e179a7b5c5bf0b311ba637e86e89ed314647134f678b260fda7b2c4f51ae102761388668809b02740264f638b5a099c2f34f618c2212043054e278b4e389a65bc5a1196d3b862748ee09093164c4244e478b5e391a035c30d00d51dee2728e68828313ac0a043a18b620e822a9c0df0ef50226276855280a7014c0444f5f84ca098405d4f5d808e35940804f5b8c46196412c80a89eb3112c7a645d58c56175432d4f578bc6197a7aace0b0cbd3d4e18b86548733011c1cc4d7781b236f20acc1591aee371a7a8c19d1e9906662e381989e9f19747a6c32f065a02ea71dc32d0cb609344014831861238ea045c08b10613d2e2cc868d0acd3d2679d826a8553069c1544f478a2a0e2429b4f1f9e3e14fa2adc55b0c153d16229847c88cf118c2338d989e8705c4070866e9e83011c0824f3f8502366279ec5171e6532ce18c817101e232ca10cc1f104313cae402858299a71b243ab863e996f16f42cc483b8c6220ea659c0770051310e03b8079060d30fe03d8f2a986f30dc6698c43042a32da61bcc370422085c61f4c37986e084c659414182821be279dc247049a166279cc24704093cde0f882f29e6b061408c4f338b5214e2798c1871b313cbe0f8882a9c2b008c70a4f2d809214da795c36100513ca6133823c9e4f0bac69d4f1f8732145429c4a5984a20832438ca5913cd0db61b683f481d7015c0c480eb10e2047a764c2d1059a062408c43e38c1e0f8c3078f1f1d9133fe12a81e887c709dc1f146e38dc633fc59b4f25827a137a791c35f1e353c8616880eb0c15296651681f114b13c7e31a883a9e3b14e430382a08b8316742e082049e3709ec13e80288d0f010c3434d9388d2364a3d8c0010f613c6612b81e89e2f0a1c3054f1589e21cf2071c0e301ca182a789c5a70ca9364e27584dc909b022c0b84193832602ec04587aa8df311c426f4143863607fc426814309d61be2426cd930a26169c0ff85990b3a10bc42683f49e1b13c432a475d86421d72730c5a71c5f13c46ae4c7f88de0fda345c4f10d152d5e31182e90c890cc652684b3147508061988201097612c457c4b43968623cc2588b569143228425c84bd113d22864fa84bf1141235625c84bf11a91786318855e86632ccc46d84b515d9080646884ad11c503e663f828a811b0b6444e401989e20234308830f0caa3c3400c85e10b69006600c84c1066203e200cc4f10c220c3c32a8415091a1824192801881f313243db40b18382253200cc4f1061e3984717830100320804129865b0c02123407c83850161006600c83329e230d7c1dd4f0f8a161602786c0fb01192db62b68b6c9e1715e42ba89968f6f0c3c0cd83250f6d37963a8863e8bc3066c278830f1bca17f430185e10ca93c2622b8b309e0b114c2288b469bcb33140cd830f064a3c1418083530bee098c6f280198032081a783c451136d3c160cd84f1061e0c94781c75f06a53c060858c6c99830df466045e1864a0d4c2f0865a811b02343018e1e904f16e44134d098b6a1952046ce890119312e6258cbc8ddb189461d46a38a16070413786ec827f0dec2bb8d08811b38bc046813f061e)))) (q (q (ReplayFast.packedGroup 6 0x359475b502f88c239aa816c2d7187940ae32c8fbb9f76197261ecc3d1b21408e2609022a05308340d74807900e1372813cdef052140962348e690c5a19745e0818719b1408e060877a823f180c2fe8609194103a6074811ea043181c30186091d1a1f1c7cc855e9337266c27148d58a32235220fc571083d2f163088bc49f8f18bc7e34fd989ca3dc2045c31501150066291801896db17e45b64f6b89de3f623efc4e50fbd08fe28c823e9ba7099c6e94e338b423daa461c5ad118505fe2738e3282cb0594065415f82be05fa6eec5a31bb93e863168dea9f3f16847cf4f2188c23e820a8c18502a1105e067841685030a0479045c18b421702794c6250abd230e1898f288403230c100408d85b602326bec3091af930562758c1496ff15e45bf4d95808a365280fc2ff203b038479844fb8c0213ea5b6c5ff0c0e2db276ec25503d53a5e284856b095e3a5a2b3c5ad0acd31f6316865d18fa127c1968edc9fff16b41338fff1e51406e312883f185a395412b87609d2f3a5c6b3501984e6363a80bc5b31c613c0625b8f009823304473550158c2239b2618c13918613a5e74b8700a02714242b6854e9f970c4c7e54f959f2a1132643c1c11cdd14a62948c872011055e80984e109ba061c0ab50118176173c80890138c9e361a808c4e109ba37fc3008e1ea01f377c7a748d58b9638342cf85a70d1923163178ec89187230c25988d49187230c25b84bd15c1230e46184af11894036279848c9feb12247fa4c1198221412805c04709123594082500984e20a42033c2cf05a20954033500786220ba415086030c8940161f387110b01400e19582cc87c709dc1f14e458b4639127d6c3091f594006139818e851f070438f86c1051e14a27ffc1d703b616b46e74eed9dda2bac1bc8b1681f30df407c4ffd8a1218742fa40f984e203e27fdcf4d1bc53fe63158ff78ba61962313c56b0c4d3c8e02d8f22933713740a7435b86b6266c4cf4ff5808e21dc1ce4ff386d60eda7f8c011004604021c9c023004e39dc1c9839c9fdf28dc517837d1461266e4cd835b06ee26427f6c29d0cdd0d6e1ad899a9fd716fc6fc4fe98c5619727f3c42707e93f9601f81709fc707c472b4edb86fa3b6a7f0c429094d2f5e18681ff050a050c5eb4fdf8b063a64179487f8b4e21fa6f0ce35039e37827eec0e10295300601f8c0082ff03840bf814a8197032c7edc03f01291a3e16c81350d1e20d25b6c36b07750a563098643052a182a208c59d047610bc2084b6996d215a42b8899096d3264c2bb89ca883f15b44e742438486107c5b485790ae62d825b4c41f16da2da2707c5a51c1d3f662fb8cf496db148c20f8b6c9aff0fc46bf4fd78046003c0ec4fd59c6a14ea7e9c5a703fe0c3411d4fa39f461952109c2130c7d3f462d58d2e9f9f16fc32d4ebb86fa149a622c5111d75310602285ba987307bc17942138426186430d86150e76196c1958a8089070ecc61642138426170c2f442cd8c260c4413b85bb05c60d3c1a882cd008a120a544c32b1bc5084e30b861b107a2a22108c213188a30e41088c409e7f19441a7427f84fe3cfa7e6c6010c120b3a72fc60f1cbd38fe18a8e3e9f97099c1a741318b5a16cc226412b826204aa7e4c27103820a427a9cc3d08fd3c963098f529bc316c429e4cd5895e2faa65cc26f192132d62d381ff0b391e5e1f88de085f30c541a942138426335410a8cb88427085c1098cb48487090c3cb82f916290fb61f685a51c1936f62268dbd19e906ce1278da30475019e0d981e8807700ec0334e458a2614f26dec4ef089935062d3823c8ab7036c6a0440f881e195206ec12701b915562aa855a8b23195c2c8860a9b0f19642ff85969a8309346de4ca19d1a083208fc189023d136602a80d30175124e129842f0b26124c1fb83f9004e13641068d87040d316e7228dc497bb0a84099c045020104ae0958bdd1942049c62d412b825604a40998c5698b313ac792416d82da04b40938c5887bb350400983dc9d6f011c0834e9580ea1efc11d4e93887e0e5a69bc36d07ea3f0c3054cd981da0522659ce4b062a040a01ec0d3007901a6069806899131fd41cb4bcd8a1e3ada5e2c4611a6d218e09c8e9a8467142c0b4c61b179901ee03d80790465007622884af08f10056431801d001a05a403a801f002a00845e284f119652f160b4801d062a322200ec01d178a30ac006801f1d2a07642dd401d803a003407f8cd90b5213b47254bc5803a003407f416982d20074006819b01fd1efe006801f03b5077641e808482d33a540b487bf0b76392c74985a910c505a600e800d02d20772431c86317893a565f080850f7f30ac0f687bf1d2a2f127e3c2e306560b3a7e2c309188534f62d98d3c984f01ec03c8c269d3b180c303855c880f020c2034e5380ea01e474e4be388ae32a25e2cbc50fa12f1e03a8079047201d40068079003e16c40ed81ae978b18a43cf832517dd2f0e5e28be3178608445e34be3842608545f14d779aee2fbe03c8077060b0c241824be180f201dc1858e52978b2f145f0821717dd3ea631585191f510e4e2d783929f87009c01282869f8316bc29b4fbf88ae0f9c21087330b01389e27a8d5f862a38a228ec62b0a391f7e1f584dc850b144c01281ff050a389c3a98d5f085e051c1fa474380f201ec3a940cd8b620e543ef406b83fe) (q (ReplayFast.packedGroup 6 0x1c0c7a24107820e1814136835d058a172c46a8f28858b26244c5810704da125c22782c5132e0df46c484ab08ee1c04391884d1325127e0118ede892f2a9424f8a9e84db125c1364529903a2aaa24bcfa9047e0dbe59488d484db205c1368e1286db04e468d426d820e090c1cb859106fa0d7413687c115fd0d763008ddf06d906de2e7873a820f041c32781b706ba14647068b2906dd0d760db862306ba2b5454e8ad11b160ba48168a2e86bb262c0db849706fa14a41ae8afe8a5306dc24b837d0a52232c57e452996d2041c0db8497093e0df41cb8d89192e12ac09c80510e021c8c42684f11241127e1be8aa315562a9c774884c892f06dc55282c595f6188c51b41b7820e192c32781b70c5614642e58e0d0cb62ca416241b7902e041c7098243072e14a4594859106fa325c3fc849f036e125a294c243072e16441be8c9704da2bfc24fcaab027213c4492426d97761f920dbc1390cc213c44934107836e041c136436f8c1a188c30585cb17623e9c6c6435d961a362425580510e021c8c1ae8d42820f39741fa836f00260094311860d020e162c7628df91a6d041e32a8e4b062a041a136c817036e2ca47d481b716521fe4709826d04860e5c229849f15562c545868b071dda185c2848c9719ba0bc4357449f88a609b412183970b220df464b8d0b19ba125c1788139093e134e3308b0e893f2ed428486af171e152c32a858b1a31125e1be8aad154e3a5c4268aa10e4a18b4773849e84db164c2ca858d1c26090c1cb8453092e2c545868b071dda3a5c2848617176a2bdc357826d1781125e12183970b220df45da8c971a16346424b868d199e15345538139171e195224bc37d176a35720dbc397036e1ed43e2887f09a62b5454e8add15a227cc56b8ad90ad2142424b8ec51fde070429444d38f6a21fc2698afb15c62bfc57e896f1197213439287031b12231c262905115dd134e3da8397177e134c54f8aeb15ce27d42848d89098a2b8422b861d1d8a28c413881c10ecd134e1be8997092f114c6c484ab00a21c0437d87230e0e21342628af31196188c41e8a6d0cba18840858f73092e31542698c74977f188c5528ae5146f3b148168a369013173c63c47c5836e205c3da8808836f06dc3e2860d0c46363474685d110fe08123e2c817036e1fe43e2882f8c5620ba5ddc37d0f812e3e3308315124d20763308aac836f09440db86490b4e3e2431586231012205e56f866115b920263e287f995fe1f963308b008f8b090c1cb87c10f621f143e6c66115d51f161be85908f83345c68784d3192d16465848661160d06de12883970f8a08140dc81b70b96164430687c08f8b21fc1cb8d5d0bf2165c2e587c184862eec5c78bbf176a134c57d896f15c513a627483f10f2e3e1c27047b195da3304584458f89ca18142ff84dd0b1e19623d4c9090382247a3b9c62309ce13243b64521800214823b6c0011d6240aa3b1c5cb1ed1124e2e8865a86bb2da44cb41478b423db20a2ce1f0bee18041928fe90cbe0c240ad8bf1028e051427284dd1f461f042d5849286b3133c3168e69022e202217fc65119650b962e5887885970bfc0a6427581be04620d0c50f0341048e5ea812d18b90446093812317bd030e0e785b11e390186098826a80b716bc02b40598b4a015e2778e4a80ab16ac180404d862a36ea025c5ab1c9500c625e903a8003000416b82cb1b161f343d482dd0ed9005e228813e800300043d8400b898e3e12000c44500021f3433087c480031f941cf87e500c21dcc82a88170002207422887630fca016c02c805700aa012c00b800b19720b943fc810b0c4231846358bcf02022f64757819b1c7e0d7437d8c57063a31a4365811101860d640188d8f04ea013265cc017001604123f2d05500020b9c1748e7b0d62207440b87f90fca32e43b950558f62132e2658d88a0a709e40be50518962359a827c4d107e933ee30785b11a8d3016602828c97ef16e44b0416d82da2fda5ecc0170016040467d8f1497a305b45e8812317b133262d68f2498c70df474b42a5854a0a8c6314c7198e23322826c4af1acd213628485690a4d065e0cb884c9f931c9c3648fc8a097188457c4f0b885e1962766c99913a215b44eb4e9d8c0e180c30485631d9a3a7267bc5970b3a094c7c4411f84a2047a1c5c38b1f812dbe30880e3090a36524f5ccf716ce27ac5b746b98d7208621f7d04b1e160fbc4e7504b93ba0e8c4cc5049947a28ee3308a3a9f6337747d85027a04e11fa58fcb6516b22ce473c8b1e906f0f9c41b504798ca1c8c3aa805ea08b095c0f346df99fe3c6436f50438c1611c42378028a0830c4c1a94eb786260d5a6aac4851aa912462488eb70a7940fe25f84b311c13d9e24481029b9b10bc7b34cd9830e0bf466c46a99b9a18fa180c6110d5105f61928309060105e60bc817d18b931c61538c70984718042ff84df0c9e166253cc2d918a522de0418c22916b22d453c88bb095e22da53cc4b1097a2a1a45ac8b514f212dc53f503d864a0be281dc37d17f23aea81cc6030c0e157a81bc17f1b0a0fda374c457027240121ebc4ad1ad21ba41eb4f978ada14247cb5035826e3de219bc3370ba9391e12f86051c8d40b632084ab205a190a6f7cdef1b2140ce6698dc69c1b172c7064f8d801a3e327e6c075035d3ece0f78fb289f73f3412a84faa063) (ReplayFast.packedGroup 6 0x100456988c1058a298c228810b0c421e3475786fb0d961b4c383866905720bcc24c85090a1a303421183a8880320f475884e50aa210045338d8b05d21532200c37d0c461974197883d1d6213942a88c7917d61c0437a840109c237fc2a7859088030f94200454f85ae0ba42a6854e8b2300042ad804c889f25e40048591089e171c000883d14e609cc41684410b0a161c587850908663d347a78dbd0cbe180450085b71ef238f409b8e9b1625171e330844f0b2225e40048001107a29c41398829088216142c38b0d0a1210cc7a78f4d1b7a180432f89ff1ef238f42db81371d362c42227ce13089e265a2cac7691bc9113e00485890b22198456f87b107de12ac272859510f20b942db8b130fde3b4c1f2844f09b9165641e84e506b11626272876d1f2a18047ec4587800218ac7fc8f4e86ff00047ad837f0151161600085f70bf61f7c2208f4e8a9b254c4458a791319134e28381ef1c6510d6301860704f63f3c6b78e3284db2ffc49040ed800230ac2d585bf09a63574221843508123d3413685968013002421f80ec89a716fc43542f59cce364210cc5191e9503b600480ed09a62a7c572854d14622b8c29489f5038209c440d862309de154457084570432246c09c82910d7e1b243698ffd1f6a0bd45738ae9063a20ba10cc1c104e20c5478a854115d207c461a86b30dae08643a6825b0b0914a630685288a9b2b8c31182e9062220f432e8a65063a161c4fa827309de0e7c39e8ae115d2115c2a64587862218346984541862a13dc39e44d381da362c00480ed0a8225e426982e7010a0b5c27785511116254c629898c8aa300042628fbc8a9f285c4598c5314cd1536310850b03e21b422a5c1391b22390c79a454181da18340048529862634c2269cec501d90e9e6ab8f4a86eb0e9c63240ed9c2600242c8852903c62c0458a845306ea28f413880ed140207042a084d30cb9150630a862b161e14243b344d3905a0004196837f865e0cca076c82d01da040a1bac613062220f45398d31140209cc22984ef0caa1694589850b03e20dd418e8de315f2080431086690df636421bac27305e63f7c36b85b70e421cec82540ed9ed6024407641e38cc2265a083c62f200503b6000819b0f56028c05b8f4e801326244c5800901da33bc1bf8107131e0df426981e30c5229ba0f1c45303c60dd21bfcafb154a2c1422983e717fe20f45818a6b0a1e0dfa1d3c6b90e4d0dfe139861f0e421ccc760437597fe2c2a0f1c50904e6187c6588ebe820f2a8c2698aa8801303b40048ad5153a2b445ff82c508a62b5c56f8ad90a1215ac30b810715b61d1c0f187030b6e1964316801d15a50b16139883d14c5078e39086690e661c747728c6503de07c40de8dd313e5041e56f8ad90c2e2b5c28484531fd6298c13987210dae3fac53182730b7e36dc32c831d0bfe30e4719400981da041c5ff8008833f09cc30d8720801300044c88009103e2b8c580896f15fa3a5c5778fa108963fea004c9910b2a0b145748aed15ce15ac30b80091bf22994139868d0a160f9c39087410e661c8c2c38ea71cde07bc4fa81bd1ba500260008ae90a160f9c40a881b103216dc2e3854d1e1e0fe41ba837f0e661cdc378871b0dee39bc2a78551033e152c22b845f15c200247fd86e704d20e9c21184031dfa04e40f18cea858b114c2c48b13161e142c16286dd0b6e15046fc8f6314e6280413987db1d4d1b7628583e71e1e1ccc41e8a7304e6187c39042c58a16114c1be8841058a1c7430a862f0cd209cc53945898be2114c1be86dd0a9a3b4c16285b7095e18bc316858915e51b761be8b0b0a12185c74b86af15ea09cc5448a6e8b2b16544c5468d88ae1cec57045959fd60df42298595161e29cc28482730c3e3b3435745959fd616842df85950be315ac4c9459588a60df42c48a6d04e6186c35785070b2e1cec1f28af31cfe33522c4c37d0a12185c74b86af04e61cec53342f18a160f9c229837d106e2fac75f870105e221d22a6c3e70fdd125e2d085bf1b0d09b62ff8fce820f03b45528a9f15462ab41be8107155203bc1be8e970ad62a8431682c4820f2a7c2df873b15423a5c077cbff154d03b64c4898f020e03b40778979092e142c269881b0a9a09b448d81390b12115c73d8ae08b13401469685b70e2a36346fc86dd063a3cd4532454d95d60f9c5738d890fce13143998ae108ae18742a5c72104e620f453244d387ce0df46c484ab00a21c0439a8ebd1e1d125e076899484db00047fc8623062a3c542da8e3b04d9041e07680ef12f22bec5728b05092e041c73c87150dba134c2db8d8d1bf20c7479a8a6a89a739e438a86dd0c46114c80285f11c720bd2083c8250c1a04dc09c891f062a3c5408385b4892f31e47ad8e0881df205c70980ed01de18ac2c8849715fe2c441f782c587ce0df416244978fca0004076839701de16441be8497002a27ac1f38ff907f217742ed8ce51a223df42ad449786fa11dc1f387f7108111de3308b12858b3aac3f7426d8326028c7a7410780023fe42788d5d0336065c7f28e111e9a39d41a940ef848616441be82c515fe2c4458a8b0d07ce3a5c3f78af70b6e1cea076c10704da188c3068c7901523cc40c380ed01de053430583150b123c52136c2e5102e384c1218591058a0df457f8b0d04da350a162c4d306fa21343f2826d8e4a))) (q (q (ReplayFast.packedGroup 6 0x27e44f482db01822ffc25589fb0ad640ca0b4c83d13220bbc077819f0012184446584ed1c3602247bf869d0faa05a4119813909a6115c5198af503820b6c79744d3827209cc5ff85f512c22c2c0e082db0c4d08ce484891d0f52248c22b823282d303bc465899100120224177819f09da184470d869d0faa09cc7bf8825027205a422b8a3303820b6c3138aed0d4d05a609c80090112232c5ff816905ba0b6c453416984e621340e0816909a620aa426c84d120628e2412c8cb0b4216fc484891d0f520b6c22b81690c4e141c56889208fab3dfc50b8a6704e2070422b8bff14da142477a469d93c227dc4f4845705b62ffc41289fa833f002430888cb09da386c0448311020e3f44731819f0faa1a74139861109da386c08383111cc61f5446681f1113e263a466c61109da0c447318994918f07c444fc4631ef205fc09b83e505ee3a6470e469d95ae298c5378a6903e2118c7bc817f026e0f9434e8e1c8fab02247bf889f13f227dc4fe89e9096e0b742318f7917fe05fc09b89fb07ca15ac31f87510daa1cc479a8bf31e1d067e3088e1b020e3dfc0cf87d5118e24745698af502721a7475348c784e6115c463813917fe23342fac50b03e217d2466c8cd161612dc16e89038a1215ac3a748c792322c14491482383e2208a3eacad714ce298c53787118272115c388419f920627dc4f989fd13d204e422b8d2d0a16067c38740ef85de002430888cb09da386c4c889ef122e03bc51381c117fe20f45538a5d154a1b3e137862681df002430888cb09da386c4f78089154218641888fd11cc629e445e8a9d155212dc04180ef15462ffc0bf8aa707ca1f52077cae301dd0bbe0048611119613b470d8089132210fc1bf831501f6398c41e8afb160609c417789f9118e2bbc53481c105be3b5c31386bf15fa1b2c36742ef84e23dfc17781c1160e0b6c76b86270d8a1afc39a86cb161a142c753816908ae2b4a586c8cd15ea2c2c367c6cf1b1d2c1e5338a6314de115c582cd2b1d4d0bbe1388f7f113e27dc4f989fd13d20b7c22b850b07ce108480088230e1e1b3426b82ef1b1d2c0e51989e1145e28d44b08a1708ae3a9c285819f0e652bee55089ef1546289c5548a5d08ae07041194af38c223d9243dc3e708ae04e443d84d6904b09c44124aed8d9e2bca574cef102fd2b9e0858a7295c70f9c30c84b70fab15ac31f87510dc2100a388c7111d4d17d63ea85f495c312dc55046e58dca4062465c00911962b6e2648d8895af20f44884ad5826e04e40f28b0095a3383431583a69167285c16f88b2954b22f416f8a26953f25a416e888a94f322f416e883d14b91f7e3158e1e83031f7c32c40c189da118c0608f788143172c05083b71f5104760c0811c94d70d1432e4a658686362a51bc32b010a1b9a518c0b713eb175c32f49eb8c5a3fda4b7cd930b161cea48fcc17024e321248dc2f906ae235619582ea9197265c330899891932ab440a86a691833df472d887f9b3219da43ace5b1e6219da435c2eb0099213651e88a7096e28ca416cb09119212dc57848299602231c25b8aee904b3ff43648dc6903f172c69c4815902a28f240ec2431a01206e2b18db910333f0c7f9481583822802059c18703063df420d8e108013002419280a90166262a3f7c269102902ce00480b3103220f43f782ea90330c945f78fad106209a40ca88148fdf05143f78325061212547ee81951eae0d4a40bcfa10eed20560cc865e8ff3198453847f7899e2ef2059c0b30012040c3f7ce89099e1a2a059c0091d120c941848613107a414c24a84cf0402045c3f784ef1a5e405c2d280b307de33446828c85055629c43308a728fdf00247448325107a133c1008495022e1fbc829839707de093c68a8cd11a0a32141be82ab14c51fbe5788a6b1192042c1f78c84800300045b747e58002410a3efc0011f751f6e0008d948f8b00047dc47c38002403a3ddc0011fa91ed60008de0872700041c940c78002031a3c6c0011df51dde0008ffa8ecf00046d8430f80020c3a2adc0010ab51d760008fbc8e8f000471a468980021a2239ec0011e9d1c6e0008f9c85070004141471580023d7a373c0011e991b760008f50833300040cc46d1800235ea35ec001187d0f8e00083e28d7300043ae46b380023c6a199c0010665064e00081928d43000477f41678002059a346c0010f75171e0008d748a9f000469f40bb800202ea2a6c0011a5100a600080288a1b0004692444f8002349a221c5bf0cb10fc628f8ec287531a844ca42b98b663c92128c42b1f2907f67bc8c7f09c106e6381801c82af00042df87c307e235fc0dc815703fa110c8084009801210fc15c41b98b5616fc1f88d7f1c1e06e42ff82511f9d002615c897900120ea45728001103613945ff883d15ce2994225843b0a1209cc7a68f4f089e197c30085f715d216dc2ef8f791aba04dc74d89f48753000415c897900123ac4272844b08763d347a7865f0c0217242f185df1ef2137435e8e4b0a0a0d5425582d706b60ea2227c0010f863d646db437f80020c542758eb106fe19542f2844b08763d344014423800218bc32e83390eed0dfe0008eb10bf617dc62c87768573002422782b91d620dfa200c5090c3a1d9a1d4cf5312a50ae6227897900120ae44c542c59bfe138215cc6230cba0c742c484ab107a3ac427285511322) (ReplayFast.packedGroup 6 0x38a435ac0011155086e46b8d450ae620f44b8826f05b612e42b986b504351fe671488aa8d9b1ae41a946b58ae622ac30785a919be0ddc60e84ef134117162ff8806879f13c46af421b85b6260c25c8f5306ee10fc4d040f3907a25a2066c3172029000607983cf107a144434f821b07420054066850d0b6214dc7a38611000215ee3158ff90c160edc74e40018c620002159c61103c313b46ae40f381e620f45ff821b03c2022407d86610c5618dc8248e1f119e2bdc538863715560acc18e8a3883c3086c0798bff00121714288857b0cc22c4456e89250c563fe404487df03c22bdc4918aab15fe09cc43d457b81e620f45ff87f8879f0024079c0f3043613b43088c2f079d0ac62d9830083c313b448b40f38fbe086c49080fb17fe393c41e821b17fe1ad4490861109da0c54684857b0c7a03cc28885e90c6e09bc3158ff91036078451c831d056233cc36640f3833613b4790902301e6230251cc2eb1c7d15ee2bd8bff146b20f44ba492197fe1ad410d84ed0af620f41e7851112ea27644d28923130a23fc139862b1ff202244df887b138e245e0fe88150f9b336432e46b597fe15ec2bc821b139e171628889e8879f2ffc2bd8579139d0bce1c4827b0d51086e2e2851117fe086c4138e4f05e6262c2e2851117fe086c4138e4f05e616c4307883d0c7638bc51a42f38af6245c4d9869f037a16c429b8373107a25d4137902684372ffc10d87cd04362ffc2bd89b28437198410d8bff132d08c630785af1a5d086e2e28bff043615ec41e801506220bcc0de89750c563fe414e823085e7183c41e80151d4639542d78d650732004c1b1835f1d3a059a118c94b0cba387c18e86dd130a24841ab827305e6096c6f686d8843718ec1e78bff1476198451c831517fe0f3c31585c50c1e20f400a8b1114e227fc16d8231033613c46b881bd008a38ec6528e230d8a1afc35a86d304362aac1928d9f0505086e0f88fb5043604dc03e867694732ffc1e785c5107a18dc8248a358c561444330860f14e20b6c137883519be1b1c1b987030a6e364400e864f15fe28e457b43cf97fe393c51a831517fe1714307883d0c7a08c40de84f10caa16bc5228377079d29162bd89a4846318ac3078ea31caa16bc1cc835f1d3a08c251acbff146a393a51ecde308821b9a51ac5c517fe15ec31e8511146a06f451e83cf06ee269251ecfc106e60f3a51cce1f204928d67518e550b5e40c24cdc4e5133506e66e381b90d8d28be25984b9165917165ff863707dd0ed62e283b50ac10b560e581d30a1a1e0213fc27f05a9201e30288070cb1289e18d8e5e870f0e1c7e049fd9ede1d4c2e783f493f3038c08049f78e2a067482049f39e0a11e24f7c511185a0d7c6dc48d791ae254a4f4c3911f8127861298e80935f13c46b84923924215ec49d899503e225e2490cdb3129524764d7856f136524664d984af137d245e2bd84b9136524464af856f12c519ee29d853f0c0a19ea484c0150a76145428b86a8920702d4051826a91bf036c13548d991b218dc20c899691b315ec2b989d486770cec32a48d78ae6257a020c041047123364458573112d097e1c88e6504bd0f8e2a7851507c5232e69d80150f8b3d8c3e28fca91930c4c2098e28867318bc19c865c8d3b1a747db8b2c918f231c59784b711b1231e25e84af11bd22f627286549167009c00981d891572dfc2f8c5f116fe2642454cf3f0bcd139e23184e709c7266c07084e2914f3dec13a82d0913f1434305484d9ada256a412c3131ffd205630884630c15200e21c844901751f561b98d668f5319442f3478d896612fc44846a981fa1aa23b6caf1095e2b92387c6050aae12a21cdcf21073640ba36bc6d7115212dc52246d7895e12f4455414f81c2053a354c0f500511a9e272876c8d3b12dc25788d685030a04764467b8c9e1232235c46b0f1917d607081008acb29b416d8a3889a72b8445e42f988c213b417c43a7898240ba17cc4c118210ace08582b285df0f9470142b98b561592136c19b05f108ce27782b8833f25e449d898f131a265447c898902d309cc060c1f110f500260048adb119600240608233119600240b480c181822ab458488cb00121844276883d1c3629cc5008273033e249c56a826d062228f440a82ef1ac636dc36b8fb516250bbe51e861109da386c18e88c905b22342136cad501122be427686111fa2398c56f8b1303e221ec17b8b010db21cd4574419f81822ab4465883d14e609cc004808915f2188430884ed1c362c241bf831501f62c044688e63147a205422b82d916263704285867a818303044658009033e08ce1928bef061218442768655028a398c6be82330fde200c7ee4233864a0c246fd8f02833f002446580c102d30c240abc5ad202903be3878d2c8183264417780ef033e05a441e8009119608cc13680c104e6055c1d3827303820b6c14586270d7e1b4c5ff8b0b15fa3ed42319034874f25844638a3482af18442768e1b01120e9c26981571465134e13981c105b6189c2698afc874f16842df862b0a320e9c7cf44d388c63de46db81371b95055e27686111cc6386c51a84631ef2055c6db8e05013228bc453833b01060b740858c1e818302247bf8a1714d207040608bff095629b4459856b0d5109b646589090f52244413882db0c4e09b2119c0891efe18442768e1b13c2)) (q (ReplayFast.packedGroup 6 0x26ee1d18d00932b387c1888923010a1cf40ce80db06ad264e68089918ae2275a4c4cec513b925c675787010e5a06844b8493b89ca07f2422c37b17f22112150c2a1008a353a2abc55705a124c676289da815f12240574923815e073c2e243d786ee0f5a2b4c5690a1240ea46ec4bf09662372490c92f02722d6248ec4e50a09244603c807504751fee2d680791d291db63fd8726802b1dec00a8e02871f2cc42598aea870728bc3b641ed839e07b418b80af05420e0c1c786b291fb18ac1c3860a91f3142c35748c7888a00222acc5590951230608589409173183c18d85b11e1922ae4478595111913d627a8e28913f13c436847cd8eba02b425347b582161c3e7bb8c848ba703d407e85d28da318b447e46918bfe1c3a344c325146d18f64558ecc875f17f48104393803e0e4a1c3c603075d0b2e0c382ca86c70d8c6aa42b78c5a0ada17dc2771f8d0b1e28a8386823f0bec08f40e9858e03a231dc6b90d11104620885988c732fbc368405384ee2f72019c03300a50e4e008839280d7169c035410d918e2cfa062c0c50219174e0f687b48507392414141a18c3a06822e2c0470eb515162288ef289cf16bc29c44839a2e347c1e38c1888f7139c1fb80b7021207921efc66112310ebe30487cd1ef10e067cc856085c318ac17043698c2603f476a43358ba61cf209ac1350f010b86063889e85ab115c800417b99c234040bd8cd0855f0cd47f4413587021aa2060c19b09e2038433b40018cc2000200ac1170905000600080c1002a131c3454015802a23e2075c97505ba226a00ac0c11172005206fc02706d2113a00ac63d0d3e000448e8a3511360054488868b04de324426189be802b03dc000801501be03ac07887ba81d70f7c34540df8002005422384370dce0a7471f40c18002005406088f901be0e3416a890881bf1a7c000801501be235c17040df8d3e28d447c88c10c7218ec31e88b90002030402d869f123a20f400a85c501be3fc409a80eb0bfe26fc757810b0df611ec36582ae81bf1a7c4d280c1000220f400a81cf0396026c4a580eb010626fc0858101053a037c60f42af8216387c32e831d20320abc2a28ac681d7130c39d84a71bc631f407583ae826b247430980150a7614e47f883730d1a193c23f87050d22038c31689bf021604d40c583df0a09171600a838f03a614fc29d864f0a0e17fc2e288fd137e3c1475786fb0cd2387c139898491fb130c0c048b991720002460c69f113522e600a88d68eb30b74780471194fa12f445c46a783a631121d6c3ad0d6515be33089628767413450d42e191fe15bc47e42d38c561a9a060c1030d3e000446089110cc2000408188c1002a1a7c1d984c7088e03041c6867b05a60b82060c69f1242000408188c10eb200541d984ed087a184431b8923163a16d41378c1d0e2203045b2856b16d51c46498856b125d0306388856b1696283c5ac80c115851c465088b4f16b62d843888ac684bf16bc12f43b3886e0ecc2534923907a2a442b58a949243000400a8313088e10dc47c86e711ae33ec48bcf5506a523e6000869f0c6e005447c48af949a12dc45748f99f22235e2238586919b10ac32c48c189da131c00a862b03011d6621e88c0894f378c716873a8767111c1d98de30e76130c3ac84a69197186430d8a8485c3131c17084650f0103ce1d983a10a2203cc8228be8919309bc52f48c182fe109c81b48238c36185c54740c3862e030a40dc5fd1d39201e300873c8ff3143c1f386b48fa709cc74d469f888a0002318c3410cbd17c632e8deb065e1b7435045738c2e15ca2d5c60704f609f43468d608acb0094009810089072f6c2534405830e04221d4c7d3129e0b74442413385423f5c09942f5865e0cb4401419f816a081c0cf421b9d66113a0cfc3230d0103ce31884828003000446c819f000203cc18c856481e71014000819f0b56086c2f885a911f203cc4c489950c361a7c287893b010618ec18890151c963514272898f0752114c35a89791afa04dc17a46b584e6208a34fc405043600044c488f9033e16ac2f885a913f6020c31d8311202a392c6a284e515fa0bd409b81391afa2a9a2f8c5f1080b00040cf85ab080a0c6440345ab802a16b445581cf07421a7c7488515008e1aa44648f1e880b10140cf84ed0d6a16a472545738c32186c541440584361ad42d48573033e00046a2894711fa268431d89d306ee020c72584e5138a0f9c0288e7d0809086e2d58057033f000446c800111ae067c10d8e27118117c600085f0833f086c308819f0b5a07820cfc7f91036067c49d481b8ff223e20cfc8c1087e232c46685a90106086c27687f90c2200040448c1d1036067a466c7f91311232e3fc80f2918323042b587f9132123063fc800113251fe600088d70002236410d87f91c4e1ad23fcc83d0c6e1fe417588ca8ff3000410d86b50ff210fc2d4826f09da15cc308800113a6251c47e89a1010630740448983137607c443d89c51037118c7bc81370e7223323fcc573107a25c210dc001043623622b2c4f10ff1086e0008565043635122b2c00111ad086e10d856501e609bc16d8617002a265441a850f0d7e19a42258451102e26322b2c21b0d6a000441e8a6d0aca09bc41a86c70e0618ec66f8d9106e62bf421f8d61046b13942e24041808208d210dc00111b2000410d480789e2) (ReplayFast.packedGroup 6 0x18042768e4b01fa07642da801f066b1104219873c860f008408342ab80420c44281835702f70d440bac0db049609aa0b3c6a51b7d048e1de840b06e1047e0b38d008187072c1c486a880430014188861301861e64301802103c208cc20c80cd9e7e03341ab40218622030c3cc827b1ab616ec11983af00420d5c0b281ae8043181c30182651b9236e40108334819b059408f81ae8187033400280c3039e0c4430982890f1218f40f0822504563cfc1ab8da103060024057812304ea05ca057c78d015d05ce40e8167923e05ea0aac66101d503363e28d3a818707340e381cf000a184c06180cd0b663e34216850d0532059a061c0c3039a071c0028613019a3cfc07a8299024639ac300836b0656113a091c31105a50336066800481870014309822b03c100b66ab84310b3d005e1e983c7195a32640b98c4e800b21a400b8005028e001401688450622005c2a18122805b005c1888613000a398c2808bd3002e001401683411b6d00b600280170b7e001413380170b420c4401688311d0500b67b785990c0e04ca002c017051200142dd802d099e08042a183ef182e330c0618caf02aa0d0c1a68d0519da00bc670824f19a205d4155811d190905d6636897682ab0c44002802d0402133c00b854307de171446d80091a2a223c1bd8894818700b426780050402005c2a183ef182e16ec7bb8c8502420552016c845000b001400b827906220114080805901c23d747d88306800b0a740028017062205d406181cb0a26168c20788a70059103e06b8f4882eb3b1410084cf07de236c0aac485113904ae1298204800b0a74002402d9bba168c28983110c2600b2002c311000a0d5c00b8ddd0b46144c18886131d0600b63a9840f191100163d3867902563b14100831107de305c6578357190a05d418882890d4a3a0c628802d000a3f5c0298da302f5001610781cd000a05542fa8c9a914f35bc1a7401790d2005a335c63f0cd64062209c9371182220a0b7cdd31f323d8a01dc8c302de332200bc017114e00ec1cb8413009500ee01d8845099e080448488a78076005c2d4853f1e66145402d83988247080426780090c261d7c09188f30551211617488a689ff37247cd835288ab011c4fc441388263d721cec9451292211449f403b8076115400b83110c2623bc22a88eb09fe2d5c10086130622005c1ce890991e60aa400448f38aca1d2a1cec049073a23be2d48d4689ff005c18884cf05d2190c27f86031b8604ca475c455002e0c4430985ad1a8d06660ce819888ab005c188829d008a0a6433c8d3b020204cc01288eb1a9a04ac21f82011eba11541dd82a9111523ae6c584ce91c732ac64b8c4d02e6301a3e2cc2b0f8917962f2804e8247104c1cb41118222048a00bc0170eb624c246dc679123e340223bc4771621229e67c87988f4f3b14267439d9dee0e723adc66113b11ace6d18da5069d005e43480168a370ef41544017802e146c02d8f5c802f146c00b86370402133c359853b1d462db415481e28d67146c00b86370402000426781d3039e041c3598a9f053a3402359c2a90e960094080451b80121acc00b86370402133c30982a9077a1d2c315851b002627e2359c3970af7105402b44858cc2226a0bdc17b1a0110667058658827f198453a40d1809e0ccc2da4017862204fc16b848501a21e64303875b099e080433c8047007214ec359801682f7321466882a702f50cd6301833520710346242813f05ae184c26782010cf203440e98869113a247c14c8101004a039402d8d650af60eec1548419162915ee2888e730af5034609f82d7062203442428017027e0b5c33c8201099e1ace1f7891e8cf30c447bb82770541005e100801711a112d610e8ea8802f23cc00b88da86d70dac6ac8ff2890b31cc09f40d181a2352a214c3f905a7140c1ab4061827e0b4c05780608653069c33c40af913a12d44e04061827e0b4c309806105c621a424280af01ea046c14b86b30f4e10a419447a781ea15fc07e80c7052e0aa43158f608d670ef429a457f85c62f84323421b8c0a180410d448589da0b8c30983d901ea046c2bf838913ba1214725852f0af6264429a457f85c603d408d83d909da0fbc72584150a6a206c31583688a6b22744e089770a6a042c640453593820e944eb43f981b63762194c62b1fe502be1f7829d1211018627683111c9602bc3a5842907b21194246850306ae0d4406d824b00c102be188886909da392c30983290552140c1ab835101b6092c13580af044236f41f78cd70856109c67e857f0f4d0ca62768e4b06520fbc1d1cd010a060e567c08ca286530c4429a8389072a1e646f38d5b0f3e1aca180c5af06010b4e2648b5683ef368c6e481f70f3107162dd82770652229a09fc13f09562d5c100413f9d8a26644c48ec5099e0c444c982e3027e3fe431582d30f6a26d41d1823107f2071447188e792ee042c4e048e38e1e320a1d1c3a3002e3214471810b11d5238e4228a928f6b3dcc32e470f934e0f9c4e441c591c6234c47383771d5a0f9c73f413f899e04fc1188589136a07144c8870f1382042c4b841c591c623bc46988e70ae20e941bb81c4827f133c1d187b5002e1c3c09f88eb908a2d3209fc451021604fc549401791c6005c47547b5899e236c59987b514fd264e4c48ec5099e0c444c98ff90c5626ec49181071329))))) (q (q (q (ReplayFast.packedGroup 6 0xfc2b2850302de082c1cb835309fe0c741ad802f0c7a1a7c1da890112ee261c4da83f70a96380c4e4403f8b42013a01dc57f0622184c027864f0435005618880c51fe20ba417180050c260a2401d803f06a605946a385a1002a031c004820b013500ce450803281370e5c1ad810f013600be6038cbf19d200bc66e410f9806339c65e802f19b500fe1a1803f0c9e141201fc0c5072e0b8c7f88f9b06860af41ad8017000a3f8401d85650afe0ba472585e709ca300422582591fce1ae46a982050b8200240a7803f01370f5434f8bc3129900fe6558c07025e238a019ca090976229200bc033002e00fc107809a818b022400240619956043c603401798ee300c6668ce7002e329a019cc77180633346738ca71896005e65e824102420312002cec5000a005c07d84ce805b03ec1cb402181ee0a743dd40178d1600164348061005a00142448033000a0c44010801709da0ba471480af001100ce0108005062203f400b861309da0b8c07a811b005a15fc1748055038a4054664809b0d520d7c7148e63031a00cc0b9824f0d3e30dc4a640338bbe1d7c2b0863d02e500b6010829d002e00842bf82e9000a00b401984ab09da39ac300860508ca392c00484ab0bbe1d2c2ae863d065100ce3098311002e001401080330afe07dc7318481052e080c354843b0896140c28e80c2843710ec22585030ebe1b32101c021002e0c4430981f71cc60014019857f040610ec22585030185080e07a8613004e03f414b857f05c100ce010800503ee005c2bf802d091a1194019800883ef13b4002419f86220d4c0af8494818f09e41888d79033e3f72016c0c70059071618880550e8a122c714417991ce2272063c5a90a2e14f2016c5a90a7a14543544017818e005c0e28179002e001401082e3018e09ec17480090912008c08d801107420e442a1809b08ee07dc2c4882904061aec0168aad14e6249c57c8adf02d22802101cf7d1fb907de0fb800111a2249c57c8adf1402020c5738c2083ef0fe40b94179802e031c0bc81c5839600220bcc021004600442bf87bb001100b6269866114e22b744ff892502d22bda00bc021053a031c00b802d0af61d12016c017082e001401080c709120b8c011811b07420e442a183f9005a07dc0b98661207d05ce6288ced1986321410b8412802f031c0138023002200842bf82e90f760fbc00b80330e960ca2019c74b0551005e0028021002e0164063857f04f60c4430980330a061104091c43301871b9c48b40338902147200bc02105d2031c008857f00461eec1f78027018612ac171811b05ae05cc1dd8503090605e401383bb07de008c08d85350ae618fc3aa872d002e169c10d824506f226844d2899d0342268a00bc5730c7e3df460080270776008c08d85b507f2048c101858d03620aac08480171796304c5f38c0f0cfa2fd41ff8032802f005c1e38d8082e7031c002848104f6184c28e412387f208444a289371106250449e810b06f231ea063c0c702e60022063c021053a00140108123018e3c4417180f502360ba40b983ef06e60b5c05782f2818f001407e8307000a00842bf81c501ea048c0b982e30c261af401480c706be0e1440d8417091606347258251049e15540d7859f0b6909461288560860f0014244812285e714d415585730c7d0aae3aa86eb0ea21c7c1558d4305a719844ea42ab939634844dc42458eaa1cb43a8871f0436350c42089d28437272c4e789b9034227320fbc001005905ce091800500420e242bf86a8824700842bf800500c203d410d8009004200142bf81f7038a05cc80686a90186048c22084330bfe1cf20b9c02105d200142bf806101ea086c1f781f7062207140b984ed1c9603f43548f7d18020ef428182450ab618c2122c353065a0c9412281af0b4e2962122c5b5040a14841088371128e251449e822387ca091210dc0fd0f7505ce002848d0c9e05ca0fbc021000a15fc07a861301fa0a5c17041c588ca1aa20b9c0051cd6030e00284871c95018614e8020805b008416b8061126100864348021000a0c440618005062200b407e879904f6181c30186090b763ddc6ad80f50042184c14488450a860fbc00481c50d7a12240bd83af19ee3c8c2d2881b03ee0fe41a780af1ade05ca0e2c02d0f3218240028e6b038a00841888059085100b6016800500420c44061c5a1202900b60108005055600b40e283af01860b4a016c005055600841888ddd05e605ec1d78fd71166016407e82230a4200b410d842906d5086e276821b08521232179c78900090b4e02c8ef88557041c0e2c021000a05ee309811f8b4e0782010c1c51ab616ec0028021075e1e640bd82f30912401c004827b0d520d7c10586030c123ddc14481f7103602bc31e811e82f700140e287990c1239ac18882d3000a07143cc86091cd60c4401086130bca140c0bd41f78622184c0fb8faf069d071601081c5075e0aac0028307018610fc77c43078622071435982ab000a13b41838e6b0c02181423286451c5236e41b5c009015e146a0e2c2ab000a13b40108311038a10fc7148ef8838b001415584ed062238a40108005060e39ac30081c505990c1e15583110c26179416942ab804200141558307075e030c0108005055613b477c84151c950aae002802101ea0aac7358465020e0ebc2a7836a875f2f84042436b9cd6) (q (ReplayFast.packedGroup 6 0xc2bf829d0536184c07a80fd1cda00b41c687470b461e043008173037607ac7ba825482d325344e489db120227044bb898702d2269a12ac2550cb50a6645e8299049216d40a48ee10882201c7bc4299853216342c586590cbe308c151c32f02910a66272899b058a1804197865c852f0524012876484a31114001424f9bba0002124c0b5016e0cbc4fa40bd817a0916330803e817b00042b9863f0ea21bf43868661017a09046c88b4107ce2c5a05ec241017a364459840bd88ae02f426b813911fd09065a3801d1669089e7b78d6f0cbd086e31585590e75081631082f084071c2c75741f7892a28c47ee41df9a0e11f20e2c4e307ee02dc08484de806700cc3d841a98b3a165c2e88e80834f27f41b08752833f08d475887e4831b2b245588ab7158a15a4567417589e205d2066c497088603342ff8e3282eb12ac28241739a72077c32d405388a6014a0b7c2051ade124a0a6c5990b36147c1fa412d829a061c32e41278ce60fea088c9fd1ade08142e8865e821f18dc46e882c81bb0e3c25784b915ed03465918b4f19aa2cf2066c1471e72009c7f340bd88f22ad204dc58f1c7a13a46d540578b4a34ba029c37d10ba3aea025c7c70701011e62c80ba807f24645a1403b86f20182016c0fd005900ce0198b3b06ee0dec590403386f20dec58c402f8fc207c4408402d8a1a04d2010c52d1cde0df4591401782222ff4651812118dd001e3018dde800721a40014005835e08f42d38ca08007001c0028003009a0c443098021002e184c188804d004205d471f40078006001418880070b763104017863504ee184c11981cf0066014c150846d095200b4033403386d20e9a017c311000600bc1a78005000e18d413b8c410b76184c01982d1035200ec67f8511178a27e201dc0070b76001431a800304ee00cc7bd82d080670c4400285bb0c6a09dc6208613054211841d387a1035a14cc0ec402f800a001c31a82770b76000c0198345005e0b341d38233039e0da2019c00700060014023802f8c6a09dc62085bb0622184c4fc82a105a21a4474540078622000c0178357000e00ec002819d102d00be003800504ce09a41d78816800f000c002839f0622001c0178233039e1acc1f7803306ae376c01f839706b6333c63d8cf1180e0a9c0938886807f13043c14033800a00bc00bc23304ca005a017c311000600bc1ab8ddb033a001c00282990066016c214803e80670be4099402f800e0ebc001800505320114720810f068a011c019805b005e3d746ee84a680670c440994017889a10ac39d400780060c443cc80070466005c1ab8165047a169c0664017800e08cc00183111ab600141cf82651fb6005c2028345008e248c00183ef072e0d6c6788cab11c604b46034017800e000c18880171cbe248c24585d2802f000c3cc860306220d4430480051bb612a46ad8e01000e08cc1328fdb0c2605bc303839f07de005c4fc845506b600ac6788c4d192e31ec6038d03199e0a8c05e80dc802f13041d3835f0735001e001879904f6181c30186090622356c002839f075e012c1a78357063a10146b78ddb1b4e1dec2548007074e14ec00483ef042200cc00b404b82ea000c18887990c26180c304816f1c820ebc303800506a2376c06b84a904d6001c12683a713f2004c2f083b8808f13047c2403b86222f847298084805f184c01d402d84ee184c4fc82a10aad0056330894a800f011c7914003802a15fc17480050c26000c27b804b00ae08cc0168e410336036c0b9800704d6380c0608e11016a18ec6cc402d800a15fc00a800300ae09b427b804b0166016c11980590622184c078802d0336034420d840b1b260c846cc8e10805b066c27b85048007184c1888005002a000c010834d135e0d0407b8e7507f20994110868109e211342138f7d1c0e1eaa010c4f10ebd000e00a8613000600844d7852f0c26001407d82971d860e62010c015000615fc078802080070054016818d0622184c1748005002a03ec027809b04da067c0d385b51efa0fbc0cd84ab05c60a2414e8003004e1d9470187ab044e00ba0d3c4f1033600142d3896f01e203dc43a419f802a066c81e409b800a15fc04d418d800a00542bf84f10eb9001e20d800682e7102c204834682df09243564015802a0d04087cde30009031e15481a707920ca2062c73b0856129a04dc44b102d005614e80148077072c288883b08d600a200ac01500b60054002803b09823d74751853b0c0a17fc28a809b06220d4c15e8df10952001201dc0050136001400a831106a60af46a9853b01123d7200bc943127e23d449b854b1271005601d85030622001401d84c11fe212ac174801507de005c119805700b215fc1a98009073a0314105841b042103161908323066500ee174801507de005c119805905c6001401d8ff10aca03141a18ddb1b4e031c0cf84690942380a063c00904160844019839c818b13bc282402f86b600ba00bc005002e13041888ff109560ba400a83ef05c6000c04dc3431bc5000e1cb82d706a613fc15e835b180e33a463d8ccf195604840018895113a0ab4455401785d200541718005062200ec7f88017033a376c01fcfe10899005e1cb83ef06a613fc15e835b0012005c6038c7b0252227425c888e80770b8c17c8004802b10fc00a84ab018a0c447f882e905c6001430982890076) (ReplayFast.packedGroup 6 0x18bc13b8107062e057c14e82d101120a8208ac1d3000e18bc13b8613098637d46ee84a7015a0adc08a83e282032ac41f38ac081eb001c13b861301ea05940af829f008a0a7408082a101ca327c2aa887882cb03d400380678c5e09dc309815f053e011414e810105420394033415f8b76001a0aac16f041503d607a80070672046417d41358c261cfa083c107000d04ce3a1805881fb181413b8613050213ec0f440df8c26155478c40c799fe196a05ec0091be2031a003c00704f20c2c309817d064a02f407e80de822310ac32f40fd9e1a03a6110826c81bf001c05e80030616033205ec00701be08cc05e40df800e09e40be83250616037c0748225043a0d4c309830b1a8d03a606f8007064a03a45e48165118503a600380df028a09e40be81fb03fe0c9435d8fdd055e07da06fc007017b09e4001830b064a1aec0a28fdd02be02d40518353088a09aa02cc5d10b9e02ea003c0bd1d62016405e8eb101d2037c00383190006066c22384370185037e00380bd0632184c2d38c8a817b001c30980bd1a7a037a05ec0bd0006001c30989af198a227c07d80e90b62169c08840e9800e037e0018319019b33140cd88d7088e111421b80c30d1209b432f85d104d502f605e843d000502f60018007198a235c00380fb0c26000c662889f01be198405e808701f902f606f80bd1f22033400040bd8006111400380df01f619840748003198a227c0cd817501d6017c3a886fd13e615cc59c80bd14f903f64e78135134903a60018cc5113e11145618abb155e2ad46318ac681bf000c003861301d218ac4138511010a03f430580df0c26182c07d813301c611ca074c0070f3e04cc07d8613135e168c2d485b117f60b4c0aa857302e631b40748573002a19844ec87f9138d05ce4d8893f12d626ac4d4850f07ce115c35a4111930e27044da889d13a212c40884169865a1752003c0070f3e04ca0a7c73b1bc60964197854c8267378c197873b04b21534001411b8b961cea018c3e50ea5001e0038bff006104464ed8977138226d44e48205134d0436231823511f900c6018800700061f4446b4031800e000c018805b9d62235a018c10d07be016c119800705ca209c08680010cc2232c075805f0ea21bf43868031022205a408d850b20023c14784824082372d046c88b5c821b001c00188d70c8e000c263862b0f6a235c3d6876f0eb21ee207ec6a7075a206a02dc007010a016646b8002807f06742c340319586248458f400784a2001a016c9b1139a268c4e98c631379001e016803f000e01644ed89d712ee261c4e089b50a1e09cc22886690df63abc44e400798da001c119803f005a1d6c0008573000603f40868f8f0a16015c02d89a10062225a02dc05b08a219844df405b84e623e402d837d05ba2232086c11b130103f63ad8001062e184c2d881ed117a0b5c5fd805701d2016c16940e988a63c1a02dc50f200219843a8891900bd015e33089b2805b001c01f879f062e0ac4001861303c216b46008249005a071c02b81af03f2153202bc2610a9900fe00383170c26169c45e80e9000e0c5c309805701fa04cc001879f00b63e440a789d1007e29fc54b8a9b14ee22d42b4403f80b21b8c139803f021a142433486af0df626d41be81bb11a500fe01f89dc829f2af455b88bf09620632099c0fd0c26001c18b805701d2000c3cf805b029e04ca0b4c1670b2a04fa0b3c66114f9053e0a781558cc226920a7c661026b26cc4df8c6313a902f637e80d1166a02f459841338f3e000c02d8f8e823725f44c1897f18c625ea088c63f0cc21d4455a8769155d03f600381cf0a8503a60bd8006817b142416a405b85ea36da02cc059150e187454b40598c3e18845a840078622016c30980fd000e01647e880bd04fa046c7c8827b041605e205ec6130622001c7e8815500b6184c18880071fa23e44001808501fa09ec3048135048a05ca003c0fd070e001c0b4800701fa016c21a8f9104fa046c04c8110807f269c4eb85691369001e0018445000e021400180fd04f6182409a83870179001e2b98085000603f413d8609026a0c4402d8603086a3e44003803f0cba0cb419780e90dba0d5c26c8017090900fe7c882d70cc2269401f89b30b2a273a02dc05b026603f41c38169010a03f4001860904fa09ec3468781070e04cc2d580bc826703f4042827d000609ec3468ddc821328340418b1a81fb03f430981c500060c4404287991fae042422282988213000c2228311038a03f409981c51f22053c07e87990622059c001843d1eee044400184c70211071607e8003010a1e6402281cb005a17d408081c501ca3de20e2c003010a03f43cc81cb005a016c2b281c5088a05a405ec1550179071628985a3044e06a46e689fc81fb000c22280fc83773abc0ef837d163503f6001843d01f905e64988179129a261c0f88c6682e7017c3a88661136615144df40fd8c260a6c07e857f038a3e447bb809902e606ec08841c589ca1be414c41bb81fa3e4416b824500be1d4437e8661048236444d9417381323e44001861301ea131c14c814f021204460bc89a7129a22dc48041098cc2226c4d289c7137e26144a588ff010612dc61840fd8536184c118800301fa0444222856505ae09240848173017a05a20b9c4e5038a07f427086011e1504467f885650462168c45e811081fb))) (q (q (ReplayFast.packedGroup 6 0x73c01681b50c5603f407c8611021a04b400a81c10cc2261447f89a5138e020c09c8099184903e600a81c10cc226cc4c280f91349074e55d84af156906d6016802303d603f601680938c6e021c2b7402d97fe073c0fc81fb004618dc0438093063a00b404480fd03823b8c0fe862713a503f649c89371282074c3728882805b073c0fc81fb0046014407e81b503823b8c0fe802c83f709bc1388966836b24e44a081b9127d024e0fc8051039e008c31b80871bc636dc32f81b50b6e070404989391292250449e850b03721ba449f81071ad907e60e780230c6e021c4a8895503f618dc043894f0c360c740fc808912b2221425b866a83f318dc043894f0c36255c2ca80fd03f107ee31b8087039e24d46db81fa836b18dc04381b483fb36dc0a38341197507ee04c865f1a723d5c10841f98c6e021c36b41cf804618dc0438325039e003c417856f03d719844a5897513aa0704367402380a207ac7c7400f86120c940a28d7d03da240c0a58023001e0094715828283d720f45ff863700a207ac0e7808703f225144c0899f139a23ec13881f103f602244dc887b020e270a0fdc9ad01fa06e44dc41f98c6e01440f581cf010e278c51f890b12c2287c51481f104e607e40448a4b10f6041c52841f980a218dc0f581cf010e28a450f827312c2295c2878823148e07dc07e8a4a83ef12bc228874e839f021c184832517de20f40f687ef016e0bac0e741ed810e0bac7d641eb80a23e3c2df85a10e7607ac0f681f7202a1ea419e8f5683ef01440fb89b9037226b20fbcab3157212bc0cf41ed8c6e0144043895c83d70c946db41e98b8e051a023ccc509e23dc402340e9863e03a4614411f8c22047a0ecc3790011074e49a880b126d073e6bb8351032a171a0e6c25906a5072e7e1825c838f382432c41c586ba165a0a8c15104fd06ee267850481c7038c248418d833613c4060887e80a320f40284173862a322a028c0df00a205cc08a40518cc206ec028818d062a13d44ba41bb831a01440b980df018e18dc3db8661144617a452f8711206506360dd818d00a106ee33080c70c3618fc3a886c102e6037c41a896282f727ac39e40cd819a05ea0dac2eb197503ee18a80fa831b12ac345417b87f221aa0bcc661148105ce1e7805081f7183c78640c58cc22922028c13501f601444b58173088a03120b9c0c502e6150c07d8f3d02f105ce0b980c51d4203ec0288a7b018e18fc3a886c10cca223a0b9c0fb00a2037c4ab405180a212bc25c854302f6031479e844502e6299a028c051018a031c0c683731d21067e2f588470c7d06360c687510c7e17b466f418d8dfa11fa028c17b018a037c02884b9088a285a028c0df02f628642a18961018a241c06380df1d42288430b863f0ea21cc428785a90c1e01444ef83131ba622f40f78ea51439014606380df1d42288430b863f0ea21bf437087e300a2285c2248e91102e0dcc1d9405186ee35a40288c1b14360bbc50e417b8a86037c0bd861b018a3cf4063818d0c7e1d4437e844512aa254c1bb847e833310ec061418d81be12e4257844502e628ca0bdc5430c36031407d8f3d018e05ec31f81a50ea105ee22281798c6e08040b9ce890e76172407e820d1ba503f66f18fa108961a22062c0fb01be031c33080c5144603762f487110c7e1d4436086fd01f9031607d86611366037c33089630a86198430d80c7106a1b243ab863f097a23c407d85430cc223fc063861b106a1b243ab863f097a1b1c381801d0d7e360c06e8173018a26fa0b9cea306e605d402d817281bb12e42558add01ba162457f8e8908a634b409c8aaa822b198408a41759dde20d20b9c45311c90596175835681f703ec1c684c70cf503ee27680fb02bf0c4c72f40fb81f604d606f83a8822b2d8c4b140fb822a198406f80c701f6037c2d4860f09da031c31b82eb1be60e5474840fb932e25d44b18089207e03ea08ac661022a3a8409a411581be031c31b82eb02be1ebc08a83a282bf13b40af80df0c6e0bac2d4860f183a031c1d3853b0ae602643028b6d091a0594255863f20661d440d2896682df06540cc416592a624d44af88f712b2255404183a5188d057e330813581be031c44d899712ea258c25f80fa822b312465d8ce3042e366c44141079b0a11ea07ec835051a210c53e40fb84de0b6c1468d9700bd03de81f8af7096e233a07ac30d03fe1042035c6530479010e03580431fa503c671282f704e6288a06fc637010d031e2a18000810f001c5f680070c5e09dc30981070466057c0e681c7033e019c08380871ff2001c19c8337198a064a043c15f053a019c07b80f101be021c15c80c7000e09dc11980c51b52231206fc0870756019a043c00700ce057c06f83190c2613c40438e2901ee076400f842281bf037c063815f000e019c18c82770c263c342da81c701e20a7406286df1189037e0af81cb00ce001c31780fb04ee031c18c861309e23c3419c85310c160a7406f81150f99037e13a80fc818f019c003815f063218bc13b861309e23c342d385a31fae03dc14e81d91b5204d400f82d11d92126c3ae40678c26001c13b80f500ce041c06381cd053a0c5c317808913f20a84302821a818f041c18b800701ea059406f8de680cf001c063806681bf0aec6f140c782ca03d4003862f04ee1e8423081b501be031a0b2c0f5000e) (ReplayFast.packedGroup 6 0x7b640c83b683d70bf414341e9893e06b20c1c183015107962f18c7883c3107c5b489d483a710ac63c402f805e2202073c0e70aa638420dcc60f0371070e3068d3c837f0e343c041b989ee37420dac021000906962e5821883470b5c5e8419f911a0df44474199827229520bcc1391b89059e3288356820f0dec08340d18382034209fc4ad1d95048e22884ad1a25041e1d2861d1ace1c0439681070cb102fe6ab80bf0839045606d80bb087609aa083c5b7202503f62d9822b031903c603c8075047103b644d82df12c501de03b807900ea384411d40c580f23f3204dc637010e008e1d48022813318047b8405780ae1f6a011c023000e016e04c84f7062a375c2fb805a813333140cd83150882161c091405b998a0cd2011c523001e0054003863700462bcc115886a8047001c291800f002a18dc0114057804e21ca011c19b09e20c541758f4304520132010c22f1e85003e0eb8014800f06d41d48021000e148c2bc843d0011001e31b80070042008c308800f0b660782007c02300b615f40108637001e198402d802100ae10fc0168ee31295015e011805b0afa008431b8057001f35cc00740578042016c0118089087a19844a78e510a160ff421f87f313ca293419887f11456017c82381f104e61d440e181bf031e1cc422c845b08ae160c1f48e1c8047008c01080ed00460c241928e490042015c0bc802100460c2419281451c92041c02bc30903d23f42011c021004616cc02d84ef0132026c21f8cf51d3e015c137861b0a16067c0fb84ab097a198425188e08137008421f8167033e198438840998046008427785b300b6142c04c843f1d3e026c062861b0cc228ac0788a4c8133008421f86611445008e04280210132008c0bc4099804213bc042805b0a1615f401180fd00be02643a887310882161c12482c507ca0fac2c086e710a103c613981f6813713bc3ae8a3d09563e840d1809880b7008402d85b3013618442798d5c8137016c04d802101db3dac70f409b80b6026c07680210b6613bc74f8661087e2d0456581b9033e2d4c255875c81db0084076877f01ba19841ef805f033e1d440d28a7c8137016c4b0809b00421dfc08a40dd836e28f204dc0ed0041016e011802101ba148c02d809b011210f400480f10cc2284a078c28f0cc21d445a984b300bd026e01084f30c22169460e8089013619844f88a0b03a6228a04dc1c10cc200b414586270d8a0b943918ac7169e074c0cc405b804603744b0808900b61984457405b8c22008427985a5183a026c0448e5100be1d4436a870d0cc2016c5158a23149a294c22b81392002135c078850703c903760118021027e0c240f680dd064a39240f580fd033e281206ec1ed0046008406e86610efe21f20f6c13f004225840f5c30909de375c0f4c5f71c3d04fe0118021010a04fc0bcc0dd01fa19840cf8a0681bb0084277828f0ea217a406e863e827f0214011802112c2045604d8107813203f627780dd89561d741ef40998cc2017c5248a530ea2114c779405b8cc22432011c43f0043148c06f80230af20004010818d0c6e0264592805b001102662bc856b0002075c7b184450b7a2b62011c0990042008c06e80fd031a06f409f826f0cc21e7459340dd85ca008c04c802101ba03f616d813e81bb06340de813f04de189c3308b2281a33f246324099804205e4011c18d0c6e008c0eb4021813200840c6863703ae008c08a402183d606340de86610c6e008430884ed03ae047c0f48d5d045607b4083802d0c4e1e745b580fd0c5638e2016c271119100860c681bd0cc2075c01685e903f2008406e826f194a1e7436286c90e461d5c296863f06fa2d042e5876301a1008659e8a950eda00820fcc6610c4e39bc13787250e4e29f438186c906fa30120abc31302ad07ae0c681d70cc218dc011896283d318442768e1b03ad071630281c483cb0f940f7859c83b30ce431780590cb1074e25b86192065073e2688b28836b18dc003419991da321c451418d907a063202dc82f1f5208fc02d832506dd063609a801482c7148c0ec415b8ca60bfa077c09f13ed022e0b181e4802b20f40288099002a056c19280ef01160d04197879f0b21033604382ea8117014404c8015019a056c192808b01de0d041978baf02eb063411689ae81df014404c80150c6e021c435408b80a2026400a80cd01de056c197832d064a022c2758cc50cb218042a684dd008e3dc41fb840d04ca009c814408b89d6169c0458d5d1d3e17dc3e1415b80a2026400a8637028f021c51c40cd8c6e014404c801501de0c5404380cc821b302c32c40ef907a014404c8015198a066c27883150c6e021c077815b0cbe04341978ff9028d056e2e1810c828f0bac350410d998a066c18a844b033103be7318db70bee0cbc6f581e8813318dc000809305ca3e42049c497028e098c1348767065e36da00ac83d0132005431b808700a23e3c049810d0cc225d44c288ff134a056c08f8089020e27644df89c70a16115c09c842101dd056e4d9883506fa1b140ba87230bde149a086c09306260c94744814501f2197c2db8661138e25d44d289bf13b2142c7df40fd92662b2c6da8b5c81a3047c39d865f063a074c1388dc10c4e1afc36386d30e061d347d980d081f307fc0ad4099907a0054016c637004730ac0438f6302de3c9a00ac83d0046)) (q (ReplayFast.packedGroup 6 0x198444e40eb8a2200d40558661113a188c37681691ff218a40018d891f26012411f853b010216bc73b81e6814303ac05040298e8600a2076c31b032d01de18d807681d717341f640b3827238e462d40ab81d6001e0848245000e13c408280eb13ba04240768963015626cc26386110f92013471f824b135e02cc41e809b139e289c08a410981d6021a082c68b000d03ae6c4889b099213344d9800312c602ac41e82d912e9001e44d8007020a001c14480c395b6040a055c0ab01d62772055c0c30212226c0558a8912e9042631b8108818711d448c85e9021a000431f87510dfa030a086c0eb13ba086c4e780fb0213001c44d40eb913618a44ba826f08ea0a2464889bf0156040a003c0eb1366022400340eb810e258c4ee80eb097a001c7448021130a30f44e3400793ba03ac4df84b7010e258c081883d12ea001c7bb82eb106a273c3ac86c909121d5c127805e820b3b144b140ab844e26cc73d89dd015612f438180c39b2200844e340ab8d8e1994043896281531bb4001409989921a2a045c08b0042263c0a180990f12262c0458d4d0956188c0018e1f12a630f44bc40998116000c173895312d2222c33286bf01161b2c13782d7111639ec4c680ab1b1d022e4cc808b03c5012610882c71b3e16c47a38048811700d400440818c4a27bc29d407f87ce04e40ac8c5b1b8e05dc36286bf0d8e1cd46c186d30d3634b426a8e2502ba17bc22e845f03e607d4040807f0b02109433f404b9f860fc2021ceb50f463cda014c0290085011e084892c80572ee4012c3c71769008604c8021028a3ac436e865d0c0238047bc4021828a13940128021021a101432f4021804a02640a284e50042028c220802b05ca07e449d402b804a13940a2802101460b1405280990896175c2c584470006040c04590148043008404c86890152021c015824506a900ae01085e3049a237a012c02504da197432f824d01b6011a012c099004220f4344844701b601340128c7903f90096012809900421a242238003088208d441e81450cae00ac0258af3102a162c0a4404b923a139443b84cf06b2046c3b2402b89ca0c5401080990d12033c0b8802509b6111c0018441046a050441e860d0ee60414305801103d5009601080990d12111c48e80030882036c026900b057a08d406a837f0282054c41e84e502fe380c26e825510ee04147f6865908620044015844f0a760d6c00481e118f632ac27c8c0680430514272827b004209f426e842709ca051413d802104fa137475880c30626009478985f70cb21f0c2c98265019e0d92010c27b107a3ac409e8111065a153404c8715009a008431181fc80430084758827b027a04441968313028a20f404c8715009a05842a680030336012c0fe41499f860fda025c4e50c1a1dcc0da40219d6209ec09e8111065a0c4c0a2883d01321c540b0854d00060dfc0cd814109ca17ec300846308d239840f68021020a071c0d780110095026627280991199030e272858519e90096272814504f609f426e831307ee00940a482090146161c061427d8c0211c4151865c84f70c4c2728f7909c204342fd846f1a6610bc13983f6822309b4088871484f3402441e8a6084ef2fdc52d427386263c4a075c83d01d5096e1c6824e84b3204c42d8f9681cb0e3427684c7008a039212ac6230c5a133a0fcc2971bfd00d6222803503f2139421f85a904aa137201ac5a910ae00d212ac4631c9900d621f80350ec907e612a825b1e66096473d8445087e07e41b182730c460a52139d00b0a0a13c412ec4ed0205096e12a844504b235ac21f85150731096612a85a90c1e14dc2ff86410c8613f419d80a884af3abc23f83771319095612a808703f2091469d4255887607e430785a9006a26bc225883d17fe021c344865d1aee17fc29b80c30ca63d9c282413f84de04fa128cf2d0a7109260438245907a0baa080c101159907e60fc834b048907e60fc8349048b183c47741f99f5a07e40b7883d0f3d07e62d4860f1152140419f4035887e111412285130b52150c29b81f91912405401a8e32848b16fc35b41d1864632320e4c0b1173502e605c806705ae05d66c5889c826b18dc046c067011902e641e813480cf05d4639883d00ce0ea44bb406798e602e4033417598e602e416c82dd00ce259207fc1711fca033c07f408d907a0ea404688b081730b5c71f804d198a02e406d86e6811b023445d40478c02011a05cc2d7016e013421580b9015a13c408a81c90cb218042fb8f7102e9072616b83251c7d00a62898cb50392074414283f30051090641e8006847f144429b83db203501263ff8e55203601243a4423b98be2f940908c9c847309c44314131814a093425240ff883604c472d40e5820603fc072848c804720f401188ac846709c40e08c6503e20dd43ce871d04b60b5c3698fab069d08a61758b9a844f1304345403183de00c426b42259186011441242218042075a10ec4891e81086e41e809a8433331c1528c70842f2a6c0118a9083ff075c0588ba283730c540dc41438006254c445883d05b225a207dc5a301f503d642f8dc6808716c4289814303fe391407a87970085084628886251b721d8405c8257076e20fa077c0a301dd082e0f88f2b1b8d0816273805083fb000c17541f99b6e16a442b83f7085e197a0fbc17101c20efa02bc7bf00ad) (ReplayFast.packedGroup 6 0xc4c043832b067203bc05d801f001a04445e380fd1d3d049e04d8bff1d720c4c7fc862b0c6e021c01f807302c9017e043805f00831d4433086c10081039618a8087123501de03b8714812b021c011404181ca258a008c0411f32004404a81268327115c018417f8c1e2a647c54177810e0752071cd9f1c2a11ca03fc60f01c5015602a807e82eb32dc2a1863c82e7013c1178662821b087c08640318da6360c09c80311c4905b66f7829080ef1efc03b416b9942127c10641538ab631e2024c08712b6224c6c484c91cf601240a989c28093362400e83c1009205ac41e896c82d7007405c84ab136e09bc310810b13561144679870909320e944e2415395b6054c4d5808712b63624255801d02d602e4295416b810e21320a9c0ab15b626ac41e801912da00741bd857715b6148c311801d078239ec3da8529072e31ec08589b6803b054c00e816b16be1ac44cb416b82a6007401a80090d6227220b0cdfb191d056e52a8b4915822cdc6298018803b00740a7c035118d00760438a53132e059c0a78325061220f404d8a8b16b208c402881bd1bc62d1c61986c70d921c0c3ab801d166a096c06f8212829f20f40438a5302ce053c433809b16b213bc0ad81610da22d1a0b3c83d05b62a2a0a7c867107a026c5ac805102c2053c5a34161957e021c52981bd1b821b243ab86c70e060584109825b049e1f5459a4161896e23920adc43d00a1029605280a70325052e336814a82a7054c33089c882a71ac404541499da2040a0a2ceb704ca00e46a8413b804625da08ec0ab0b72276a08acca504f103960168114815318ac31780e5069e0d440548623010e065408e87ef02763e4410c82170cc225da057c01902162594137868f192202bc4da81bf011504ee1a7862f01520d440ca87ef010e031c06b8df704d5031e0cd825d02bd02d6043808c81532fbc3cf4097862a02d4191813b03a205c41818e870609020e192865f0ab6323a039c2650e7901c66e088051d4d01be521890f0106279a036c66112c617a46698292805300a45eb405580aa051441e809b0f79015601a80550172051403680c7002a056c01088650372017c3cd84ab02a602a4427406d8172183c0ad802100de01c40de803510ca021c03687f3061220ac407406d812e4054786884f02a61e6a02ac75102b605ac0b68055010e1b5434a816100de01b40b9815d0f2a025c60a40558ea21c340a2806f00e6015441e809b0292218202ac7510daa1c343988087028a015410d806f00e221840b9886d1ae620e469685ef1d4901563a8808700aa06f43608feb028a026c4008c330fd90156398870d0daa051402a81731c42059c7f5809a82e71bbc3f64055828a086c184814500de01cc4308e19109601540c6416d828a086c437416b806a02aa0b3c9610de620320b0c21b0289056e330814482a701bc039806d0d25052670c884a828b1f3c6c484cd0006056c3e78149028a36242668003098a12ac0a983130a52059c0b0415380de01b43c2877102a61f5a0b3c60d012e22f40b38e370ef9059e037806d1c6e095c733879282c301bc036878b0eea20cc0a9c20302b905263e78d8909921334001806f00da1fa40a98778828b36242668003099201bc03681450fd21de40a481538f1e18a439c87fc82933624266800302b505166c484cd00061e946c484ab098a133400181450292056c3b541499b1212ac26284cd000605140368071017237540a487050d9219940a9815b862a025c78a41538c521e1a0a4cd89095638dc26684c50c1a095c757885510b21e4441985af02e505160a286970d861bfc0a484790be602e41464149910a3abc3f5414580de01b40ae41439f5a2982025c087009505060cc8a2c824f373c11e411b8e2a059a08ac28b12c5044632781db1221043e0db8776821b05ac747410982061c5c6ce81f6820f040c3378d3d1c290416775801881ef07bc0be40eb8cda3fb2072cedd0cea0d3a06fc21b01ca198406f40e581d613b410d861101ca03dc3308e1b020903de072843d01ee0632082c8e9096e2d2a072c0eb010e12ac054868b01c903de04381d681d703ac10d869c81d700d41ef40df81ee00d408740d19b0a049a043cec5010d030e2ee80aa8103068c0b64049800614440b48629009214ec040839303cd02a6723805081330c4c1804019813232c400c4099913a03ac10d8894803303ac054801905ae008c0ba401981a2227405480c301a2227400c80a9110a03ac44a8099111e067c66f826f01bd0346075801901521984055801503ae19b433785670e55006600c889d01a214a444140d18032227431180d11c3e2222068c019113a02a4442827101d622540e086230ede13bc01085511126224422b843f0156042420080d1112e0b9444c40df8c52221a00cc0eb112a090407588950032150444e809b0cc23fac055401981d6225406f8019111202a444188990a160c5444282330172082c2ed843f0155037e07580a901220894055866103862272054c0df0152041206fc105112e1ac404580df111e03ac44a86231cf622442568106821315dc61d808a81bf000c06f84cb1139041606f889c81d700d405581050d6203ac44b810d111a00d405581091122188c04583a50ae20f5c7c9888e81d70424075410d8b5e0434307815b1a5d0436264825e821300d40558e7b020b)))) (q (q (ReplayFast.packedGroup 6 0x7402c80090b4618b403685ff0c06021c6ee854304a20dcc0d381bd0ce200a405c81150d8e1c0c0ef401d801201642fb8087020e150a004c01d087e00742228623004218b43158059003a16842ff85bf0b2e0d9c3178e331a46021437189d700da00240198397074a332c6b48d0d0a8e1bec65480a504b229da00ec0850c4618ac4eb801d0012090c036862d077a133c054401d80420f0400e80850c4618b4371862b13ae0164036862f0c2a17dc00c80b91d5e12c437d8091012a2a4c54d856914ed025638386cb04de2f8c08582b50a921262048c0b918a613bc2d28c1d1dd62982042c6230c5a270202cc62b0c46008c04280911f2201b40108091012a188c31780230c56275c04280590c5a1b8c30a8603015e2d545a680ab1db63dac58d40af8046006405c8eaf18a61c0437d8735195225cc54d8a6101ee395a055ca8716aa2d343518a0c815312b468e4091888a10fc3178023010a002404a86230c56275c02c80210c5a1b8c036861500660244052ca93027e2d3204ac6230127008c0438964812315b4357826f12e6048c5434085810a188c01a89dc810b188c04380850122024c04a8f6b13cd0256311862d00421b8c31589d70c5e02547b589ec812b143c30a826f031e1ca421e8f6b141a068450040938c463dac50a40918c4618b40488b5500da18bc4b98087020a2582048c623004218b4371862b13ae021c317861512ca143c010809104de1d0439a870f0fcd02460108a8d012229da042c0210c4618b4371862b13ae00d4043862f0c2a180c0428a2514aa09dc4b0850f0126290c1f390050d6a04dc35d8a2c8127143c0108087046206e4184890f02821f4c51640858042188c31686e30c56275c3178615010a25cc54685b9012229dc11886230c56275c287862f03720c2448a823914c102462dc850f179a0f9c39987370e421c4c1388e5914c1021601086230c5a1b8c31589d70c2a180c137808513b6143c3a087351cae1f9c7f181ef02fa0402042c26f0042188c31686e30c56275c30a8231010a2d5428787410e6a3f8c1848abc810b0414036c62300bf008c4da405180a220c202cc5090a1e2d9a028ce1f033637ec30186bb00423f72025c04b0b96309c01f404b8046021c025805100b2024c7c8805f00a2021c046804b00a201640498f91010a0c94195834500da008c4eb8087175e09cc4b280ab13a207ec3d981bd1a8208dc08680ca810b01b41a7809114d501b601180870626017e0eb80b1017232ea02cc24900a3188c70f862900a2060c3cf819d00b101465328d8c80971d0c28985a30c1e062c0118087004200d44d78195033a04cc0ec810f038a012c1e086b1003a0bac04689c1015e259448a80c7081e05640a1404b832a067409986b70a26168c307804b067e197a025c4ed0fe9008e02580230083057c04388b904b900b604284331479008e025802d0372021c0108023020616bc279839101a1008e41e80231c3e012c2a1802d00961d0c02080210c1e008c02880dd03d10146025851313d200b2020c02d0096144c4f4804b0a26008c307802100da012c289802d0b5e01040d4846d061e3f02020c04b0a26008c30780871c2e182a016c0230096183c010808700a2010404a802d0b46144c0d4835d039606b40aa89fc805b00b404480df009600d40208001012a01440de805e805b008c466802c80bf02e402f402d80820254025803500a206f401080a5094e00b2052c041012a021405286dd065e18dc04380a90e7602f42ad8164817b012c01a8041000202540428051037a021c329875d095604d402f40a980961444020809500a2008c307802100d900b6043802c814b012c01a8041012a01440de8021010e378c01640958656008c32e406d810e38540f480e31e2d01060118e1e805b037c3308963005a01040b382db02da29f2011c04b004601440438d9f0096008c028862d0c0600840438045014a02544fe80df000201440de8035017201b204ac04b0046025402840a5810e19c40be409b810e040a04ace81035604ac196865e8083000406f806c804718b406f804b0462025405c8309037a00d4317862b0c2a17fc0438023008218fa04ac04b0bfe0812011c38b11b1003e011800e812318b41a680a8811f19b400a4083a03a19da025c637009620f4088809b033633140108083014a023c466873c811f20f40258cc502221a2c31b809b0042066c04187ab011e024404a84f1062a17dc0b9801481370cbc0a3404b8096111441e809b1f1d012e088804b1c3e3dac025802102220c4c19280f91c3e180c35d817d010e063425a81610295012e0258df9013604b47c7404b825a012c05e842b1b5d02f602580fd0c6e04b412181110626021c2d980bd069a008c5d78d2e817b04442d9804b062603c421580d91ed61cf2025c111062602f4096804b065e3df47b5865c817b09340e6404b885604b408880fd0bae03bc3cf811101de026c2d382b301fa18dc096824301760ccc06a8095072e05a425583830946012c05e4169831a06f402f412d82220c4c04387fb1ec610ac0968bc908961b9a096c1111ec6021c18987fb02dd049e1928639191e058438d411182220254043843f001d044633080aa81fb20f43ef8021013621e42e5800101fa170c315812d103e19844978b5915862d9464a8a0e81fb3fe40b4812701df) (q (ReplayFast.packedGroup 6 0xc05c831509e2066c02b8015072e08940b88f7d018221a400c83ef00660184678811705860af408c82c1003e054413684691fb201da006c1bd002a00344e8401f89e203a400f40658b6613bc013401d803a362426484cd18f2188c0438103085613f4281806501c200f432880fe80cb021c081865d00423b3c041405983820a4a00ec01d0c46197463c80591eb6049a02cc42b01b61a2200ecd890992021c00e850309fa00a402c831b1e850166264809a803b00741328d89003a13f402c80ad016e054a02cc4cd005e0794226401d8042188c062801d035e01942a881811eb6132403488091c3e0162034c0c50c461cf46c484c9003a01940d780210c46197480f80ed013500766c484fd005e00746c484cd019e074c22640658c9e01aa031c021001d0006000817680bb00040e54059800205aa02bc001044101460008056809f0004730400580020012024c001117900f600089ae806f000470d402f800233d2015c0011f0500a6000822e804f00046ae40258002195200fc0011c61006e0008d3c802720f40668050801f20f401189c9010e256c0078d89098a1324358808b0956004c5408b2b168e09bc05c803519be0dec5a240138032004c775896c8027362426489aa801f176402440018002192c32686110c260422000c00f003e004c000843f0116183c3088397006e0092007c01f0c22183c0078e930001003e00f80130002003c308860f087e0d6a007c503172a006c0078b8b0242006200dc01b0115007e222800080271834309802f048a2de2007c60d0c2212742674001811e00bc5d7800101862eb2006c9b506fa269a000c06d001e003400f860f0c1a18f41f782670b7a00044a6400f801e007c04580290c1e1834013863d1702034c01e8065176a004c1dd8bb907860f845de4027801e007c014860f0bf2183432486130e32355c2cb806917020fbc000826703ae02c45ba400f801e00a41ec8026801f007c04580290c1a18440078bb907961fda007c611003e022c014860d07aa0f34007401b80ba006c015400d8c1e184c10781d7001900de1ea83d11769009e00f808b005218343088201099e00965d983d31779006e012801b16f900961e283cd16f5003e2678bb6801b0034107801f011600a4307860d0c26003c012802707de05d42f180010e3202c41ec83dd0121009e1078026804b007c04580290c1e18341de863d17722e0c01b8687004a2e02007c01f01b6183c3068613048e09ac00780db048e09ac2f1801f005217e42fb87190abe355c0d88e84801b083c00f860f0c1a184c03e804f048e036c006826b0bc61c64007c63d00b210fc007402780460162006c247001a007c014864b0c9202fc3a58d570d560ef40138f7d1f3e081a027c07d003e022c014864b0c1e1844324804f072e02fc031807b079a00f403a407b975608545d1407596ee08545ba404f80fa007c014864b0c92013c03d80bf00ea018a03dc01f0c1e18343088079804600ca03ac04f003e022c1e180290c1a184403a8215099e2e8203ac01f0052183430884cf1751018e5cf8215174d013e5ce82151749007e027800d801a01e400f8075019219342fe8c4303b9013e031804f01461834309808d0c1e17e4324808f175e000479d80bb017a10e42ba4063809e018c03d808f8c1a184c122407b8c221834309808d0c96183c3268351030e0254768843d011d013e03d804f00c7064404a404f80f6183400c8613011a192c307864d0c22013c13381d7015202c4031810916e9018e5c8860d0c260bac325864d0c220294055404f80f6018c30680190146184c046864d018e025c0a283510312013a04bc60f0c1a18444da80190c2639c47c880290c9617f432682eb0682029c3198109020602bc04b80cb1b8e1b1c38180d1170a2dcc09480d481a3183400c80cb1b8e1b1c381860f01a22dc409780d593a227042928d6681a3183400c86110c2617ec0928c3d18b2056a053c60d0c260bac308864b0c9a0292031c60d0032184c046864b0c9a18445cb8baf00c60bac5c680a5830a044c0a4407b8c1a0064051860f0c26029c058826700f602ec06882450c1a184c046860f0bf217dc3268baf028a2e4c1a88f9116f2013c1d882c901490346133860d0c260234014860f0bf217dc2fe864d0c920d341a28baf1f220ec42b18dfd0aa60b3c0d940a780f6029c13380a30c1e184430980bb01a219b433740d18c1e18345d18f91017b0ec42ad8718814f028c06382631005028e3068613011a00a430780a3014e034c06b8265017a008c00c80a901622e445ba82750155032e3068986818f183c2fc85f70c1a240c720826b00b204c47c84029805e00a205ec60f0c261efc38a81d6815f183c057866716e902be30780ab0cce2e42055c60f0c22184c09080eb170d013e0278b8880c704840318b80805320f401440a98c1e183430981d7039102960908dad171102563088613020500a63428029012a09942fb817a812b183c306861303ae008c058822881232dd41e98b9c810b008c058407b8bee092c6f440298052183c3068f9100db00bc5d783410fb10166307860d0c2607fa027cb7902422e4a017c60d0c260232014c2670c1e17e42fe860d0c2609a40eb8023102e02c403c807b1f8a00bc5cc401d9b1218342d68313009d002601180870c46259401186230042) (ReplayFast.packedGroup 5 0x1adc1f2873b00c603ec03683fd0272389436c86db0dea1c4c20184d708ae011a01ccfe509e2066c72d8676806b0104012c02500ca00d2012c0231f2200d40488509008a018c012805300bd0096043802700c6047c044800d012a00e47df883d004900d60438023012214247c880851cde1c9c3648033810a008c019802700920a441378034809f21e404840498382324c02c404380ba413a01ac83d027500ae31581a48043021c03d805100ee00460e08dc10d8a1afc39a86d304e2010a007c43f003a0114010801d07fa01240048deb001e16842df81c51f9e053400883250055003e02480090cb20074010800f001a0f9c01a80230b6e170c787804f01210126010800f003a00d401180490b6e170c2df8091001a0f9c787804f8e661bc47cb814e8093007403885ad0ca201246f5865b0d12027c04b85f0809337e403885ad0b4200d40a7801d0c56024430a86030042003c00680230a1602240438f970e3a1cbc752808d03de05f4047804917c6115c04e804e80e3007401a802300e20034222844317fe022c2ff80910446165a038c0710042003c00e8035088a008c0458379010e021441087250dee3b62038c01d0021012603e80810076070403840118b5a0c4c024800f0006055c222808b006a008c61582671ec610fc604843b089601e41cb8253017606541a981d10596004442485bd012215b43e04097810e2352011c02313a101be011806e812b008c08e40478046011a048c02313ad023e01188708107008c3ee408180462af203ec023149d01ee0118a0280ef008c521407580462c6a036c023120101ae011892880d3008c482406180461f4202bc0230f9501460118ab0809f008c530404d8046261a022c023134d00ee0118a0c8073008c4e040378046279a019c023129900a6011890e804f008c4b24025804625da00fc0231259006e0118914802f008c49540158046214a006c02313b500060228000800b0ddc045400389e2057c0cd80030d62001401c8d4901c9001600186b103360394345800304c213c40cd8315004e08b40b88005001e04dc11586b10036013c25584c3098e039c00682d7002a005c4e8400d8182066c2788e3f0106356c05c821d003208ec0068080802f26d44ed8837134d0016662813d0a99000e00e84f110d2000c05c8005002e022c00d819b003e09b415e8505006e00a41f78015003227444d38ff50075007e002822d0079005e278804d045a009a002c8690006006c0cd80c1044a3df400f80890232001456d83ef03fa005c00c400583360c542788025018205c46628bed1226119c7ec811b0e2a09b415f832700a2001200fc01d0036))) (q (q (ReplayFast.packedGroup 4 0x5c00a80b900a9006e0318041003602e4059401b8006007c082801a800b003c01a85b10626405400180630082378c544831d01e602e46e38c5b0d8e04e4381806b002e00147a24021810e0044013800b001a0c4c020800f00c6000c012804500da018402b862b1ff200fc02a80730d05004605c801100160034010800d012601040f880631b8e03d4362831d0e6a3f8c0488ec70b6e34d4022402180c60104043803700f6020c0158dc707ce1b1435f80550e6a360c0348581062a13c40cd85ef09ae04dc01c401180820bb4043800b001a003c01185b50172018c012803d0c5600840088037010601540344011810e0044013400b816a002c020800f010e009c01480348017002c020800f1b8e1afc363869b0052009407d86d300c60104021831d1bc6012403680470062115c01d404980d6064c03a404780c60db4036404380c601040bc806c8053018c17680870c56172c7fc882f0a323e9418e80f503de010c2cf400b801e002c17280248017018c0438077006e012c02082ed01f600a403780490272057434c86f50016011a024c009010e144c2d1807e808f101c201837302c60f941f38023001a1d4c72289e10d6d0106009804c805716dc015800d0b72013a015c3fd00c616dc17686b70b46073c01580910b6e16e40068f6f03de) (ReplayFast.packedGroup 2 0x26430285ff000214fa003c00f004900160438027000601940098005151200b2002c0070026018c002801900ce002404080b3003d001e02d8002800b000c21e8005091e000c27781ba800b066c04d4003801e001c043800b001a00441898027004216c480a8005008a002400180630082005441e801a802b)) (q (ReplayFast.packedGroup 1 0x1e003800d010e000c00284f3005e0214011800f087a0fbc63287270d92142c01940078006001421e800101120282000c007000a000c2d789e90722) (ReplayFast.packedGroup 0 0xe8005010e000400180070c5614440dc85af02fd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23547 : (runProg 6 (evenMask 217) (s23547,get4 s23547 0) p23547).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h20 h64 h74 h76 h84 h96 h104 h111 h112 h116 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s23547 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4347,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1060,Z5256,Z1060,Z1060⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6856,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u121 Z2956 121)⟩,⟨⟨Z265,Z4716,Z265,Z265⟩,⟨(R u121 Z1277 121),Z5473,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u74 Z2166 74),(R Z7276 u116 116),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3385⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z4919 u20 20) u84 84),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R Z1495 u125 125),Z5685,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z7764 u116 116),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3712⟩,⟨⟨(R u71 Z736 71),(R (R Z5109 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1740,(R Z6022 u116 116),Z1740,Z1740⟩,(R (R Z2740 u54 54) u61 61),(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4490,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1106,Z5322,Z1106,Z1106⟩,⟨(R u7 Z1993 7),Z6913,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z319 71),(R Z4774 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1336,Z5523,Z1336,Z1336⟩,⟨(R Z2237 u111 111),Z7449,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3472⟩,⟨⟨Z551,Z4997,Z551,Z551⟩,⟨(R u96 Z1581 96),Z5741,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u121 Z2551 121),Z3778⟩,⟨⟨(R u1 Z817 1),(R (R Z5143 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1764,Z6386,Z1764,Z1764⟩,(R u126 Z2800 126),(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4544,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),Z5370,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u112 (R u104 Z2071 104) 112),(R Z6980 u116 116),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u7 Z337 7),(R Z4838 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,Z5564,Z1375,Z1375⟩,⟨(R u112 Z2269 112),(R Z7549 u111 111),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3564⟩,⟨⟨Z632,(R (R Z5064 u20 20) u84 84),Z632,Z632⟩,⟨(R u96 Z1637 96),Z5783,(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2618,Z3833⟩,⟨⟨Z882,(R (R Z5163 u20 20) u84 84),Z882,Z882⟩,⟨Z1818,Z6716,Z1818,Z1818⟩,Z2855,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4627,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u96 Z1210 96),Z5429,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2112 121),Z7217,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4873 u76 76),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R Z1415 u20 20) u32 32),Z5663,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z7683 u116 116),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3620⟩,⟨⟨(R u74 Z683 74),(R (R Z5084 u20 20) u84 84),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u65 Z1692 65),Z5854,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2662 u116 116),(R Z3895 u76 76)⟩,⟨⟨Z917,Z5196,Z917,Z917⟩,⟨(R u104 Z1862 104),Z6794,(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z2908,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4364,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1073,Z5275,Z1073,Z1073⟩,⟨(R u104 Z1952 104),Z6863,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u121 Z2963 121)⟩,⟨⟨Z270,(R (R (R Z4754 u20 20) u76 76) u84 84),Z270,Z270⟩,⟨Z1288,Z5483,Z1288,Z1288⟩,⟨(R u74 Z2177 74),Z7309,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3425⟩,⟨⟨(R (R u74 Z492 74) u76 76),Z4940,(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5696,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u57 Z2509 57),(R Z7800 u111 111),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3718⟩,⟨⟨(R u71 Z748 71),(R (R Z5127 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1746,Z6194,Z1746,Z1746⟩,Z2746,Z4064⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4504,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,Z5334,Z1114,Z1114⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6920,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z324 71),(R Z4789 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1355,Z5528,Z1355,Z1355⟩,⟨(R Z2241 u111 111),(R Z7465 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3503⟩,⟨⟨Z555,Z5010,Z555,Z555⟩,⟨(R u96 Z1585 96),Z5750,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R (R Z2582 u54 54) u58 58),Z3786⟩,⟨⟨(R u65 Z840 65),(R (R Z5148 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z6478,Z1788,Z1788⟩,(R u126 Z2809 126),(R (R Z4130 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4566,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1161 71),Z5379,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2075 104),(R Z6999 u116 116),(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z361 71),(R Z4843 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1384,Z5579,Z1384,Z1384⟩,⟨(R u112 Z2280 112),(R Z7603 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3570⟩,⟨⟨Z646,(R (R Z5069 u20 20) u84 84),Z646,Z646⟩,⟨(R u96 Z1644 96),Z5794,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2629,Z3840⟩,⟨⟨Z897,(R (R Z5170 u20 20) u84 84),Z897,Z897⟩,⟨Z1826,Z6724,Z1826,Z1826⟩,(R u127 Z2860 127),(R (R Z4180 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4644,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u96 Z1228 96),Z5446,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2121 121),Z7249,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3327⟩,⟨⟨(R u65 Z427 65),(R Z4891 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1433 96),Z5668,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u126 Z2382 126),(R Z7710 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3653⟩,⟨⟨(R u74 Z691 74),(R (R Z5090 u20 20) u84 84),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R u65 Z1700 65),Z5860,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2667,Z3967⟩,⟨⟨(R Z966 u84 84),Z5210,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1893,Z6810,Z1893,Z1893⟩,(R u57 Z2939 57),Z4275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4416,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,Z5304,Z1077,Z1077⟩,⟨Z1957,Z6868,Z1957,Z1957⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z293,(R (R (R Z4759 u20 20) u76 76) u84 84),Z293,Z293⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),Z5496,(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨Z2196,Z7333,Z2196,Z2196⟩,Z3439⟩,⟨⟨Z519,Z4954,Z519,Z519⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5702,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u121 Z2535 121),Z7807,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3738⟩,⟨⟨(R u96 Z787 96),(R (R Z5132 u20 20) u84 84),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1755,Z6294,Z1755,Z1755⟩,Z2758,Z4087⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4518,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1121,Z5353,Z1121,Z1121⟩,⟨(R u71 Z2022 71),Z6928,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z328 71),(R Z4797 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1363,Z5540,Z1363,Z1363⟩,⟨Z2246,Z7506,Z2246,Z2246⟩,Z3527⟩,⟨⟨Z565,Z5048,Z565,Z565⟩,⟨(R u127 Z1592 127),Z5758,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2593,Z3803⟩,⟨⟨(R u65 Z849 65),(R (R Z5153 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1797,Z6602,Z1797,Z1797⟩,(R u126 Z2816 126),(R (R Z4142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4580,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1169 71),Z5391,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),(R Z7032 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z365 71),(R Z4847 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1391,Z5653,Z1391,Z1391⟩,⟨Z2295,(R Z7628 u116 116),Z2295,Z2295⟩,Z3585⟩,⟨⟨Z651,(R (R Z5074 u20 20) u84 84),Z651,Z651⟩,⟨(R (R u96 Z1655 96) u128 128),Z5809,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,Z2635,Z3859⟩,⟨⟨Z909,(R (R Z5181 u20 20) u84 84),Z909,Z909⟩,⟨Z1833,Z6756,Z1833,Z1833⟩,(R u127 Z2866 127),(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4684,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),Z5451,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),(R Z7263 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3353⟩,⟨⟨(R u74 Z472 74),(R Z4898 u76 76),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1464,Z5674,Z1464,Z1464⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z7746 u116 116),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3672⟩,⟨⟨Z702,(R (R Z5097 u20 20) u84 84),Z702,Z702⟩,⟨Z1706,Z5962,Z1706,Z1706⟩,Z2672,(R Z3983 u76 76)⟩,⟨⟨Z1032,Z5232,Z1032,Z1032⟩,⟨Z1905,Z6822,Z1905,Z1905⟩,(R u57 Z2946 57),Z4301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4475,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5316,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z1965 104),(R (R Z6881 u111 111) u116 116),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u57 Z3021 57)⟩,⟨⟨Z297,(R (R (R Z4764 u20 20) u76 76) u84 84),Z297,Z297⟩,⟨(R u74 Z1322 74),Z5503,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2213,(R Z7381 u116 116),Z2213,Z2213⟩,Z3455⟩,⟨⟨(R Z541 u76 76),Z4991,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u126 Z1545 126),Z5715,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2544 121),(R Z7817 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3757⟩,⟨⟨(R u112 Z799 112),(R (R Z5136 u20 20) u84 84),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1760,Z6354,Z1760,Z1760⟩,(R Z2767 u125 125),Z4108⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4531,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1126,Z5358,Z1126,Z1126⟩,⟨(R u104 Z2062 104),(R Z6957 u116 116),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u64 Z3076 64)⟩,⟨⟨(R u71 Z332 71),(R Z4810 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1367,Z5553,Z1367,Z1367⟩,⟨Z2256,(R Z7520 u116 116),Z2256,Z2256⟩,Z3534⟩,⟨⟨Z609,(R (R Z5059 u20 20) u84 84),Z609,Z609⟩,⟨(R u127 Z1598 127),Z5776,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R Z2608 u116 116),Z3809⟩,⟨⟨(R u65 Z856 65),(R (R Z5159 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1814,(R Z6646 u116 116),Z1814,Z1814⟩,Z2826,(R (R Z4156 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4599,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1175 71),Z5413,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2097 57),Z7194,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4863 u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1397,Z5658,Z1397,Z1397⟩,⟨Z2330,Z7654,Z2330,Z2330⟩,Z3594⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R (R Z5079 u20 20) u84 84),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z5825,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2656,Z3866⟩,⟨⟨(R Z913 u84 84),(R (R Z5187 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1845 104),Z6785,(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2878,Z4239⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4704,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1268 121),Z5464,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),(R Z7269 u111 111),(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,Z3375⟩,⟨⟨(R u74 Z484 74),(R (R Z4909 u20 20) u84 84),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1475,Z5678,Z1475,Z1475⟩,⟨(R Z2423 u48 48),(R Z7752 u116 116),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3679⟩,⟨⟨(R u7 Z714 7),(R (R Z5103 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1724,Z5990,Z1724,Z1724⟩,Z2680,(R Z4011 u76 76)⟩,⟨⟨Z1050,Z5250,Z1050,Z1050⟩,⟨Z1921,Z6841,Z1921,Z1921⟩,(R u121 Z2951 121),Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4356,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1067,Z5266,Z1067,Z1067⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6859,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u121 Z2957 121)⟩,⟨⟨Z267,(R (R (R Z4751 u20 20) u76 76) u84 84),Z267,Z267⟩,⟨(R u121 Z1279 121),Z5476,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2167,Z7279,Z2167,Z2167⟩,Z3388⟩,⟨⟨(R (R u74 Z489 74) u76 76),Z4925,(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨(R Z1496 u125 125),Z5693,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z7774 u116 116),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3713⟩,⟨⟨(R u71 Z739 71),(R (R Z5110 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1741,(R Z6094 u116 116),Z1741,Z1741⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4052 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4491,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,Z5324,Z1107,Z1107⟩,⟨(R u7 Z1995 7),(R Z6915 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u71 Z320 71),(R Z4781 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1346,Z5524,Z1346,Z1346⟩,⟨(R Z2238 u111 111),(R Z7451 u116 116),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3489⟩,⟨⟨Z552,Z4998,Z552,Z552⟩,⟨(R u96 Z1582 96),Z5744,(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2560,Z3780⟩,⟨⟨(R u1 Z823 1),(R (R Z5144 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1771,(R Z6394 u116 116),Z1771,Z1771⟩,(R u126 Z2803 126),(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4547,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),Z5371,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2072 104),Z6988,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u7 Z339 7),(R Z4839 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1377,Z5574,Z1377,Z1377⟩,⟨(R u112 Z2273 112),(R Z7562 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3566⟩,⟨⟨Z635,(R (R Z5065 u20 20) u84 84),Z635,Z635⟩,⟨(R u96 Z1638 96),Z5786,(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2620,Z3835⟩,⟨⟨Z883,(R (R Z5166 u20 20) u84 84),Z883,Z883⟩,⟨Z1820,Z6717,Z1820,Z1820⟩,(R u127 Z2856 127),(R (R Z4176 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4636,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u96 Z1217 96),Z5443,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2115 121),(R Z7225 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3319⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4874 u76 76),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u96 Z1421 96),Z5664,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2346 u125 125),(R Z7695 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3645⟩,⟨⟨(R u74 Z684 74),(R (R Z5085 u20 20) u84 84),(R u74 Z684 74),(R u74 Z684 74)⟩,⟨(R u65 Z1694 65),Z5855,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2663 u116 116),Z3927⟩,⟨⟨(R Z938 u20 20),Z5202,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1868 u116 116),Z6795,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u104 Z2914 104),Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4399,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1074,Z5282,Z1074,Z1074⟩,⟨(R u104 Z1953 104),Z6865,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z287,(R (R (R Z4756 u20 20) u76 76) u84 84),Z287,Z287⟩,⟨(R (R Z1310 u30 30) u58 58),Z5485,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u74 Z2180 74),Z7310,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3428⟩,⟨⟨Z503,Z4946,Z503,Z503⟩,⟨(R u126 Z1533 126),Z5698,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u57 Z2512 57),(R Z7801 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3733⟩,⟨⟨Z758,(R (R Z5128 u20 20) u84 84),Z758,Z758⟩,⟨Z1750,Z6202,Z1750,Z1750⟩,Z2748,Z4079⟩⟩,⟨⟨⟨Z35,Z4507,Z35,Z35⟩,⟨Z1115,Z5337,Z1115,Z1115⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6921,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u71 Z325 71),(R Z4790 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,Z5529,Z1358,Z1358⟩,⟨Z2242,(R Z7466 u116 116),Z2242,Z2242⟩,Z3505⟩,⟨⟨Z556,Z5019,Z556,Z556⟩,⟨(R u127 (R u96 Z1586 96) 127),Z5753,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,(R (R Z2585 u54 54) u58 58),Z3787⟩,⟨⟨(R u65 Z843 65),(R (R Z5149 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,(R Z6486 u116 116),Z1791,Z1791⟩,(R u126 Z2812 126),(R (R Z4131 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,Z4567,Z88,Z88⟩,⟨(R u71 Z1163 71),Z5384,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u112 (R u104 Z2076 104) 112),Z7012,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z362 71),(R Z4844 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1388,Z5581,Z1388,Z1388⟩,⟨Z2282,Z7605,Z2282,Z2282⟩,Z3572⟩,⟨⟨Z647,(R (R Z5070 u20 20) u84 84),Z647,Z647⟩,⟨(R u96 Z1646 96),Z5804,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2630,Z3841⟩,⟨⟨Z899,(R (R Z5178 u20 20) u84 84),Z899,Z899⟩,⟨Z1827,(R Z6729 u116 116),Z1827,Z1827⟩,(R u127 Z2862 127),(R (R Z4181 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4674,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1231 u84 84),Z5448,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2123 121),Z7250,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3339⟩,⟨⟨(R u65 Z428 65),(R Z4892 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5669,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u126 Z2384 126),(R Z7720 u111 111),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3656⟩,⟨⟨Z693,(R (R Z5092 u20 20) u84 84),Z693,Z693⟩,⟨(R u65 Z1701 65),Z5863,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2668,(R Z3975 u76 76)⟩,⟨⟨(R Z968 u84 84),Z5219,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1899,Z6811,Z1899,Z1899⟩,(R u57 Z2940 57),Z4279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4470,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,Z5307,Z1079,Z1079⟩,⟨(R u104 Z1961 104),(R Z6872 u116 116),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z294,(R (R (R Z4760 u20 20) u76 76) u84 84),Z294,Z294⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),Z5497,(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,⟨Z2198,Z7337,Z2198,Z2198⟩,Z3451⟩,⟨⟨Z531,Z4963,Z531,Z531⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5703,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u121 Z2538 121),(R Z7812 u111 111),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3739⟩,⟨⟨(R u112 Z788 112),(R (R Z5133 u20 20) u84 84),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1757,Z6310,Z1757,Z1757⟩,Z2761,Z4091⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4519,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1123,Z5354,Z1123,Z1123⟩,⟨(R u112 (R u104 Z2058 104) 112),Z6947,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z329 71),(R Z4801 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1364,Z5545,Z1364,Z1364⟩,⟨Z2250,Z7508,Z2250,Z2250⟩,Z3530⟩,⟨⟨Z566,Z5051,Z566,Z566⟩,⟨(R u127 Z1594 127),Z5759,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2596,Z3805⟩,⟨⟨(R u65 Z851 65),(R (R Z5154 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1799,Z6614,Z1799,Z1799⟩,(R u126 Z2818 126),(R (R Z4147 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4581,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1171 71),Z5394,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),Z7176,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z366 71),(R Z4857 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1392,Z5654,Z1392,Z1392⟩,⟨Z2310,Z7639,Z2310,Z2310⟩,Z3589⟩,⟨⟨Z652,(R (R Z5076 u20 20) u84 84),Z652,Z652⟩,⟨(R (R u96 Z1656 96) u128 128),Z5811,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,Z2651,Z3861⟩,⟨⟨Z910,(R (R Z5183 u20 20) u84 84),Z910,Z910⟩,⟨Z1834,Z6760,Z1834,Z1834⟩,(R u127 Z2868 127),Z4211⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4687,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1248 57),Z5452,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2131,Z7265,Z2131,Z2131⟩,Z3357⟩,⟨⟨(R u74 Z473 74),(R Z4901 u76 76),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5675,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z7747,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3674⟩,⟨⟨(R u7 Z707 7),(R (R Z5098 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,Z5970,Z1712,Z1712⟩,Z2674,(R Z4002 u76 76)⟩,⟨⟨Z1038,Z5247,Z1038,Z1038⟩,⟨Z1914,Z6832,Z1914,Z1914⟩,(R u57 Z2947 57),Z4303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4476,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5318,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z1966 104),(R Z6883 u116 116),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u57 Z3022 57)⟩,⟨⟨Z298,(R (R (R Z4765 u20 20) u76 76) u84 84),Z298,Z298⟩,⟨(R u74 Z1326 74),Z5506,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2219,(R Z7393 u116 116),Z2219,Z2219⟩,Z3456⟩,⟨⟨(R Z543 u76 76),Z4992,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u126 Z1546 126),Z5723,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2547 121),(R Z7827 u111 111),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3763⟩,⟨⟨(R u112 (R u96 Z800 96) 112),(R (R Z5138 u20 20) u84 84),(R u112 (R u96 Z800 96) 112),(R u112 (R u96 Z800 96) 112)⟩,⟨Z1761,Z6362,Z1761,Z1761⟩,(R Z2769 u125 125),Z4111⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4539,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1127,Z5360,Z1127,Z1127⟩,⟨(R u112 (R u104 Z2064 104) 112),Z6972,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,(R u64 Z3088 64)⟩,⟨⟨(R u71 Z333 71),(R Z4811 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1372,Z5556,Z1372,Z1372⟩,⟨Z2257,(R Z7529 u116 116),Z2257,Z2257⟩,Z3546⟩,⟨⟨Z628,(R (R Z5061 u20 20) u84 84),Z628,Z628⟩,⟨(R u96 Z1633 96),Z5777,(R u96 Z1633 96),(R u96 Z1633 96)⟩,(R Z2610 u116 116),Z3823⟩,⟨⟨Z859,(R (R Z5160 u20 20) u84 84),Z859,Z859⟩,⟨Z1815,(R Z6666 u116 116),Z1815,Z1815⟩,Z2848,(R (R Z4160 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4602,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1182,Z5415,Z1182,Z1182⟩,⟨(R u57 Z2099 57),Z7198,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4866 u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1398,Z5659,Z1398,Z1398⟩,⟨Z2339,Z7663,Z2339,Z2339⟩,Z3595⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5080 u20 20) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1674 1),Z5829,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2657,Z3868⟩,⟨⟨(R Z914 u84 84),(R (R Z5188 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1846,Z6786,Z1846,Z1846⟩,(R u64 Z2883 64),Z4243⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4711,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1270 121),Z5468,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2160 u10 10) u58 58),(R Z7270 u116 116),(R (R Z2160 u10 10) u58 58),(R (R Z2160 u10 10) u58 58)⟩,Z3376⟩,⟨⟨(R u74 Z485 74),(R (R Z4915 u20 20) u84 84),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1484,Z5681,Z1484,Z1484⟩,⟨(R (R Z2426 u48 48) u63 63),Z7753,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3707⟩,⟨⟨(R u7 Z716 7),(R (R Z5104 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,Z5998,Z1726,Z1726⟩,Z2683,(R Z4014 u76 76)⟩,⟨⟨Z1051,Z5253,Z1051,Z1051⟩,⟨Z1923,Z6844,Z1923,Z1923⟩,(R u121 Z2952 121),Z4328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4358,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1070,Z5273,Z1070,Z1070⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6860 u111 111),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2961 121)⟩,⟨⟨Z268,(R (R (R Z4752 u20 20) u76 76) u84 84),Z268,Z268⟩,⟨(R u121 Z1280 121),Z5478,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u74 Z2171 74),(R Z7288 u116 116),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3390⟩,⟨⟨(R (R u74 Z490 74) u76 76),Z4935,(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨(R Z1497 u125 125),Z5694,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),(R Z7792 u116 116),(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,Z3715⟩,⟨⟨(R u71 Z742 71),(R (R Z5112 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,Z6174,Z1743,Z1743⟩,(R (R Z2743 u54 54) u61 61),Z4055⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4492,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1109,Z5325,Z1109,Z1109⟩,⟨(R u7 Z1997 7),Z6918,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z321 71),(R Z4782 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1347,Z5526,Z1347,Z1347⟩,⟨Z2239,Z7461,Z2239,Z2239⟩,Z3500⟩,⟨⟨Z553,Z4999,Z553,Z553⟩,⟨(R u127 (R u96 Z1583 96) 127),Z5745,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,Z2576,Z3782⟩,⟨⟨(R u1 Z825 1),(R (R Z5145 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1773,Z6462,Z1773,Z1773⟩,(R u126 Z2806 126),(R (R Z4127 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4548,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u7 Z1148 7),Z5373,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u112 (R u104 Z2073 104) 112),(R Z6990 u116 116),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u7 Z340 7),(R Z4840 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1378,Z5575,Z1378,Z1378⟩,⟨(R u112 Z2274 112),Z7572,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3568⟩,⟨⟨Z641,(R (R Z5067 u20 20) u84 84),Z641,Z641⟩,⟨(R u96 Z1640 96),Z5790,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2623,Z3837⟩,⟨⟨(R Z885 u20 20),(R (R Z5167 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1821,Z6719,Z1821,Z1821⟩,Z2857,(R (R Z4178 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4639,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u96 Z1222 96),Z5444,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2117 121),Z7232,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3321⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4880 u76 76),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1424,Z5666,Z1424,Z1424⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7706,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3649⟩,⟨⟨(R u74 Z689 74),(R (R Z5086 u20 20) u84 84),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u65 Z1695 65),Z5857,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2664 u116 116),Z3939⟩,⟨⟨(R Z940 u20 20),Z5205,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,Z6796,Z1871,Z1871⟩,(R u104 Z2920 104),Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4407,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1075,Z5283,Z1075,Z1075⟩,⟨(R u104 Z1954 104),(R Z6866 u111 111),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z288,(R (R (R Z4757 u20 20) u76 76) u84 84),Z288,Z288⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),Z5486,(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,⟨Z2183,(R Z7318 u116 116),Z2183,Z2183⟩,Z3430⟩,⟨⟨Z514,Z4949,Z514,Z514⟩,⟨(R u126 Z1535 126),Z5699,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2515 57),Z7802,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3735⟩,⟨⟨(R Z779 u32 32),(R (R Z5129 u20 20) u84 84),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1752,(R Z6226 u116 116),Z1752,Z1752⟩,Z2755,Z4080⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4508,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1118,Z5338,Z1118,Z1118⟩,⟨(R u71 Z2016 71),Z6922,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u71 Z326 71),(R Z4793 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1361,Z5530,Z1361,Z1361⟩,⟨Z2244,(R Z7472 u116 116),Z2244,Z2244⟩,Z3506⟩,⟨⟨Z563,Z5027,Z563,Z563⟩,⟨(R u127 (R u96 Z1588 96) 127),Z5755,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,(R (R Z2586 u54 54) u58 58),Z3789⟩,⟨⟨(R u65 Z845 65),(R (R Z5151 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1794,Z6494,Z1794,Z1794⟩,(R u126 Z2813 126),(R (R Z4132 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4575,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1165 71),Z5387,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2079 104),(R Z7014 u116 116),(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z363 71),(R Z4845 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1389,Z5582,Z1389,Z1389⟩,⟨(R u112 Z2285 112),Z7608,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3574⟩,⟨⟨Z649,(R (R Z5071 u20 20) u84 84),Z649,Z649⟩,⟨(R u96 Z1649 96),Z5805,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2632,Z3854⟩,⟨⟨Z907,(R (R Z5179 u20 20) u84 84),Z907,Z907⟩,⟨Z1828,Z6749,Z1828,Z1828⟩,Z2863,(R (R Z4182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4679,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,Z5449,Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z7253,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3351⟩,⟨⟨(R u65 Z430 65),(R Z4895 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,Z5670,Z1447,Z1447⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z7728 u116 116),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3665⟩,⟨⟨(R u74 Z695 74),(R (R Z5094 u20 20) u84 84),(R u74 Z695 74),(R u74 Z695 74)⟩,⟨(R u65 Z1703 65),Z5866,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2669,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨Z969,Z5220,Z969,Z969⟩,⟨Z1900,(R Z6816 u116 116),Z1900,Z1900⟩,(R u57 Z2941 57),Z4291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4473,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1082,Z5308,Z1082,Z1082⟩,⟨(R u104 Z1962 104),(R Z6878 u111 111),(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3018⟩,⟨⟨Z295,(R (R (R Z4762 u20 20) u76 76) u84 84),Z295,Z295⟩,⟨Z1316,Z5500,Z1316,Z1316⟩,⟨Z2207,(R Z7341 u116 116),Z2207,Z2207⟩,Z3452⟩,⟨⟨Z535,Z4964,Z535,Z535⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5705,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u121 Z2541 121),(R Z7813 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3741⟩,⟨⟨(R u112 (R u96 Z794 96) 112),(R (R Z5134 u20 20) u84 84),(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨Z1758,Z6318,Z1758,Z1758⟩,Z2764,Z4099⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4524,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1124,Z5355,Z1124,Z1124⟩,⟨(R u104 Z2059 104),Z6953,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z330 71),(R Z4803 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1365,Z5548,Z1365,Z1365⟩,⟨Z2251,(R Z7510 u116 116),Z2251,Z2251⟩,Z3531⟩,⟨⟨(R Z569 u10 10),(R (R Z5057 u20 20) u84 84),(R Z569 u10 10),(R Z569 u10 10)⟩,⟨(R u127 Z1595 127),Z5765,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2605,Z3806⟩,⟨⟨(R u65 Z853 65),(R (R Z5155 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1808,(R Z6622 u116 116),Z1808,Z1808⟩,Z2821,(R (R Z4148 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4591,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1172 71),Z5395,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2093 57),Z7180,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4859 u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1393,Z5655,Z1393,Z1393⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7641 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3591⟩,⟨⟨Z654,(R (R Z5077 u20 20) u84 84),Z654,Z654⟩,⟨(R (R u96 Z1657 96) u128 128),Z5812,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,Z2652,Z3862⟩,⟨⟨(R Z911 u84 84),(R (R Z5184 u20 20) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1838,(R Z6762 u116 116),Z1838,Z1838⟩,(R u127 Z2869 127),Z4215⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4688,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1251 57),Z5461,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2136,Z7266,Z2136,Z2136⟩,Z3372⟩,⟨⟨(R u74 Z476 74),(R (R Z4904 u20 20) u84 84),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5676,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),Z7750,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3675⟩,⟨⟨(R u7 Z710 7),(R (R Z5099 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1718,Z5974,Z1718,Z1718⟩,Z2677,(R Z4007 u76 76)⟩,⟨⟨Z1041,Z5248,Z1041,Z1041⟩,⟨Z1919,(R Z6837 u116 116),Z1919,Z1919⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4478,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,Z5319,Z1103,Z1103⟩,⟨Z1975,Z6901,Z1975,Z1975⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u74 Z1328 74),Z5521,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2224,Z7401,Z2224,Z2224⟩,Z3458⟩,⟨⟨(R Z544 u76 76),Z4993,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1553,Z5738,Z1553,Z1553⟩,⟨(R u121 Z2548 121),(R Z7828 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3775⟩,⟨⟨(R u112 (R u96 Z804 96) 112),(R (R Z5139 u20 20) u84 84),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨Z1762,Z6370,Z1762,Z1762⟩,(R Z2770 u125 125),Z4112⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4540,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,Z5361,Z1128,Z1128⟩,⟨(R u112 (R u104 Z2067 104) 112),Z6976,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,(R u64 Z3089 64)⟩,⟨⟨(R u7 Z335 7),(R Z4814 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,Z5557,Z1373,Z1373⟩,⟨Z2258,Z7542,Z2258,Z2258⟩,Z3550⟩,⟨⟨Z629,(R (R Z5062 u20 20) u84 84),Z629,Z629⟩,⟨(R u96 Z1634 96),Z5780,(R u96 Z1634 96),(R u96 Z1634 96)⟩,Z2611,Z3825⟩,⟨⟨Z864,(R (R Z5161 u20 20) u84 84),Z864,Z864⟩,⟨Z1816,(R Z6694 u116 116),Z1816,Z1816⟩,Z2852,(R (R Z4167 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,Z4610,Z141,Z141⟩,⟨Z1198,Z5419,Z1198,Z1198⟩,⟨(R u57 Z2100 57),(R Z7200 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u1 Z398 1),(R Z4870 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1404,Z5660,Z1404,Z1404⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z7665 u116 116),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3596⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R (R Z5082 u20 20) u84 84),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R u1 Z1675 1),Z5832,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R Z2660 u116 116),Z3875⟩,⟨⟨Z915,(R (R Z5190 u20 20) u84 84),Z915,Z915⟩,⟨(R u104 Z1851 104),Z6789,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u64 Z2896 64),Z4245⟩⟩,⟨⟨⟨Z247,Z4712,Z247,Z247⟩,⟨(R u121 Z1271 121),Z5470,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z7274,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,Z3382⟩,⟨⟨(R u74 Z486 74),(R (R Z4916 u20 20) u84 84),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1485,Z5682,Z1485,Z1485⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z7757 u116 116),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3708⟩,⟨⟨(R u7 Z723 7),(R (R Z5105 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,Z6002,Z1729,Z1729⟩,Z2719,(R Z4019 u76 76)⟩,⟨⟨Z1053,Z5254,Z1053,Z1053⟩,⟨Z1924,(R Z6846 u116 116),Z1924,Z1924⟩,(R u121 Z2953 121),Z4331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4360,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1072,Z5274,Z1072,Z1072⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z6861 u116 116),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u121 Z2962 121)⟩,⟨⟨Z269,(R (R (R Z4753 u20 20) u76 76) u84 84),Z269,Z269⟩,⟨Z1282,Z5479,Z1282,Z1282⟩,⟨(R u74 Z2175 74),Z7308,(R u74 Z2175 74),(R u74 Z2175 74)⟩,Z3422⟩,⟨⟨(R u74 Z491 74),Z4937,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1498 u125 125),Z5695,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2507,Z7799,Z2507,Z2507⟩,Z3716⟩,⟨⟨(R u71 Z745 71),(R (R Z5113 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,Z6178,Z1744,Z1744⟩,(R (R Z2744 u54 54) u61 61),Z4063⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4499,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1112,Z5328,Z1112,Z1112⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6919,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z322 71),(R Z4787 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1349,Z5527,Z1349,Z1349⟩,⟨(R Z2240 u111 111),Z7464,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3501⟩,⟨⟨Z554,Z5000,Z554,Z554⟩,⟨(R u96 Z1584 96),Z5747,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R (R Z2581 u54 54) u58 58),Z3783⟩,⟨⟨(R u1 Z827 1),(R (R Z5146 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1787,Z6466,Z1787,Z1787⟩,(R u126 Z2807 126),(R (R Z4128 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4554,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u71 Z1158 71),Z5376,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u112 (R u104 Z2074 104) 112),Z6994,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R u7 Z342 7),(R Z4841 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1379,Z5578,Z1379,Z1379⟩,⟨(R u112 Z2279 112),(R Z7595 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3569⟩,⟨⟨Z644,(R (R Z5068 u20 20) u84 84),Z644,Z644⟩,⟨(R u96 Z1643 96),Z5793,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2626,Z3839⟩,⟨⟨Z895,(R (R Z5169 u20 20) u84 84),Z895,Z895⟩,⟨Z1822,Z6720,Z1822,Z1822⟩,(R u127 Z2859 127),(R (R Z4179 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4640,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u96 Z1223 96),Z5445,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2119 121),(R Z7236 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3326⟩,⟨⟨(R u65 Z424 65),(R Z4881 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1427 96),Z5667,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u126 Z2380 126),Z7708,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3651⟩,⟨⟨(R u74 Z690 74),(R (R Z5088 u20 20) u84 84),(R u74 Z690 74),(R u74 Z690 74)⟩,⟨(R u65 Z1698 65),Z5858,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2665,Z3963⟩,⟨⟨(R Z964 u84 84),Z5206,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1879,(R Z6804 u116 116),Z1879,Z1879⟩,(R (R Z2926 u116 116) u128 128),Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4411,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,Z5300,Z1076,Z1076⟩,⟨Z1955,(R Z6867 u116 116),Z1955,Z1955⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z290,(R (R (R Z4758 u20 20) u76 76) u84 84),Z290,Z290⟩,⟨(R (R Z1312 u10 10) u58 58),Z5494,(R (R Z1312 u10 10) u58 58),(R (R Z1312 u10 10) u58 58)⟩,⟨Z2189,Z7320,Z2189,Z2189⟩,Z3433⟩,⟨⟨Z515,Z4950,Z515,Z515⟩,⟨(R u126 Z1536 126),Z5700,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2518 57),(R Z7806 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3737⟩,⟨⟨(R Z780 u48 48),(R (R Z5130 u20 20) u84 84),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1754,(R Z6286 u116 116),Z1754,Z1754⟩,Z2757,Z4083⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4514,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1119,Z5352,Z1119,Z1119⟩,⟨(R u71 Z2019 71),Z6924,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u71 Z327 71),(R Z4796 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1362,Z5539,Z1362,Z1362⟩,⟨Z2245,(R Z7484 u116 116),Z2245,Z2245⟩,Z3519⟩,⟨⟨Z564,Z5044,Z564,Z564⟩,⟨(R u127 (R u96 Z1589 96) 127),Z5756,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,Z2592,Z3801⟩,⟨⟨(R u65 Z847 65),(R (R Z5152 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1796,(R Z6562 u116 116),Z1796,Z1796⟩,(R u126 Z2815 126),(R (R Z4136 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4579,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1167 71),Z5388,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,(R Z7020 u116 116),Z2083,Z2083⟩,(R u126 Z3207 126)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4846 u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1390,Z5584,Z1390,Z1390⟩,⟨(R Z2292 u76 76),(R Z7610 u116 116),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3579⟩,⟨⟨Z650,(R (R Z5073 u20 20) u84 84),Z650,Z650⟩,⟨(R (R u96 Z1654 96) u128 128),Z5808,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,Z2634,Z3858⟩,⟨⟨Z908,(R (R Z5180 u20 20) u84 84),Z908,Z908⟩,⟨Z1832,Z6754,Z1832,Z1832⟩,(R u127 Z2865 127),(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4683,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),Z5450,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),(R Z7255 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3352⟩,⟨⟨(R u65 Z431 65),(R Z4896 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,Z5672,Z1461,Z1461⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z7739 u116 116),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3671⟩,⟨⟨(R u74 Z696 74),(R (R Z5096 u20 20) u84 84),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u65 Z1704 65),Z5869,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2671,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩,⟨⟨Z1023,Z5223,Z1023,Z1023⟩,⟨Z1903,Z6818,Z1903,Z1903⟩,(R u57 Z2945 57),Z4300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4474,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,Z5315,Z1088,Z1088⟩,⟨(R u104 Z1963 104),(R Z6879 u116 116),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u57 Z3020 57)⟩,⟨⟨Z296,(R (R (R Z4763 u20 20) u76 76) u84 84),Z296,Z296⟩,⟨(R u74 Z1317 74),Z5501,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2212,(R Z7375 u116 116),Z2212,Z2212⟩,Z3454⟩,⟨⟨(R Z540 u76 76),Z4967,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1544 126),Z5714,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2542 121),(R (R Z7815 u111 111) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3756⟩,⟨⟨(R u96 Z798 96),(R (R Z5135 u20 20) u84 84),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1759,(R Z6342 u116 116),Z1759,Z1759⟩,(R Z2766 u125 125),Z4107⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4530,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1125,Z5357,Z1125,Z1125⟩,⟨(R u112 (R u104 Z2061 104) 112),Z6955,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,Z3071⟩,⟨⟨(R u71 Z331 71),(R Z4804 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1366,Z5549,Z1366,Z1366⟩,⟨Z2252,Z7518,Z2252,Z2252⟩,Z3533⟩,⟨⟨Z599,(R (R Z5058 u20 20) u84 84),Z599,Z599⟩,⟨(R u127 Z1597 127),Z5766,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R Z2607 u116 116),Z3808⟩,⟨⟨(R u65 Z854 65),(R (R Z5157 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1813,Z6638,Z1813,Z1813⟩,Z2825,(R (R Z4154 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4598,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1174 71),Z5403,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),Z7192,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u71 Z368 71),(R Z4862 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1394,Z5657,Z1394,Z1394⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7650 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3593⟩,⟨⟨(R (R Z674 u10 10) u46 46),(R (R Z5078 u20 20) u84 84),(R (R Z674 u10 10) u46 46),(R (R Z674 u10 10) u46 46)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5814,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,Z2655,Z3864⟩,⟨⟨(R Z912 u84 84),(R (R Z5185 u20 20) u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1839 u40 40),Z6783,(R Z1839 u40 40),(R Z1839 u40 40)⟩,Z2874,Z4219⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4702,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1265 121),Z5462,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7268,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3373⟩,⟨⟨(R u74 Z483 74),(R (R Z4905 u20 20) u84 84),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5677,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),(R Z7751 u111 111),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3677⟩,⟨⟨(R u7 Z713 7),(R (R Z5100 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,Z5982,Z1723,Z1723⟩,Z2678,(R Z4010 u76 76)⟩,⟨⟨Z1046,Z5249,Z1046,Z1046⟩,⟨Z1920,Z6840,Z1920,Z1920⟩,(R u121 Z2949 121),Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4484,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,Z5321,Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z6907,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z318 71),(R Z4772 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u74 Z1331 74),Z5522,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R Z2236 u111 111),Z7445,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3471⟩,⟨⟨Z545,Z4996,Z545,Z545⟩,⟨(R u96 Z1580 96),Z5740,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 Z2550 121),(R (R Z7830 u111 111) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3776⟩,⟨⟨(R u1 Z814 1),(R (R Z5142 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,Z6374,Z1763,Z1763⟩,(R Z2771 u125 125),Z4116⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4543,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u7 Z1132 7),Z5367,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u112 (R u104 Z2070 104) 112),Z6978,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,(R Z3095 u58 58)⟩,⟨⟨(R u7 Z336 7),(R Z4824 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1374,Z5563,Z1374,Z1374⟩,⟨Z2262,(R Z7544 u116 116),Z2262,Z2262⟩,Z3563⟩,⟨⟨Z631,(R (R Z5063 u20 20) u84 84),Z631,Z631⟩,⟨(R u96 Z1635 96),Z5781,(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R Z2612 u116 116),Z3830⟩,⟨⟨Z871,(R (R Z5162 u20 20) u84 84),Z871,Z871⟩,⟨Z1817,(R (R Z6702 u111 111) u116 116),Z1817,Z1817⟩,(R u127 Z2853 127),(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4614,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5428,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u57 Z2102 57),Z7205,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4871 u76 76),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1410,Z5661,Z1410,Z1410⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z7676 u116 116),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3613⟩,⟨⟨(R u74 Z679 74),(R (R Z5083 u20 20) u84 84),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u65 Z1689 65),Z5835,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2661 u116 116),Z3881⟩,⟨⟨(R Z916 u84 84),Z5193,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u104 Z1855 104),(R Z6791 u116 116),(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u104 Z2907 104),Z4247⟩⟩,⟨⟨⟨Z262,Z4715,Z262,Z262⟩,⟨(R u121 Z1274 121),Z5471,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R Z7275 u111 111),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,Z3384⟩,⟨⟨(R (R u74 Z487 74) u76 76),(R (R Z4918 u20 20) u84 84),(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨Z1487,Z5684,Z1487,Z1487⟩,⟨(R u112 Z2493 112),(R Z7763 u111 111),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3710⟩,⟨⟨(R u71 Z733 71),(R (R Z5106 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1731,Z6014,Z1731,Z1731⟩,Z2735,(R Z4030 u76 76)⟩,⟨⟨Z1058,Z5255,Z1058,Z1058⟩,⟨Z1931,Z6847,Z1931,Z1931⟩,(R u121 Z2955 121),Z4340⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23547 ok23547)
