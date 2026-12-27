import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s26439 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117656804573248) (lf 90117) (lf 90117)) (node (lf 3288653861) (lf 8265123229802647207990) (lf 3288653861) (lf 3288653861)) (node (lf 50033349713947) (lf 999895882554654768) (lf 50033349713947) (lf 50033349713947)) (lf 3244301)) (node (node (lf 253969) (lf 1117021359509012586) (lf 253969) (lf 253969)) (node (lf 12282388627) (lf 1080990361923141690) (lf 12282388627) (lf 12282388627)) (node (lf 8634112179769926238370) (lf 6493920523659648335884) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440961)) (node (node (lf 30238650343447) (lf 8412670144302153367576) (lf 30238650343447) (lf 30238650343447)) (node (lf 1144019320927797406) (lf 8855446073854818779212) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69826572574799) (lf 1071957876451164182) (lf 69826572574799) (lf 69826572574799)) (lf 3244399)) (node (node (lf 10805829787) (lf 136347495432220) (lf 10805829787) (lf 10805829787)) (node (lf 16040714443) (lf 9371954915616207143002) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 101166210482214) (lf 8121147447) (lf 8121147447)) (lf 1116976279800709144))) (node (node (node (lf 1335431) (lf 136348502523968) (lf 1335431) (lf 1335431)) (node (lf 7315267627) (lf 8855491097756464660534) (lf 7315267627) (lf 7315267627)) (node (lf 69825498701915) (lf 909804095508938760) (lf 69825498701915) (lf 69825498701915)) (lf 3277079)) (node (node (lf 1695903) (lf 1053925882802176024) (lf 1695903) (lf 1695903)) (node (lf 65424633159703) (lf 1026937269984591936) (lf 65424633159703) (lf 65424633159703)) (node (lf 131407143526567) (lf 828747003226963980) (lf 131407143526567) (lf 131407143526567)) (lf 3244363)) (node (node (lf 7896026205551422750854) (lf 9371927857734559154200) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11953868503918561476612) (lf 8486466160781729382484) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131407411994799) (lf 6272631663363885400096) (lf 131407411994799) (lf 131407411994799)) (lf 3408249)) (node (node (lf 53328528777233) (lf 1053965465221333020) (lf 53328528777233) (lf 53328528777233)) (node (lf 14698586323) (lf 8855473106447699329120) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 1071953475719970864) (lf 2039929) (lf 2039929)) (lf 116557561364508))) (node (node (node (lf 2483200005) (lf 1117009264881107028) (lf 2483200005) (lf 2483200005)) (node (lf 4228243499) (lf 981896874993221690) (lf 4228243499) (lf 4228243499)) (node (lf 140202699612319) (lf 747685501624123400) (lf 140202699612319) (lf 140202699612319)) (lf 3277089)) (node (node (lf 11879587985) (lf 9371765728147973521432) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925158) (lf 1117012562409111616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 59930565173291) (lf 8191029990041315360788) (lf 59930565173291) (lf 59930565173291)) (lf 3359063)) (node (node (lf 12416458905) (lf 8855491081263790243864) (lf 12416458905) (lf 12416458905)) (node (lf 129207314768067) (lf 9150621005030519259220) (lf 129207314768067) (lf 129207314768067)) (node (lf 1657386792662171696) (lf 7010555469509138186272) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3383707)) (node (node (lf 2886000675) (lf 1008906378532044854) (lf 2886000675) (lf 2886000675)) (node (lf 1761367) (lf 8855491124144743727206) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902529086) (lf 1071978769453793374) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 100064886734902))) (node (node (node (lf 106507) (lf 1144037459715145824) (lf 106507) (lf 106507)) (node (lf 4362477615) (lf 1008926169741606970) (lf 4362477615) (lf 4362477615)) (node (lf 1859683) (lf 104465953177608) (lf 1859683) (lf 1859683)) (lf 3359031)) (node (node (lf 7748434236364146507923) (lf 981868287690801176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244535) (lf 1144040757645852736) (lf 35738356244535) (lf 35738356244535)) (node (lf 7315742797) (lf 909808493958610964) (lf 7315742797) (lf 7315742797)) (lf 3539297)) (node (node (lf 18143888187405) (lf 116553870163996) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758972044) (lf 8486529212276024311894) (lf 13758972044) (lf 13758972044)) (node (lf 811059) (lf 792723698934480932) (lf 811059) (lf 811059)) (lf 83571943882776)) (node (node (lf 125355399856260) (lf 1144014369366474806) (lf 125355399856260) (lf 125355399856260)) (node (lf 15101255833) (lf 720658411603361814) (lf 15101255833) (lf 15101255833)) (lf 3252619) (lf 4295442443)))) (node (node (node (node (lf 286731) (lf 123154362794048) (lf 286731) (lf 286731)) (node (lf 162730942447652) (lf 8486511180285328752694) (lf 162730942447652) (lf 162730942447652)) (node (lf 12765696388194831515674) (lf 12348989520) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211535)) (node (node (lf 1187979) (lf 1117024657037197323) (lf 1187979) (lf 1187979)) (node (lf 1466517) (lf 1117021358502264890) (lf 1466517) (lf 1466517)) (node (lf 107598678076771388835266596) (lf 666609715362562060) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3547567)) (node (node (lf 84022336846697872777953286) (lf 8265105198911463276568) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1441187619047604256) (lf 8855464088253328293964) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69826438291503) (lf 1071939182068891670) (lf 69826438291503) (lf 69826438291503)) (lf 3375473)) (node (node (lf 10671579287) (lf 1080976068271767580) (lf 10671579287) (lf 10671579287)) (node (lf 62128917192721) (lf 9150621008329054142554) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986798679) (lf 8781442906086034505770) (lf 7986798679) (lf 7986798679)) (lf 100064618266652))) (node (node (node (lf 1597579) (lf 139646432968715) (lf 1597579) (lf 1597579)) (node (lf 1351106279309082636) (lf 9372026953419035902006) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 69825498701855) (lf 792714901499052040) (lf 69825498701855) (lf 69825498701855)) (lf 3162395)) (node (node (lf 1140957193) (lf 819738698957897752) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503480342) (lf 1117009263874179136) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711999717) (lf 828750301761896460) (lf 16711999717) (lf 16711999717)) (lf 3178833)) (node (node (lf 18143619768329) (lf 8855446045267516456984) (lf 18143619768329) (lf 18143619768329)) (node (lf 12027736546106338197510) (lf 9150566961834990714964) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140203773452463) (lf 738678304516898848) (lf 140203773452463) (lf 140203773452463)) (lf 3506553)) (node (node (lf 87045020344130017658339344) (lf 1080989262411497500) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14430134467) (lf 9150639026026098540640) (lf 14430134467) (lf 14430134467)) (node (lf 25233924212) (lf 909831590682116158) (lf 25233924212) (lf 25233924212)) (lf 125351036682251))) (node (node (node (lf 11074183301) (lf 1035945568885194763) (lf 11074183301) (lf 11074183301)) (node (lf 7449600047) (lf 1144026463994478650) (lf 7449600047) (lf 7449600047)) (node (lf 8265145767599913156766) (lf 87965493886984) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3408169)) (node (node (lf 1812111379) (lf 963853888912834584) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 1053965465221333056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 109412288176133265261412394) (lf 7010456383720266088468) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3391835)) (node (node (lf 50031738724379) (lf 9372062965723380514840) (lf 50031738724379) (lf 50031738724379)) (node (lf 8634058123378647646346) (lf 9372026969911710318676) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175186096) (lf 8191147090228696973344) (lf 16175186096) (lf 16175186096)) (lf 3506559)) (node (node (lf 11476967587) (lf 1080963973643714614) (lf 11476967587) (lf 11476967587)) (node (lf 14967038163) (lf 9372063008604333998182) (lf 14967038163) (lf 14967038163)) (lf 140204310388927) (lf 963870381587218443))) (node (node (node (lf 1155211) (lf 1117018061242564708) (lf 1155211) (lf 1155211)) (node (lf 7583834161) (lf 1080983764853276730) (lf 7583834161) (lf 7583834161)) (node (lf 6913024067) (lf 12348686344) (lf 6913024067) (lf 6913024067)) (lf 3359035)) (node (node (lf 46730922074117) (lf 1053925882802470936) (lf 46730922074117) (lf 46730922074117)) (node (lf 35738356211743) (lf 1144046255204073536) (lf 35738356211743) (lf 35738356211743)) (node (lf 925805) (lf 8191075027137100775446) (lf 925805) (lf 925805)) (lf 3457381)) (node (node (lf 1279039888305586188) (lf 128649974464540) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1695823) (lf 8855473100950141190230) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 101166076264484) (lf 2023603) (lf 2023603)) (lf 83567178874891)) (node (node (lf 3691372583) (lf 9371864823832450269238) (lf 3691372583) (lf 3691372583)) (node (lf 1843413) (lf 792721503199559712) (lf 1843413) (lf 1843413)) (lf 3449251) (lf 125351036928011)))) (node (node (node (node (lf 548899) (lf 125351036977163) (lf 548899) (lf 548899)) (node (lf 90068884532267569981440010) (lf 9371954895824997842998) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 122610245001371) (lf 7852392518) (lf 122610245001371) (lf 122610245001371)) (lf 3326223)) (node (node (lf 1695889) (lf 1144050653250650123) (lf 1695889) (lf 1695889)) (node (lf 12416491669) (lf 954875276826345536) (lf 12416491669) (lf 12416491669)) (node (lf 61029808136231) (lf 8781316788803793485836) (lf 61029808136231) (lf 61029808136231)) (lf 3162439)) (node (node (lf 100615582834835) (lf 8855401009271242670104) (lf 100615582834835) (lf 100615582834835)) (node (lf 5033730115) (lf 9150621000632472748108) (lf 5033730115) (lf 5033730115)) (node (lf 110621361574202983892762670) (lf 828750302701420570) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3482023)) (node (node (lf 14966579351) (lf 1117010363385823260) (lf 14966579351) (lf 14966579351)) (node (lf 1728595) (lf 9371999951612480929882) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 101166881488944) (lf 16712130743) (lf 16712130743)) (lf 3892543499))) (node (node (node (lf 7158066364012550996100) (lf 1080976068271767559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351139264657915916) (lf 119852807749690) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 123710025195735) (lf 792716001010696200) (lf 123710025195735) (lf 123710025195735)) (lf 3375389)) (node (node (lf 2214731785) (lf 7896026202248525037592) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091735) (lf 1035945568885194816) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040039) (lf 7453232280287582666764) (lf 2040039) (lf 2040039)) (lf 3293521)) (node (node (lf 88520954929301) (lf 8634103130781108699160) (lf 88520954929301) (lf 88520954929301)) (node (lf 58829979623499) (lf 8855446078252865290324) (lf 58829979623499) (lf 58829979623499)) (node (lf 9372026984762365821102) (lf 828753601639006240) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3375485)) (node (node (lf 88521290481808) (lf 1080990361923141660) (lf 88521290481808) (lf 88521290481808)) (node (lf 8043744303020015894674) (lf 9372063005305799114848) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007723) (lf 12348604484) (lf 1007723) (lf 1007723)) (lf 128651921014812))) (node (node (node (lf 188423) (lf 1117012563684425818) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 1035944469373550650) (lf 16040468655) (lf 16040468655)) (node (lf 9371950412022486253726) (lf 909817289648668680) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3195179)) (node (node (lf 10403094675) (lf 1035911484024504344) (lf 10403094675) (lf 10403094675)) (node (lf 136351858475160) (lf 1035953265466703936) (lf 136351858475160) (lf 136351858475160)) (node (lf 131407411765419) (lf 828750302298767380) (lf 131407411765419) (lf 131407411765419)) (lf 3162463)) (node (node (lf 86871821664394) (lf 954863182198259740) (lf 86871821664394) (lf 86871821664394)) (node (lf 44535388921869) (lf 8855419057754612645974) (lf 44535388921869) (lf 44535388921869)) (node (lf 958515) (lf 909828290536620064) (lf 958515) (lf 958515)) (lf 9328607239)) (node (node (lf 12013854883) (lf 954863182198341686) (lf 12013854883) (lf 12013854883)) (node (lf 135804653068439) (lf 9372063014101892137072) (lf 135804653068439) (lf 135804653068439)) (lf 140204243271870) (lf 1026920777309929483))) (node (node (node (lf 1155085) (lf 1053968763756265483) (lf 1155085) (lf 1155085)) (node (lf 131953275027600) (lf 1053965465221333050) (lf 131953275027600) (lf 131953275027600)) (node (lf 15772459235) (lf 5369266184) (lf 15772459235) (lf 15772459235)) (lf 3506491)) (node (node (lf 10268876947) (lf 7896125281440327368728) (lf 10268876947) (lf 10268876947)) (node (lf 96114251527134608588390430) (lf 9150539935839179931724) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1957999) (lf 7010555464011580047382) (lf 1957999) (lf 1957999)) (lf 3408231)) (node (node (lf 4228128799) (lf 112155286831132) (lf 4228128799) (lf 4228128799)) (node (lf 7449747535) (lf 9150639020528540401750) (lf 7449747535) (lf 7449747535)) (node (lf 135255098540210) (lf 828759099599880230) (lf 135255098540210) (lf 135255098540210)) (lf 1008889885857349643)) (node (node (lf 88859811120685952352403462) (lf 8634031089679745056822) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16711852185) (lf 999887086058979360) (lf 16711852185) (lf 16711852185)) (lf 3383707) (lf 136348502523962)))) (node (node (node (node (lf 1204357) (lf 128649974513675) (lf 1204357) (lf 1204357)) (node (lf 128654337392778) (lf 9371972910223507357750) (lf 128654337392778) (lf 128654337392778)) (node (lf 120410617757850) (lf 666609712007053320) (lf 120410617757850) (lf 120410617757850)) (lf 3277077)) (node (node (lf 1302663) (lf 981868287690506264) (lf 1302663) (lf 1302663)) (node (lf 34638307680295) (lf 1117004865827602496) (lf 34638307680295) (lf 34638307680295)) (node (lf 15504007335) (lf 675616915288408076) (lf 15504007335) (lf 15504007335)) (lf 3293511)) (node (node (lf 6715326495144419672198) (lf 8412697165899917639704) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 46734412128323) (lf 9150666036628746534988) (lf 46734412128323) (lf 46734412128323)) (node (lf 140203907735783) (lf 828759098794573850) (lf 140203907735783) (lf 140203907735783)) (lf 3506547)) (node (node (lf 53328528793625) (lf 1117012562409111580) (lf 53328528793625) (lf 53328528793625)) (node (lf 5704933395) (lf 8634103170363527299168) (lf 5704933395) (lf 5704933395)) (node (lf 16577781975) (lf 855780690921766960) (lf 16577781975) (lf 16577781975)) (lf 4295196683))) (node (node (node (lf 4630585349) (lf 963886877818667092) (lf 4630585349) (lf 4630585349)) (node (lf 3288719399) (lf 128649974513722) (lf 3288719399) (lf 3288719399)) (node (lf 140202833862863) (lf 1071939182068416520) (lf 140202833862863) (lf 140202833862863)) (lf 3522845)) (node (node (lf 5436088337) (lf 8486322012608304431128) (lf 5436088337) (lf 5436088337)) (node (lf 105015642742935) (lf 1008926169741606976) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040049) (lf 855785093665898508) (lf 2040049) (lf 2040049)) (lf 3424597)) (node (node (lf 10805780631) (lf 8634112137980363456536) (lf 10805780631) (lf 10805780631)) (node (lf 120410416455883) (lf 8855464092651374805076) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856946257) (lf 8191102054232423186464) (lf 62129856946257) (lf 62129856946257)) (lf 3473789)) (node (node (lf 1008894837821472912) (lf 1117024657037197340) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12544308434414017740820) (lf 9371999957110039068772) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 208915397509228) (lf 130854232637510) (lf 208915397509228) (lf 208915397509228)) (lf 136348502523932))) (node (node (node (lf 1368199) (lf 1053965467167572064) (lf 1368199) (lf 1368199)) (node (lf 12819226791) (lf 1026938369496236090) (lf 12819226791) (lf 12819226791)) (node (lf 193520556818464) (lf 96761721257992) (lf 193520556818464) (lf 193520556818464)) (lf 3440941)) (node (node (lf 12013723795) (lf 1143997876692008984) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 1144039658134208576) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 130857655943338) (lf 855785094202769428) (lf 130857655943338) (lf 130857655943338)) (lf 3408225)) (node (node (lf 981871590588432522) (lf 1116992771199516700) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 44535388872717) (lf 8634085150467459645526) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 6494001601647080685604) (lf 974899) (lf 974899)) (lf 83572212072472)) (node (node (lf 1351717) (lf 1035927976698970166) (lf 1351717) (lf 1351717)) (node (lf 16711868629) (lf 101164466003980) (lf 16711868629) (lf 16711868629)) (lf 3162371) (lf 1080963975187660854))) (node (node (node (lf 79174300680324) (lf 1117019159478976523) (lf 79174300680324) (lf 79174300680324)) (node (lf 1499315) (lf 1053967664244621370) (lf 1499315) (lf 1499315)) (node (lf 15504007363) (lf 5903624713299868942348) (lf 15504007363) (lf 15504007363)) (lf 3309887)) (node (node (lf 14295408773) (lf 8855355973274968883224) (lf 14295408773) (lf 14295408773)) (node (lf 105015575691422) (lf 9150548943038434689100) (lf 105015575691422) (lf 105015575691422)) (node (lf 62129856929839) (lf 855785094336987158) (lf 62129856929839) (lf 62129856929839)) (lf 3359083)) (node (node (lf 6375596059) (lf 125351036977180) (lf 6375596059) (lf 6375596059)) (node (lf 6375989319) (lf 9372062999808240975958) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 855785095410728998) (lf 2023543) (lf 2023543)) (lf 1080947482513244184)) (node (node (lf 1035923583015338118) (lf 8412679167994082541622) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 2039961) (lf 101166881873968) (lf 2039961) (lf 2039961)) (lf 3260681) (lf 139647305891898))))) (node (node (node (node (node (lf 155653) (lf 117653516058635) (lf 155653) (lf 155653)) (node (lf 2617548809) (lf 8412697182392592056374) (lf 2617548809) (lf 2617548809)) (node (lf 12765696389844703002698) (lf 104465953677374) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3260685)) (node (node (lf 647199) (lf 1117021359777448042) (lf 647199) (lf 647199)) (node (lf 1515699) (lf 1117019159478976570) (lf 1515699) (lf 1515699)) (node (lf 1876069) (lf 828743704692031500) (lf 1876069) (lf 1876069)) (lf 3473729)) (node (node (lf 47830836387863) (lf 8486457120597125791768) (lf 47830836387863) (lf 47830836387863)) (node (lf 35738356162593) (lf 9150593979034708475980) (lf 35738356162593) (lf 35738356162593)) (node (lf 69826572574767) (lf 909809593067536406) (lf 69826572574767) (lf 69826572574767)) (lf 3285391)) (node (node (lf 10805829783) (lf 139646432968732) (lf 10805829783) (lf 10805829783)) (node (lf 16040845519) (lf 8855464095949909688410) (lf 16040845519) (lf 16040845519)) (node (lf 8523800679) (lf 999900283486847014) (lf 8523800679) (lf 8523800679)) (lf 1143997877296545816))) (node (node (node (lf 1597575) (lf 136347495432203) (lf 1597575) (lf 1597575)) (node (lf 2885984269) (lf 9150639002936354357302) (lf 2885984269) (lf 2885984269)) (node (lf 53332690001999) (lf 76971182751752) (lf 53332690001999) (lf 53332690001999)) (lf 3326231)) (node (node (lf 1695919) (lf 1080947480969052184) (lf 1695919) (lf 1695919)) (node (lf 11437260579116744491030) (lf 1035944469373550656) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135805726941351) (lf 7010456379322219577356) (lf 135805726941351) (lf 135805726941351)) (lf 3342667)) (node (node (lf 1253401) (lf 8412724187497681911832) (lf 1253401) (lf 1253401)) (node (lf 11953940561512599404548) (lf 8855401042256591503444) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 140203773485263) (lf 6493992592248802672672) (lf 140203773485263) (lf 140203773485263)) (lf 3424633)) (node (node (lf 53330676293661) (lf 1080987063388209180) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295916739) (lf 9150621011627589025888) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161204) (lf 999895880608383024) (lf 206716307161204) (lf 206716307161204)) (lf 117656804573212))) (node (node (node (lf 4630683653) (lf 1117009265149542484) (lf 4630683653) (lf 4630683653)) (node (lf 7449468971) (lf 1026932871938015290) (lf 7449468971) (lf 7449468971)) (node (lf 140202699579599) (lf 765699900402040840) (lf 140202699579599) (lf 140202699579599)) (lf 3227943)) (node (node (lf 96767761850508) (lf 83567179153432) (lf 96767761850508) (lf 96767761850508)) (node (lf 9076653869361651925142) (lf 1144034160575987776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 61030076604459) (lf 6051225691885624573972) (lf 61030076604459) (lf 61030076604459)) (lf 3424599)) (node (node (lf 828750302635278484) (lf 9150638986443679940632) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8043708269824413548682) (lf 8855491114249139077204) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657386792661942320) (lf 792721500045443104) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 3408255)) (node (node (lf 3422871587) (lf 1026920777309962294) (lf 3422871587) (lf 3422871587)) (node (lf 52232641372183) (lf 9150639029324633423974) (lf 52232641372183) (lf 52232641372183)) (lf 14093884496544902398014) (lf 100064618348598))) (node (node (node (lf 221195) (lf 1035953265466703883) (lf 221195) (lf 221195)) (node (lf 532529) (lf 1026940568519524410) (lf 532529) (lf 532529)) (node (lf 6913040483) (lf 12348588040) (lf 6913040483) (lf 6913040483)) (lf 3408183)) (node (node (lf 1220629) (lf 1008889885857677336) (lf 1220629) (lf 1220629)) (node (lf 35738356244527) (lf 1080992560946430016) (lf 35738356244527) (lf 35738356244527)) (node (lf 893035) (lf 6125039690877872898070) (lf 893035) (lf 893035)) (lf 3375461)) (node (node (lf 1279039888305635348) (lf 119852807700508) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13758972044) (lf 8855464093750886432854) (lf 13758972044) (lf 13758972044)) (node (lf 111830139851395718072385586) (lf 792723699068698660) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 83566776221707)) (node (node (lf 1368103) (lf 8486421108292781178934) (lf 1368103) (lf 1368103)) (node (lf 2040023) (lf 82471224475670) (lf 2040023) (lf 2040023)) (lf 3260675) (lf 9328656442)))) (node (node (node (node (lf 548875) (lf 123151745286155) (lf 548875) (lf 548875)) (node (lf 162730942431240) (lf 8634085132875273601078) (lf 162730942431240) (lf 162730942431240)) (node (lf 104576584825607806998102042) (lf 12349038672) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3244303)) (node (node (lf 1187975) (lf 1117024658312331376) (lf 1187975) (lf 1187975)) (node (lf 12013838485) (lf 1144042956669141050) (lf 12013838485) (lf 12013838485)) (node (lf 15369789605) (lf 7453151215494289850380) (lf 15369789605) (lf 15369789605)) (lf 3178821)) (node (node (lf 84023517438318590189256710) (lf 8412679151501408124952) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1441187619047604256) (lf 9150611993433217990732) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 110620845065368920025317422) (lf 6051252716781923729434) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3408241)) (node (node (lf 12819095707) (lf 1117004865827602460) (lf 12819095707) (lf 12819095707)) (node (lf 12396644407632502292496) (lf 9371981937213971415130) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986798647) (lf 909828291207708714) (lf 7986798647) (lf 7986798647)) (lf 100064886702108))) (node (node (node (lf 1335443) (lf 1026932874555457612) (lf 1335443) (lf 1335443)) (node (lf 1351139265060618276) (lf 9372062982216054931510) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 69825364451415) (lf 101165002031112) (lf 69825364451415) (lf 69825364451415)) (lf 3195163)) (node (node (lf 2214731789) (lf 819738699360550936) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957927) (lf 1144030862041055296) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892581) (lf 7010483400919983849484) (lf 1892581) (lf 1892581)) (lf 3211601)) (node (node (lf 18143619751945) (lf 9150593950447406153752) (lf 18143619751945) (lf 18143619751945)) (node (lf 12027736550504854511622) (lf 8412724220483030745172) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9372026984762366017742) (lf 738678305187987488) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3539321)) (node (node (lf 87046200935750735069642768) (lf 1117018059967332380) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14430134419) (lf 9371999954911015813216) (lf 14430134419) (lf 14430134419)) (node (lf 2040055) (lf 104465953325118) (lf 2040055) (lf 2040055)) (lf 126452897726492))) (node (node (node (lf 90169886736517) (lf 1117010364392734806) (lf 90169886736517) (lf 90169886736517)) (node (lf 11879702699) (lf 981901273039798330) (lf 11879702699) (lf 11879702699)) (node (lf 9371954918371161194654) (lf 87965628104712) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3424553)) (node (node (lf 1812127763) (lf 981868287690752024) (lf 1812127763) (lf 1812127763)) (node (lf 12416639129) (lf 1080987063388209216) (lf 12416639129) (lf 12416639129)) (node (lf 109412288167125515646877738) (lf 6051252713483388846100) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3440987)) (node (node (lf 85231410240267290920763402) (lf 100059450884124) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8634058124478159274122) (lf 9372062998708729348180) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974965) (lf 8781442900588476366880) (lf 974965) (lf 974965)) (lf 3539327)) (node (node (lf 12013838499) (lf 1116992771199549494) (lf 12013838499) (lf 12013838499)) (node (lf 14430134423) (lf 9150666053121420951658) (lf 14430134423) (lf 14430134423)) (lf 140204310257855) (lf 981884783653765174))) (node (node (node (lf 1269899) (lf 1144039658134208519) (lf 1269899) (lf 1269899)) (node (lf 11879694480) (lf 1117012562409111610) (lf 11879694480) (lf 11879694480)) (node (lf 6913024035) (lf 122058139484168) (lf 6913024035) (lf 6913024035)) (lf 3391803)) (node (node (lf 46731190509573) (lf 1080947480969347096) (lf 46731190509573) (lf 46731190509573)) (node (lf 69823350956087) (lf 1144050653250650176) (lf 69823350956087) (lf 69823350956087)) (node (lf 7315693645) (lf 8781370837496880168982) (lf 7315693645) (lf 7315693645)) (lf 3506533)) (node (node (lf 1302559) (lf 131948912001052) (lf 1302559) (lf 1302559)) (node (lf 5436465227) (lf 9150621006130030886998) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 1071957877390688292) (lf 1859795) (lf 1859795)) (lf 954846692946640920)) (node (node (lf 6912598055) (lf 8265096208204882935862) (lf 6912598055) (lf 6912598055)) (node (lf 16711950549) (lf 792721503602212896) (lf 16711950549) (lf 16711950549)) (lf 3482023) (lf 126450682773515)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726528) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95668988559498) (lf 8486529194683838267446) (lf 95668988559498) (lf 95668988559498)) (node (lf 122060489244874) (lf 111058526797898) (lf 122060489244874) (lf 122060489244874)) (lf 3178773)) (node (node (lf 1302667) (lf 1144050654123114616) (lf 1302667) (lf 1302667)) (node (lf 1351829) (lf 1026932871938015296) (lf 1351829) (lf 1351829)) (node (lf 13208400242012121219142) (lf 5903633720499123699724) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3211591)) (node (node (lf 100615985504407) (lf 9150548914451132366872) (lf 100615985504407) (lf 100615985504407)) (node (lf 5033746499) (lf 8855491109851092566092) (lf 5033746499) (lf 5033746499)) (node (lf 132507192090855) (lf 7010483408616565243930) (lf 132507192090855) (lf 132507192090855)) (lf 3359091)) (node (node (lf 14966841503) (lf 1026940568519524380) (lf 14966841503) (lf 14966841503)) (node (lf 5839167571) (lf 9150666044325327929434) (lf 5839167571) (lf 5839167571)) (node (lf 17114783975) (lf 909828291610361904) (lf 17114783975) (lf 17114783975)) (lf 9328607260))) (node (node (node (lf 872488965) (lf 1117004865827602443) (lf 872488965) (lf 872488965)) (node (lf 1351139265060569100) (lf 123151745286202) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 123710025195727) (lf 101165136265224) (lf 123710025195727) (lf 123710025195727)) (lf 3391773)) (node (node (lf 3288473609) (lf 8043600154838469885976) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 1053959967663112256) (lf 101717107859607) (lf 101717107859607)) (node (lf 16712081637) (lf 828755799320117260) (lf 16712081637) (lf 16712081637)) (lf 3342673)) (node (node (lf 101715094462613) (lf 8855464059666025971736) (lf 101715094462613) (lf 101715094462613)) (node (lf 99739700883462732043010058) (lf 9150593983432754987092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9372026984762097385646) (lf 747685503771656224) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3391869)) (node (node (lf 1008894837821472912) (lf 1117019159478976540) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1744981) (lf 9150621013826612281444) (lf 1744981) (lf 1744981)) (node (lf 1007707) (lf 111063023042630) (lf 1007707) (lf 1007707)) (lf 128652189450268))) (node (node (node (lf 319495) (lf 1026943869403299936) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 1053958868151468090) (lf 11745452199) (lf 11745452199)) (node (lf 1843297) (lf 101166210138120) (lf 1843297) (lf 1843297)) (lf 3260715)) (node (node (lf 12013707411) (lf 1053925882802421784) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 1053967664244621376) (lf 34638576050203) (lf 34638576050203)) (node (lf 129207851638955) (lf 7010483405318030360596) (lf 129207851638955) (lf 129207851638955)) (lf 3277151)) (node (node (lf 981871590588432522) (lf 1026920777309929500) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 42336231399437) (lf 9150566962934502342742) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007735) (lf 101165807829024) (lf 1007735) (lf 1007735)) (lf 9060220939)) (node (node (lf 15235080355) (lf 981884780365217846) (lf 15235080355) (lf 15235080355)) (node (lf 1108007568553951382) (lf 666609718516678668) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 140204243140798) (lf 1035927976698888203))) (node (node (node (lf 5167620109) (lf 1080990363466727526) (lf 5167620109) (lf 5167620109)) (node (lf 131953275027600) (lf 1080987063388209210) (lf 131953275027600) (lf 131953275027600)) (node (lf 15369789635) (lf 111056043720712) (lf 15369789635) (lf 15369789635)) (lf 3522875)) (node (node (lf 14295408787) (lf 8265060162915189489688) (lf 14295408787) (lf 14295408787)) (node (lf 96114251522628260181950494) (lf 8412679180088710447180) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 62129856929895) (lf 792716002487304214) (lf 62129856929895) (lf 62129856929895)) (lf 3424615)) (node (node (lf 6375612447) (lf 116553870213148) (lf 6375612447) (lf 6375612447)) (node (lf 5302214727) (lf 9371999949413457674326) (lf 5302214727) (lf 5302214727)) (node (lf 991349) (lf 7453277330577507614758) (lf 991349) (lf 991349)) (lf 1026904284635267083)) (node (node (lf 100617059360931) (lf 8855392018564662329398) (lf 100617059360931) (lf 100617059360931)) (node (lf 2040033) (lf 101166076616740) (lf 2040033) (lf 2040033)) (lf 3178761) (lf 136347495383051)))) (node (node (node (node (lf 1335429) (lf 131950455947328) (lf 1335429) (lf 1335429)) (node (lf 1053937981793255562) (lf 8855473083357955145782) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 999919527894007962) (lf 693631310173929480) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162391)) (node (node (lf 1433735) (lf 1008889885857382424) (lf 1433735) (lf 1433735)) (node (lf 30239992635415) (lf 963886874261880896) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577847527) (lf 6051225687487578062860) (lf 16577847527) (lf 16577847527)) (lf 3342663)) (node (node (lf 7895918115861830975622) (lf 8486484142194890063896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 55531042021443) (lf 9372026965513663807564) (lf 55531042021443) (lf 55531042021443)) (node (lf 140203907735759) (lf 855785094605422618) (lf 140203907735759) (lf 140203907735759)) (lf 3539315)) (node (node (lf 53330676293663) (lf 1144034160575987740) (lf 53330676293663) (lf 53330676293663)) (node (lf 6107619411) (lf 8855464099248444571744) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 96761721421872) (lf 16577781943) (lf 16577781943)) (lf 9328656412))) (node (node (node (lf 1409392645) (lf 1008922871206674439) (lf 1409392645) (lf 1409392645)) (node (lf 4228259887) (lf 131948912050234) (lf 4228259887) (lf 4228259887)) (node (lf 140202833862815) (lf 720660604922314760) (lf 140202833862815) (lf 140202833862815)) (lf 3178785)) (node (node (lf 5436219409) (lf 8633895965198249279512) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322663) (lf 1026940568519524416) (lf 135802505322663) (lf 135802505322663)) (node (lf 136355549855972) (lf 101164465651724) (lf 136355549855972) (lf 136355549855972)) (lf 3473749)) (node (node (lf 12416393367) (lf 8855473066865280729112) (lf 12416393367) (lf 12416393367)) (node (lf 120410282221763) (lf 9150611997831264501844) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856946225) (lf 6494019613846566944800) (lf 62129856946225) (lf 62129856946225)) (lf 3506557)) (node (node (lf 123156108083344) (lf 1144046255204073500) (lf 123156108083344) (lf 123156108083344)) (node (lf 1531287650685190164) (lf 9150666049822886068324) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2089087) (lf 111063023091786) (lf 2089087) (lf 2089087)) (lf 136347495137291))) (node (node (node (lf 1677795333) (lf 1080987064931844192) (lf 1677795333) (lf 1677795333)) (node (lf 16040452263) (lf 1035945568885194810) (lf 16040452263) (lf 16040452263)) (node (lf 193520556703776) (lf 909823886718533640) (lf 193520556703776) (lf 193520556703776)) (lf 3457325)) (node (node (lf 14161207443) (lf 918817891968090136) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957843482) (lf 1053968763756265536) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 129207784521898) (lf 101165002522644) (lf 129207784521898) (lf 129207784521898)) (lf 3440993)) (node (node (lf 18143888236565) (lf 1144014369366392860) (lf 18143888236565) (lf 18143888236565)) (node (lf 12249124497688531386380) (lf 8855446079352376918102) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1007715) (lf 828753601907441700) (lf 1007715) (lf 1007715)) (lf 819738704125280280)) (node (node (lf 827429) (lf 1053942375476887606) (lf 827429) (lf 827429)) (node (lf 14430150809) (lf 76974068989964) (lf 14430150809) (lf 14430150809)) (lf 3187075) (lf 1116992772206690358))) (node (node (node (lf 918813498284261508) (lf 1144040758250029158) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466531) (lf 1080989262411497530) (lf 1466531) (lf 1466531)) (node (lf 15504007331) (lf 6051198665889813790732) (lf 15504007331) (lf 15504007331)) (lf 3350935)) (node (node (lf 954846693886673028) (lf 9150503878454858579992) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 139650796011694) (lf 8855419052257054507084) (lf 139650796011694) (lf 139650796011694)) (node (lf 69826572574823) (lf 101165136658454) (lf 69826572574823) (lf 69826572574823)) (lf 3391851)) (node (node (lf 4228112407) (lf 126450682822684) (lf 4228112407) (lf 4228112407)) (node (lf 7449731143) (lf 8412724223781565628506) (lf 7449731143) (lf 7449731143)) (node (lf 8523817079) (lf 101166210383910) (lf 8523817079) (lf 8523817079)) (lf 1080947480969019403)) (node (node (lf 1035927981061849222) (lf 8486466144289054965814) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1117015867253227672) (lf 101166881923120) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3326217) (lf 112159246352448))))) (node (node (node (node (node (lf 548869) (lf 119855827861568) (lf 548869) (lf 548869)) (node (lf 3288653833) (lf 8634058111277509328950) (lf 3288653833) (lf 3288653833)) (node (lf 12765696389844703002650) (lf 12349038660) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3326221)) (node (node (lf 647215) (lf 1144042957273284714) (lf 647215) (lf 647215)) (node (lf 12416606357) (lf 1144040757645852730) (lf 12416606357) (lf 12416606357)) (node (lf 13134604257418382426180) (lf 7010429357724455305228) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3506497)) (node (node (lf 47832447000599) (lf 9150539907251877609496) (lf 47832447000599) (lf 47832447000599)) (node (lf 175926223028272) (lf 8486529206778466173004) (lf 175926223028272) (lf 175926223028272)) (node (lf 69826438324327) (lf 82468741349398) (lf 69826438324327) (lf 69826438324327)) (lf 3309935)) (node (node (lf 12819112095) (lf 1026932871938015260) (lf 12819112095) (lf 12819112095)) (node (lf 62128917192783) (lf 9150612001129799385178) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523800663) (lf 1071957877524906022) (lf 8523800663) (lf 8523800663)) (lf 1143997876691730443))) (node (node (node (lf 1204363) (lf 136348770959424) (lf 1204363) (lf 1204363)) (node (lf 7315218469) (lf 9371999931821271629878) (lf 7315218469) (lf 7315218469)) (node (lf 69825498701911) (lf 693635708220506120) (lf 69825498701911) (lf 69825498701911)) (lf 3490073)) (node (node (lf 7600842271574581133446) (lf 1116976278524887064) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578662) (lf 1053958868151468096) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108016365720846502) (lf 6051252709085342334988) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391821)) (node (node (lf 18143619768341) (lf 8486511163792654336024) (lf 18143619768341) (lf 18143619768341)) (node (lf 56630687883331) (lf 9150548947436481200212) (lf 56630687883331) (lf 56630687883331)) (node (lf 140203773485231) (lf 828752502127362080) (lf 140203773485231) (lf 140203773485231)) (lf 3449251)) (node (node (lf 53330676293657) (lf 1117015860944044060) (lf 53330676293657) (lf 53330676293657)) (node (lf 14295916691) (lf 9371981940512506298464) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161204) (lf 104465953226814) (lf 206716307161204) (lf 206716307161204)) (lf 119856096296988))) (node (node (node (lf 10000375941) (lf 1008923973335646294) (lf 10000375941) (lf 10000375941)) (node (lf 4228243495) (lf 1080976068271767610) (lf 4228243495) (lf 4228243495)) (node (lf 140202699579551) (lf 792721498568917000) (lf 140202699579551) (lf 140202699579551)) (lf 3260711)) (node (node (lf 1204243) (lf 918817891968040984) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 1026943867054456896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 109412288176133265261609034) (lf 6125012668180596998164) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3490135)) (node (node (lf 1269787) (lf 9150666008041444212760) (lf 1269787) (lf 1269787)) (node (lf 8634004080183119200394) (lf 9150639019429028773972) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657386792527724592) (lf 7453277327278972731424) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 3441023)) (node (node (lf 6644097059) (lf 1035927976698921014) (lf 6644097059) (lf 6644097059)) (node (lf 12618104422856248672326) (lf 9150666050922397696102) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 14093884496544365527102) (lf 954863185621057590))) (node (node (node (lf 352267) (lf 1117018060974129252) (lf 352267) (lf 352267)) (node (lf 925745) (lf 1035947767908483130) (lf 925745) (lf 925745)) (node (lf 7181475939) (lf 12348604424) (lf 7181475939) (lf 7181475939)) (lf 3424567)) (node (node (lf 46731190509587) (lf 1026904284635594776) (lf 46731190509587) (lf 46731190509587)) (node (lf 69823350956091) (lf 1117021358502264896) (lf 69823350956091) (lf 69823350956091)) (node (lf 7584194661) (lf 6493974572352735019030) (lf 7584194661) (lf 7584194661)) (lf 3391845)) (node (node (lf 1279039888305635340) (lf 123151745237020) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13758972044) (lf 9150611998930776129622) (lf 13758972044) (lf 13758972044)) (node (lf 2023651) (lf 7453277329477995986980) (lf 2023651) (lf 2023651)) (lf 83572212318232)) (node (node (lf 3691307043) (lf 8855355989767643299894) (lf 3691307043) (lf 3691307043)) (node (lf 1761433) (lf 84670247731226) (lf 1761433) (lf 1761433)) (lf 3318163) (lf 119856096297018)))) (node (node (node (node (lf 286739) (lf 125351036977159) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 8855446061760190873654) (lf 1400875) (lf 1400875)) (node (lf 122610245066955) (lf 130854232744046) (lf 122610245066955) (lf 122610245066955)) (lf 3260687)) (node (node (lf 1302673) (lf 1144046255204073483) (lf 1302673) (lf 1302673)) (node (lf 1515685) (lf 1117024657037197370) (lf 1515685) (lf 1515685)) (node (lf 15369781412) (lf 666609716033650700) (lf 15369781412) (lf 15369781412)) (lf 3195205)) (node (node (lf 84023517546408279848181766) (lf 8486466127796380549144) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 175926222913568) (lf 9371972922318135263308) (lf 175926222913568) (lf 175926222913568)) (node (lf 110621361578709332567638062) (lf 6125039693076896153626) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3441009)) (node (node (lf 14966579355) (lf 1117009263874179100) (lf 14966579355) (lf 14966579355)) (node (lf 12396716465226540220432) (lf 8855491117547673960538) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7986667575) (lf 101166478917674) (lf 7986667575) (lf 7986667575)) (lf 3892543495))) (node (node (node (lf 1597587) (lf 1035940071326973963) (lf 1597587) (lf 1597587)) (node (lf 11068532859376584917004) (lf 112155286831162) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 105785658228184424664121374) (lf 999880487445102600) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244315)) (node (node (lf 3288473613) (lf 7527091320773662916632) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 981902372551442496) (lf 101717107957911) (lf 101717107957911)) (node (lf 16712081639) (lf 6494001588452941152268) (lf 16712081639) (lf 16712081639)) (lf 3244369)) (node (node (lf 1261025489527685140) (lf 9371954879332323426328) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 98531217821735768159698950) (lf 8486511196778003169364) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9372026984762366017710) (lf 8191093047033168429088) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3187075)) (node (node (lf 87046201075363972919787536) (lf 1144039658134208540) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14698569923) (lf 9150666047623862812768) (lf 14698569923) (lf 14698569923)) (node (lf 2039993) (lf 999903583229689918) (lf 2039993) (lf 2039993)) (lf 126450682527755))) (node (node (node (lf 1105927) (lf 1117010364661170262) (lf 1105927) (lf 1105927)) (node (lf 11879702695) (lf 1008922871206674490) (lf 11879702695) (lf 11879702695)) (node (lf 9371954918371161129118) (lf 999887084514967560) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3457321)) (node (node (lf 5570224147) (lf 1008889885857628184) (lf 5570224147) (lf 5570224147)) (node (lf 16711622839) (lf 1117015860944044096) (lf 16711622839) (lf 16711622839)) (node (lf 131407411962059) (lf 6125039689778361270292) (lf 131407411962059) (lf 131407411962059)) (lf 3473755)) (node (node (lf 85232590831888008332066826) (lf 100059853537308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1679437) (lf 8412697199984778100822) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 855785095008075808) (lf 958563) (lf 958563)) (lf 9059926027)) (node (node (lf 15235063971) (lf 1144014369366425654) (lf 15235063971) (lf 15235063971)) (node (lf 14967038103) (lf 9372026982006338224234) (lf 14967038103) (lf 14967038103)) (lf 140203773386943) (lf 1008906381149601846))) (node (node (node (lf 1400971) (lf 1144039658134208523) (lf 1400971) (lf 1400971)) (node (lf 16107577518) (lf 1026943867054456890) (lf 16107577518) (lf 16107577518)) (node (lf 7181459523) (lf 130854232637448) (lf 7181459523) (lf 7181459523)) (lf 3440955)) (node (node (lf 10182728842672787832836) (lf 1116976278525181976) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 69823216705591) (lf 8265096220299510841420) (lf 69823216705591) (lf 69823216705591)) (node (lf 893029) (lf 828753600967917590) (lf 893029) (lf 893029)) (lf 3539301)) (node (node (lf 2214846491) (lf 136347495383068) (lf 2214846491) (lf 2214846491)) (node (lf 5436465223) (lf 9371981935014948159574) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 6494019617145101828134) (lf 1859763) (lf 1859763)) (lf 963853892201398296)) (node (node (lf 6912663591) (lf 8412670160794827784246) (lf 6912663591) (lf 6912663591)) (node (lf 2040021) (lf 101165808132128) (lf 2040021) (lf 2040021)) (lf 3514795) (lf 128652189450298)))) (node (node (node (node (lf 1106053) (lf 126450682822667) (lf 1106053) (lf 1106053)) (node (lf 1053937981793255562) (lf 8855464076158700388406) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 122060489244826) (lf 122053643190352) (lf 122060489244826) (lf 122060489244826)) (lf 3195157)) (node (node (lf 1433739) (lf 83567178907672) (lf 1433739) (lf 1433739)) (node (lf 101167016476820) (lf 1035940071326974016) (lf 101167016476820) (lf 101167016476820)) (node (lf 13208400242012121219110) (lf 675616914483101708) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3227975)) (node (node (lf 118209782161559) (lf 9371909843336049639448) (lf 118209782161559) (lf 118209782161559)) (node (lf 14161633475) (lf 9150639015030982262860) (lf 14161633475) (lf 14161633475)) (node (lf 140203907735787) (lf 828753601236353050) (lf 140203907735787) (lf 140203907735787)) (lf 3391859)) (node (node (lf 1318945) (lf 1035947767908483100) (lf 1318945) (lf 1318945)) (node (lf 6107603027) (lf 9372026973210245202010) (lf 6107603027) (lf 6107603027)) (node (lf 17114783959) (lf 101166881570864) (lf 17114783959) (lf 17114783959)) (lf 4295196679))) (node (node (node (lf 1409359877) (lf 1117004867103031372) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 125351036977210) (lf 1433647) (lf 1433647)) (node (lf 140202833862875) (lf 82468069883912) (lf 140202833862875) (lf 140202833862875)) (lf 3440925)) (node (node (lf 5435957257) (lf 8264961083723387158552) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841239) (lf 1080981565829988416) (lf 105015642841239) (lf 105015642841239)) (node (lf 1974501) (lf 7453250294686092181516) (lf 1974501) (lf 1974501)) (lf 3375445)) (node (node (lf 10268893333) (lf 9150611964845915668504) (lf 10268893333) (lf 10268893333)) (node (lf 99740291179273090748661770) (lf 9371954912317672259668) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9372022478413690945710) (lf 7453232291282698944544) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3416479)) (node (node (lf 123156108132504) (lf 1080992560946429980) (lf 123156108132504) (lf 123156108132504)) (node (lf 1531287650685304900) (lf 8855491123045232099428) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1007675) (lf 12348686406) (lf 1007675) (lf 1007675)) (lf 131950455947292))) (node (node (node (lf 581639) (lf 1035951068658057312) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 1080980466318344250) (lf 12819226795) (lf 12819226795)) (node (lf 53332689952801) (lf 101166478606344) (lf 53332689952801) (lf 53332689952801)) (lf 3375405)) (node (node (lf 14161191059) (lf 1080947480969297944) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 1080989262411497536) (lf 32439015923739) (lf 32439015923739)) (node (lf 130857656139978) (lf 8191075026037589147668) (lf 130857656139978) (lf 130857656139978)) (lf 3318163)) (node (node (lf 119857371897994) (lf 1053942375476805660) (lf 119857371897994) (lf 119857371897994)) (node (lf 59928551710733) (lf 8412724221582542372950) (lf 59928551710733) (lf 59928551710733)) (node (lf 974947) (lf 999900283084193824) (lf 974947) (lf 974947)) (lf 123154362793995)) (node (node (lf 12013887651) (lf 1008906378532094006) (lf 12013887651) (lf 12013887651)) (node (lf 15101255893) (lf 720652914045222924) (lf 15101255893) (lf 15101255893)) (lf 140203706269886) (lf 1053942377423388726))) (node (node (node (lf 81000833945388945089052676) (lf 1080990361923141643) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16107577488) (lf 1117015860944044090) (lf 16107577488) (lf 16107577488)) (node (lf 15369789603) (lf 5534689831825006821388) (lf 15369789603) (lf 15369789603)) (lf 3162431)) (node (node (lf 10268876933) (lf 8412634115505134338072) (lf 10268876933) (lf 10268876933)) (node (lf 140200551833775) (lf 8486466156383682871372) (lf 140200551833775) (lf 140200551833775)) (node (lf 69826572574827) (lf 792716003158392854) (lf 69826572574827) (lf 69826572574827)) (lf 3457383)) (node (node (lf 2080595991) (lf 117653516058652) (lf 2080595991) (lf 2080595991)) (node (lf 6375989323) (lf 9150666042126304673878) (lf 6375989323) (lf 6375989323)) (node (lf 958565) (lf 8191147093527231856678) (lf 958565) (lf 958565)) (lf 1035911486239457304)) (node (node (lf 127005875298467) (lf 9150539923744552026166) (lf 127005875298467) (lf 127005875298467)) (node (lf 1843353) (lf 792724801734443046) (lf 1843353) (lf 1843353)) (lf 3211529) (lf 136348770959418)))) (node (node (node (node (lf 1597573) (lf 131948912050187) (lf 1597573) (lf 1597573)) (node (lf 3288686629) (lf 9150620988537844842550) (lf 3288686629) (lf 3288686629)) (node (lf 1826911) (lf 720652908340805640) (lf 1826911) (lf 1826911)) (lf 3211543)) (node (node (lf 1695879) (lf 1026904284635299864) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 981901273039798336) (lf 34638307581975) (lf 34638307581975)) (node (lf 16040911015) (lf 6125012663782550487052) (lf 16040911015) (lf 16040911015)) (lf 3162443)) (node (node (lf 7896026202252887867526) (lf 8855419023669752184856) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 55531042086981) (lf 9372062994310682837068) (lf 55531042086981) (lf 55531042086981)) (node (lf 140203907735727) (lf 101165405175834) (lf 140203907735727) (lf 140203907735727)) (lf 3252619)) (node (node (lf 35736342732825) (lf 1026943867054456860) (lf 35736342732825) (lf 35736342732825)) (node (lf 5839151123) (lf 9150612004428334268512) (lf 5839151123) (lf 5839151123)) (node (lf 16577650871) (lf 1071953475719954480) (lf 16577650871) (lf 16577650871)) (lf 112159246352412))) (node (node (node (lf 2483134469) (lf 1008922871206674443) (lf 2483134469) (lf 2483134469)) (node (lf 7449485359) (lf 136347495432250) (lf 7449485359) (lf 7449485359)) (node (lf 140202699612375) (lf 101165404733448) (lf 140202699612375) (lf 140202699612375)) (lf 3211553)) (node (node (lf 10805715085) (lf 8855256894083166552088) (lf 10805715085) (lf 10805715085)) (node (lf 135801968320663) (lf 1035947767908483136) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925227) (lf 6493929535256949604372) (lf 1925227) (lf 1925227)) (lf 3490133)) (node (node (lf 10805780629) (lf 9150620972045170425880) (lf 10805780629) (lf 10805780629)) (node (lf 129206375243971) (lf 9371972926716181774420) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856716849) (lf 828755800662294560) (lf 62129856716849) (lf 62129856716849)) (lf 3539325)) (node (node (lf 2617548835) (lf 1144050653250650140) (lf 2617548835) (lf 2617548835)) (node (lf 14295916693) (lf 9372026978707803340900) (lf 14295916693) (lf 14295916693)) (node (lf 69826438225983) (lf 122058139484240) (lf 69826438225983) (lf 69826438225983)) (lf 136348770959388))) (node (node (node (lf 9739988966106397196292) (lf 1117015861950873696) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040583343) (lf 1080981565829988410) (lf 16040583343) (lf 16040583343)) (node (lf 15101321377) (lf 999895880608120840) (lf 15101321377) (lf 15101321377)) (lf 3506477)) (node (node (lf 12013756563) (lf 954846689523925016) (lf 12013756563) (lf 12013756563)) (node (lf 11585104749883086422042) (lf 1080990361923141696) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7584194667) (lf 909808493555908628) (lf 7584194667) (lf 7584194667)) (lf 3490145)) (node (node (lf 18143888236557) (lf 4295442460) (lf 18143888236557) (lf 18143888236557)) (node (lf 12249124496039062568972) (lf 9150593984532266614870) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1007699) (lf 7010510435711887654948) (lf 1007699) (lf 1007699)) (lf 819738698689216523)) (node (node (lf 15369281699) (lf 1080963973643763766) (lf 15369281699) (lf 15369281699)) (node (lf 1843415) (lf 999876090942701580) (lf 1843415) (lf 1843415)) (lf 3195139) (lf 1116992772475125814))) (node (node (node (lf 112159850864778) (lf 1144040757645852683) (lf 112159850864778) (lf 112159850864778)) (node (lf 1466515) (lf 1117018059967332410) (lf 1466515) (lf 1466515)) (node (lf 15772442819) (lf 6124985642184786214924) (lf 15772442819) (lf 15772442819)) (lf 3375425)) (node (node (lf 1237015) (lf 9371864807339775852568) (lf 1237015) (lf 1237015)) (node (lf 139650796011678) (lf 9150566957436944203852) (lf 139650796011678) (lf 139650796011678)) (node (lf 62129856897103) (lf 101165136740374) (lf 62129856897103) (lf 62129856897103)) (lf 3441003)) (node (node (lf 6375596055) (lf 128649974513692) (lf 6375596055) (lf 6375596055)) (node (lf 7449862223) (lf 8634085152666482901082) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 101166210400294) (lf 8121147495) (lf 8121147495)) (lf 1080947482781679640)) (node (node (lf 1035927981531652230) (lf 8634040096878999814198) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1794139) (lf 96764875636784) (lf 1794139) (lf 1794139)) (lf 3178765) (lf 116557292929088))))) (node (node (node (node (node (lf 155659) (lf 119856096297024) (lf 155659) (lf 155659)) (node (lf 3288637449) (lf 8412724203990356328502) (lf 3288637449) (lf 3288637449)) (node (lf 12765696389844702937114) (lf 12349038662) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3162383)) (node (node (lf 81605370723245044590002182) (lf 1117024658043895920) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466533) (lf 1080992560946430010) (lf 1466533) (lf 1466533)) (node (lf 13134604257418382426148) (lf 666609715228344332) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3522881)) (node (node (lf 47832447049751) (lf 8043744270026546003992) (lf 47832447049751) (lf 47832447049751)) (node (lf 175926223028256) (lf 8634103159368411021388) (lf 175926223028256) (lf 175926223028256)) (node (lf 69826438291535) (lf 909809593470238742) (lf 69826438291535) (lf 69826438291535)) (lf 3342703)) (node (node (lf 14966595743) (lf 1053954470104891420) (lf 14966595743) (lf 14966595743)) (node (lf 62128917192781) (lf 9371972930014716657754) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800631) (lf 828759099868315690) (lf 8523800631) (lf 8523800631)) (lf 100059182235655))) (node (node (node (lf 1335435) (lf 139647037456448) (lf 1335435) (lf 1335435)) (node (lf 3288637453) (lf 9150666024534118629430) (lf 3288637453) (lf 3288637453)) (node (lf 53332690001951) (lf 720657306387382280) (lf 53332690001951) (lf 53332690001951)) (lf 3522841)) (node (node (lf 1187857) (lf 1143997876691763224) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 1080980466318344256) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16175128805) (lf 6125039685380314759180) (lf 16175128805) (lf 16175128805)) (lf 3490125)) (node (node (lf 13745439023113) (lf 8634085116382599184408) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027664488512300269574) (lf 8412697198885266473044) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 140203773452495) (lf 738678304382681120) (lf 140203773452495) (lf 140203773452495)) (lf 3473785)) (node (node (lf 53330676293649) (lf 1144037459110920220) (lf 53330676293649) (lf 53330676293649)) (node (lf 14698602707) (lf 8855491120846208843872) (lf 14698602707) (lf 14698602707)) (node (lf 206716307161204) (lf 104465953243198) (lf 206716307161204) (lf 206716307161204)) (lf 125353386082332))) (node (node (node (lf 11074117765) (lf 1035945571099918422) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 1117004865827602490) (lf 7449468967) (lf 7449468967)) (node (lf 9371954918371161194702) (lf 101165807435784) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3309863)) (node (node (lf 1543675923) (lf 954846689523875864) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 1035951066443415616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 109412288176133265261609002) (lf 828747003763834900) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3359067)) (node (node (lf 50029859676187) (lf 9372026936926361485336) (lf 50029859676187) (lf 50029859676187)) (node (lf 8634058124478226456714) (lf 9150666041026793046100) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175194289) (lf 792721500716531744) (lf 16175194289) (lf 16175194289)) (lf 3473791)) (node (node (lf 11208532131) (lf 1053942375476838454) (lf 11208532131) (lf 11208532131)) (node (lf 12618104422856248672278) (lf 9372026979807314968678) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140204310388959) (lf 963870384875814966))) (node (node (node (lf 614411) (lf 1117018059967332363) (lf 614411) (lf 614411)) (node (lf 7583834161) (lf 1053962166686400570) (lf 7583834161) (lf 7583834161)) (node (lf 7181492323) (lf 111063023042568) (lf 7181492323) (lf 7181492323)) (lf 3522871)) (node (node (lf 46731190542357) (lf 1035911484024553496) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356211759) (lf 1117024657037197376) (lf 35738356211759) (lf 35738356211759)) (node (lf 7584194637) (lf 828750302432985110) (lf 7584194637) (lf 7584194637)) (lf 3424613)) (node (node (lf 1279038238836817932) (lf 125351036928028) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1679500) (lf 9371972927815693402198) (lf 1679500) (lf 1679500)) (node (lf 2023635) (lf 101166076182564) (lf 2023635) (lf 2023635)) (lf 83571943931928)) (node (node (lf 6912532515) (lf 9150503894947532996662) (lf 6912532515) (lf 6912532515)) (node (lf 16711868569) (lf 747685507328426016) (lf 16711868569) (lf 16711868569)) (lf 3350935) (lf 123154631229498)))) (node (node (node (node (lf 548883) (lf 125353386082368) (lf 548883) (lf 548883)) (node (lf 7181131819) (lf 9150593966940080570422) (lf 7181131819) (lf 7181131819)) (node (lf 122610245066907) (lf 104461457031230) (lf 122610245066907) (lf 122610245066907)) (lf 3293455)) (node (node (lf 1433745) (lf 1144050653854679160) (lf 1433745) (lf 1433745)) (node (lf 1515669) (lf 1144050653250650170) (lf 1515669) (lf 1515669)) (node (lf 1892455) (lf 8191020978444014092300) (lf 1892455) (lf 1892455)) (lf 3227973)) (node (node (lf 84023517546408279781031942) (lf 8634040080386325397528) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4765294659) (lf 8855473095452583051340) (lf 4765294659) (lf 4765294659)) (node (lf 110621361578709332299202606) (lf 6493974574551758274586) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3457393)) (node (node (lf 12819095703) (lf 1080981565829988380) (lf 12819095703) (lf 12819095703)) (node (lf 12396716473473078771728) (lf 9150639022727563657306) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 17114800375) (lf 855785096081817648) (lf 17114800375) (lf 17114800375)) (lf 9060171804))) (node (node (node (lf 1597603) (lf 1053954472319729740) (lf 1597603) (lf 1597603)) (node (lf 1351139265060618252) (lf 116553870213178) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 105785658223678075989245982) (lf 720658405899026440) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3277083)) (node (node (lf 5435957261) (lf 7822239225953552613400) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 1026938369496236096) (lf 105015777091751) (lf 105015777091751)) (node (lf 1974503) (lf 828753600296828940) (lf 1974503) (lf 1974503)) (lf 3260753)) (node (node (lf 1261025489527668744) (lf 8486529178191163850776) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1663051) (lf 8634085149367948017748) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 6494001599448057430048) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3219847)) (node (node (lf 123705863905425) (lf 1053968763756265500) (lf 123705863905425) (lf 123705863905425)) (node (lf 14698569875) (lf 9372026976508780085344) (lf 14698569875) (lf 14698569875)) (node (lf 1040507) (lf 1071961177267748926) (lf 1040507) (lf 1040507)) (lf 126453166161948))) (node (node (node (lf 73735) (lf 1035947767908483083) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 1026937269984591930) (lf 12819243183) (lf 12819243183)) (node (lf 9371954918370892693662) (lf 101166075904008) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3522857)) (node (node (lf 10134659219) (lf 1026904284635545624) (lf 10134659219) (lf 10134659219)) (node (lf 16711622809) (lf 1144037459110920256) (lf 16711622809) (lf 16711622809)) (node (lf 131407411962027) (lf 6493974571253223391252) (lf 131407411962027) (lf 131407411962027)) (lf 3490139)) (node (node (lf 85232590957989897410068490) (lf 918834384642424860) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 44535388921925) (lf 8634058128869695373398) (lf 44535388921925) (lf 44535388921925)) (node (lf 958547) (lf 101165807747104) (lf 958547) (lf 958547)) (lf 100064618266635)) (node (node (lf 11476983971) (lf 918834384642506806) (lf 11476983971) (lf 11476983971)) (node (lf 16577650839) (lf 9372063010803357253738) (lf 16577650839) (lf 16577650839)) (lf 140204243271902) (lf 1008906378532012043))) (node (node (node (lf 1663115) (lf 1053968765702455398) (lf 1663115) (lf 1663115)) (node (lf 131953275027600) (lf 1035951066443415610) (lf 131953275027600) (lf 131953275027600)) (node (lf 15504023779) (lf 111055641018376) (lf 15504023779) (lf 15504023779)) (lf 3473723)) (node (node (lf 10182981046450943836164) (lf 1143997876692058136) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 96111964126363120197550110) (lf 8412670172889455689804) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 893005) (lf 828759098526138390) (lf 893005) (lf 893005)) (lf 3359079)) (node (node (lf 2214846487) (lf 139646432919580) (lf 2214846487) (lf 2214846487)) (node (lf 6376005711) (lf 8855491115348650704982) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 828755801064947750) (lf 1728691) (lf 1728691)) (lf 1008889885857349639)) (node (node (lf 56628540137507) (lf 8486457137089800208438) (lf 56628540137507) (lf 56628540137507)) (node (lf 1745049) (lf 87968782614560) (lf 1745049) (lf 1745049)) (lf 3547567) (lf 131948912001035)))) (node (node (node (node (lf 1138821) (lf 128651921014848) (lf 1138821) (lf 1138821)) (node (lf 128654538793098) (lf 9150611981338590085174) (lf 128654538793098) (lf 128654538793098)) (node (lf 122060489179290) (lf 130849736343632) (lf 122060489179290) (lf 122060489179290)) (lf 3227925)) (node (node (lf 1695883) (lf 963853888912588824) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 1080976068271767616) (lf 1499191) (lf 1499191)) (node (lf 16040911075) (lf 7453160222693544607756) (lf 16040911075) (lf 16040911075)) (lf 3260743)) (node (node (lf 118209782145171) (lf 8265123213309972791320) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235375299) (lf 9371999943915899535436) (lf 15235375299) (lf 15235375299)) (node (lf 132507192090799) (lf 6494019610548032061466) (lf 132507192090799) (lf 132507192090799)) (lf 3424627)) (node (node (lf 53328528793629) (lf 1080983764853276700) (lf 53328528793629) (lf 53328528793629)) (node (lf 5704933443) (lf 9372063002007264231514) (lf 5704933443) (lf 5704933443)) (node (lf 17114783927) (lf 1071957878195994672) (lf 17114783927) (lf 17114783927)) (lf 9060220956))) (node (node (node (lf 2483101701) (lf 963886877550231636) (lf 2483101701) (lf 2483101701)) (node (lf 3288719403) (lf 126450682822714) (lf 3288719403) (lf 3288719403)) (node (lf 140202833862871) (lf 999881586956746760) (lf 140202833862871) (lf 140202833862871)) (lf 3490077)) (node (node (lf 3288604689) (lf 8412535036313332006936) (lf 3288604689) (lf 3288604689)) (node (lf 100617327796375) (lf 1117010363385823296) (lf 100617327796375) (lf 100617327796375)) (node (lf 2040037) (lf 828759097855049740) (lf 2040037) (lf 2040037)) (lf 3391829)) (node (node (lf 101715631349911) (lf 9371972893730832941080) (lf 101715631349911) (lf 101715631349911)) (node (lf 99740291233317385788735498) (lf 8634103163766457532500) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 747685504442744864) (lf 1974385) (lf 1974385)) (lf 3441021)) (node (node (lf 123156108132496) (lf 1117021358502264860) (lf 123156108132496) (lf 123156108132496)) (node (lf 1531287650685304852) (lf 9150639028225121796196) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1007725) (lf 122058139484230) (lf 1007725) (lf 1007725)) (lf 131948911755275))) (node (node (node (lf 1237127) (lf 1035951066443415563) (lf 1237127) (lf 1237127)) (node (lf 16040452267) (lf 1117009263874179130) (lf 16040452267) (lf 16040452267)) (node (lf 193520556818512) (lf 101166881308680) (lf 193520556818512) (lf 193520556818512)) (lf 3391789)) (node (node (lf 10403111059) (lf 1116976278525132824) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957909034) (lf 1117018059967332416) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 130857656139946) (lf 828753600833699860) (lf 130857656139946) (lf 130857656139946)) (lf 3375457)) (node (node (lf 119857170497674) (lf 1080963973643681820) (lf 119857170497674) (lf 119857170497674)) (node (lf 59928820162629) (lf 8486511197877514797142) (lf 59928820162629) (lf 59928820162629)) (node (lf 974931) (lf 1071957877122252832) (lf 974931) (lf 974931)) (lf 83571943637016)) (node (node (lf 15235113123) (lf 1026920777310011446) (lf 15235113123) (lf 15235113123)) (node (lf 1761493) (lf 720652914447876108) (lf 1761493) (lf 1761493)) (lf 1148553160883421374) (lf 1053942377691824182))) (node (node (node (lf 112709673787525) (lf 1117019160485757030) (lf 112709673787525) (lf 112709673787525)) (node (lf 3959873587) (lf 1144037459110920250) (lf 3959873587) (lf 3959873587)) (node (lf 15772475619) (lf 5682263784414951669772) (lf 15772475619) (lf 15772475619)) (lf 3277119)) (node (node (lf 14295441557) (lf 8486421091800106762264) (lf 14295441557) (lf 14295441557)) (node (lf 140200551833759) (lf 8855401037858544992332) (lf 140200551833759) (lf 140200551833759)) (node (lf 62129856929871) (lf 8781442895090918227990) (lf 62129856929871) (lf 62129856929871)) (lf 3539303)) (node (node (lf 4228112411) (lf 119852807749660) (lf 4228112411) (lf 4228112411)) (node (lf 7449731147) (lf 9372026971011221946454) (lf 7449731147) (lf 7449731147)) (node (lf 958549) (lf 8781442903887011250214) (lf 958549) (lf 958549)) (lf 1035911484024225803)) (node (node (lf 819750800901554310) (lf 8265105215404137693238) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16711950489) (lf 101166210834470) (lf 16711950489) (lf 16711950489)) (lf 3227913) (lf 139646432919563)))) (node (node (node (node (lf 1204359) (lf 136347495432199) (lf 1204359) (lf 1204359)) (node (lf 3288686605) (lf 9371981917422762115126) (lf 3288686605) (lf 3288686605)) (node (lf 53332690034775) (lf 76970377445384) (lf 53332690034775) (lf 53332690034775)) (lf 3227927)) (node (node (lf 1433759) (lf 1035911484024258584) (lf 1433759) (lf 1433759)) (node (lf 65425170161703) (lf 1008922871206674496) (lf 65425170161703) (lf 65425170161703)) (node (lf 16577781927) (lf 6272586616372495335436) (lf 16577781927) (lf 16577781927)) (lf 3195211)) (node (node (lf 7896026205551489900678) (lf 9150566928849641881624) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 55531042021381) (lf 8412679184486756958292) (lf 55531042021381) (lf 55531042021381)) (node (lf 140203773485287) (lf 6125057710773940551712) (lf 140203773485287) (lf 140203773485287)) (lf 3375481)) (node (node (lf 53328528777241) (lf 1035951066443415580) (lf 53328528777241) (lf 53328528777241)) (node (lf 14430150867) (lf 9371972933313251541088) (lf 14430150867) (lf 14430150867)) (node (lf 9372063017957162926262) (lf 96762392526896) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 116557292929052))) (node (node (node (lf 4630618117) (lf 1035944469373550603) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 139646432968762) (lf 3154468903) (lf 3154468903)) (node (lf 140202699612367) (lf 738678302235164680) (lf 140202699612367) (lf 140202699612367)) (lf 3244321)) (node (node (lf 11879456909) (lf 9150404799263056248856) (lf 11879456909) (lf 11879456909)) (node (lf 7010591510958326464662) (lf 1080983764853276736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 61030211084363) (lf 828744804740546580) (lf 61030211084363) (lf 61030211084363)) (lf 3539285)) (node (node (lf 12416393365) (lf 9371981900930087698456) (lf 12416393365) (lf 12416393365)) (node (lf 129207314784459) (lf 8855473099850629562452) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657386792662171728) (lf 828759099197227040) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3359103)) (node (node (lf 2885984291) (lf 981884780365168694) (lf 2885984291) (lf 2885984291)) (node (lf 14295908500) (lf 9372063007504822370404) (lf 14295908500) (lf 14295908500)) (node (lf 14093884496544902529118) (lf 130854232637520) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 139646432673803))) (node (node (node (lf 1138699) (lf 1117015860944044043) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 1117010363385823290) (lf 1450033) (lf 1450033)) (node (lf 15101313184) (lf 1071953475719790600) (lf 15101313184) (lf 15101313184)) (lf 3522861)) (node (node (lf 14161240211) (lf 963853888912883736) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 1117019159478976576) (lf 1564735) (lf 1564735)) (node (lf 7315742821) (lf 81369229721620) (lf 7315742821) (lf 7315742821)) (lf 3514795)) (node (node (lf 15944730714125) (lf 112155286781980) (lf 15944730714125) (lf 15944730714125)) (node (lf 1679562) (lf 9371954913417183887446) (lf 1679562) (lf 1679562)) (node (lf 811091) (lf 828759099465662500) (lf 811091) (lf 811091)) (lf 83566776221703)) (node (node (lf 15369281669) (lf 1116992771199598646) (lf 15369281669) (lf 15369281669)) (node (lf 16711950551) (lf 999880488989212692) (lf 16711950551) (lf 16711950551)) (lf 3227907) (lf 9060220986))) (node (node (node (lf 112159649513604) (lf 1080992562758418538) (lf 112159649513604) (lf 112159649513604)) (node (lf 12282388643) (lf 1144039658134208570) (lf 12282388643) (lf 12282388643)) (node (lf 15772442787) (lf 6272559594774731063308) (lf 15772442787) (lf 15772442787)) (lf 3408193)) (node (node (lf 30238247673875) (lf 8265096191712208519192) (lf 30238247673875) (lf 30238247673875)) (node (lf 139650795946142) (lf 8412724216084984234060) (lf 139650795946142) (lf 139650795946142)) (node (lf 62129856897071) (lf 999900282413105174) (lf 62129856897071) (lf 62129856897071)) (lf 3457387)) (node (node (lf 6375858207) (lf 131948912050204) (lf 6375858207) (lf 6375858207)) (node (lf 14966972619) (lf 9150593986731289870426) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 909828290939273254) (lf 8121147479) (lf 8121147479)) (lf 1116976279532273688)) (node (node (lf 8486322024707295297670) (lf 8855401025763917086774) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 52232909840411) (lf 999895882152001584) (lf 52232909840411) (lf 52232909840411)) (lf 3195149) (lf 116553870213131))))))
set_option maxRecDepth 524288 in
private def p26439 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cc42dc471b8e7216e238cc7370b71158e38d85628e271c642b145e38e26158a009c5e30025177e2ef80128bbb177400945d98bb2004a76cc2d302ee09041774691819601443484e8380b23a0a748c5b31d21170e2d785c29c2301b47084e1380da384a702c06d1c090d0e037834280ff01a403f41f780b207da1a2c06f06890d26037834883ff01640ff41fb80b207ea0fcc05903f107f602c81fc842701b4109421580da085210bc06d042d37860368de0843301b410c411980ae046208fc057023d048602b812080f701a403d407d80d201f208ec0570239046e02b811a82a701ac0a9415180d605420abc06b02ad191631f81a88263060c02b81310c893b5e23e80308cb71c4432d407980d201e276ac0471da701a405e80789da311740da4ecf874e1062329c5150ba918be329862e8cf31b5433c46a38cf61a8a314c72d0c513b36063812502113b2e0c180a49d93071c0f046518ca208426f1c06d1bc5183651d8ae905da2772200c4011bc9021e30680869d53252c175895c8c3f03b430cc7030c31182e0278087009e182c38e861f1d520422763c53d07193b160328e729d8717842f94ec1809e019c2f38eb49d570c4c7554b7d97222df42128b4e9d7f1a4c34fc72f0d3d396e036824b01490d1e0378346836703040d94695810e396c0854607810e181c305872d0e3a17cc34a805d000a0c9a1a5c06f06953af602c824d01493ae60bb80631d713aee229838e9d73032c14e8e729d6f0244139402380460d2a75ac36b009e0c4c1944eb3809e0ca2758c6a90719008e01180a48c2318440434eaf85220b0a756c04f0252042a755c4c3066d3aa614b81f6889711542254ea78bee1ab2752c5e706553a8e30380868e2b1cd438a85629d430b2c1614e9f809e00e402e4e9d88aa0e3a33bc7030ced086e036821a9d37015c0c883cd02351a3e38e868e8d3719ec34d4e998a8e09ca304c609010d112e043838f0896181a74bc035009e02c40ad805d0c2a03b274ace85061939560e38e549d2717dc3004e918736107c2024e8f883e2e7a721c0591c853a36104864d0e4d39f62b98e7c9d17098c1864e8985ca0c12335c7350cd5194e38186528c0b1acc33d86049d0f02fc1354e6b80d202fc7354e858e461a02741c24d03ed16962d28e818b721c8439a87328c9b1c443264e47810e391c02e45a78ae60e542d345ed8bda1af2721c24d1c8539fe36d84589cfb15ec2d24e7b8e861b2639a86c89cf309a418247238e4a1c8a307c60f010d39de36286df0e911ade39a86b68cd30c142f8c5f10cd1170e2c284250b8539d613b82ed05b1394605e8e568e7f1d0439f8e368c2b185439785f49c8b02340498e448ca3021c72886508c871c7432145f78e3a17da739c051010e396c0874e718e8219a22ffc72f0bfd37962b185b91bca1c4a737c5c31cdb16e46f2873e9c93121c2b18e490dc539ae02380789cd31cbc32845fd82da057404380750c0e1cb42fe45e78d36021c2f386109ccf182c0434e65810e0ca43058e638e3a1a52730c0cb1cb1397e72d80869cb339640434e5d8e3a187a72dc61f0e3a182a72cc60d1bfe042272bc0691c89186e396861a9c8f391c2f94e5584b2016415781f69ca71c0c317469182ea0422315c72f0c55086e0e4821a8bc31cb434845db86da01540bc80870c0e182c2ed85e10d521a541c5841f064d3946397860882ab01ac0aa4e4f811a09aa322c0cf0231188631087030c8918f60d480ed0c7a393639786149c931d043894df780da3922323c06f1bed17962f286468df71cd437d4e4b8c8e021c2f2860e9c93095410b415980d6035c0ac4e478e5a181a722c04500f1390e0e381f69c83016412c81c703f11c3e2a085eb8bd61c3a71fc57b0b8237566ea85a285fb01ac0ac42fb85fa027c17d46678a3217422f7c5ef0ccd38f60e881d30ae1169e1db86bd0b4e17b62f687289c77067c22c4e398292058a71bc57b1c51386e70d86688bd31c8c2f48681060938d6051844e9c671a1418345f18be219f2718c5870b8538be18382a71c5b19f4330c7410cc138ae35b87350db138a62d785c29c4f04141534e258c6a1ae639286b88d8f1b1c3a086309c47163c2e846258bda1892710c6cf0dbe19c270fc6b51c3b1d043634e1b8e821c7a70cc0c104d5385e2f48665054d1c5e20285630d961c9438b46c18e821b0270ac02b005a1202709c2550425384612982149c1f0c84009868b0e5a1762706c33f06bd382e2d785bf0a7e1cfc3a087089c13168c703c4570db71c8c39286da9c0b072410946758e5a19d2701c091014206ca700c6971bff1c0c3104dfd812e02740184dfb8b721b9c39287369bf3072c0e685709bef0dfc1a54df5870602926f9c0d5076137c60c3844885170a2c2b846d18e5a1b420ddc08b013206da0dac1bb011a06d26f7c09f036d37b6060827288971cb43544447889602842234deb8b720c1439987350cfd37a60ef81dd0061379e2dc86c71bcb1d043984de384ae085a6f0c1cf0425377e2b985a5090e377639086e58e6a1b926edc22b1bb316e432d87110e71375e2d983310811375638f8dd38e821cfa6e8c5730afe169a0a9c0df02a5373e2b985810b4d37361d183a50061372e27482670a8937262da827705c20b5a6e3c5b3083e0e6c2014dc584ce13a41154dc383da08222d1c5730b45) (q (ReplayFast.packedGroup 6 0x21d612b8e048dfb1b9c37e48718e3617ac2a248638d7a1cda3e9c42108b1101e20387210fa5101e43184071eb1218e205887d109f15cc2d786de905b1adc37284850abe0ed2203c7d30e421b2443a88571e9a20b438f8dd30c66102c43e857b0ae616bc031806700c21b7c3d684e302ca21c40ca845f083a16fc20384f1109e0cfc4314f5187420efa16dc2e505b53d363e98721081621f42b985af09de1b7a43ac7d30e421a947a6882d1ea2139c43a4f519ea221d625a88749e9b019c3e987210d92018c7a68f69107e3d04427840b10fa15cc2d786df09c638344384f699ed20efa7bec59d07a53dee21284589ef31c6c37f84ca9eef09e414a4f7581a205427b9c59d022a0b0a336c6b90cd9218e27684e310c621c47b8c47109a93dbe19f84129edb18dc39b4f6980c6019c1c883a11ed13dae35c83b69e9b038c03180610fa61c8431981670f591f4e2058e7d10f91b2e23a8473006113261d084128817132443a840b0d9a196c274806100ca099411744c989923d3442b87d3086e212420586cd0cb60184032854904be08bc20586cb0e46374443c84b31eb11f4e3e984c98a2a132443847d388161b2c39187d30b9d132620586cd0dfe138c2644f698812213a205c40b0f591fae28e80a488173d3442b840b00c6018422f819502ca1fac31a85d30e461f4e2cb858f0fa6373c43c47eb85be018c030806502ca18c43f58e7105b53d9e2bf8f658b463d8e74283069ec33d1c37e4f5f84ce08ba205c06300ce107421a8437109e21241cd840a9ebb09742974f5b83163c9a7a9c6ff0e353d367a98f4d1eb313b44314f4d9e9a1faa7abce710c613d367a98f4d00c6019c03284ef09c613a4416887110ea11c428a84d50b9e174420e82df067e0b6c42786710d9e101a7a9c8151ea61faa7aac5b90aa6168a7a9c06300ca3d542a882dd0ce218dc7a94f558b6a16e431c8f539e9e1eb27a8c06700c20e1c1ad4f4f80c601847a54f4d8b1e21e42cb87d300ca20546e787210cd637243f54f4b834605927a4c6cb1e8f1c8c2d144c980ce0194278851509913d1623284ca899313244384f43870214ba7a0c39508113cfe2ca85d69e7b019c1bb869c9e7701a405e80a485e70b4c1794f3988ee1352177c23b0606183c33c82ee9e6f00e41948f359d860172799c18901ae0542207c40f02a53cc606e81509e5f05ec14e81089e5b0f340904f2b81a23ca60c081509e4f05440aa80df08253bbe0608eee9daf11fc76b4f258b761142790c1851e413c8e24085709e4303040d84f1f813e06c278ec5970b9d3c6e06081b1013e09aa328c06504820b4c3284f198a36173a78bc3950805393e04f8e4e9e2b0dbc34e4f13817e395a788c03300b93c3e2ca84370ba53a4e019835900ba3a4c03a4eef83063bba786c00300b93c2e0c881189e13148c2e74f0789b61eca771c18f049e3b8a782c51509b13a661288e989d97015c7654edb9db60e3a781c24f1c313c0601b805c9dff064c17c4efd85a605dc0a54df5832637d277dc30f064d3be6127826a802300441944ee587063b926fac25d1be93bde23884da9dcb17347724ef582123bae77580ec9de70d6403a4ef19bfe004a777c13703613bb66fc81e09dd7186c3094ee98786043a758c69d1d613b9e33985629dcb0974299450d8daa1432771c2b105f13b7676e82f89dc3173417d462f829618bc1084edf85f60be42ca8edd84ba173a76dc45303713b3618783289d8f16542e74ec1819e046275cc6870b713ace27286de9d5b1aa41c54eab9bf61222751c1a90c7e17dc02e4e9d8b721a1c1834e9782f21a7273ac595086e173a736ce6d0b7d39be39b86dd08ad38c6718811a9c7f04a43484e318b3a0b02163c04700f10afe15f8569058d182e02c860a8bb7018c2ed47418b5e39ba2fec0ab0bf91cf605d8ec68e770dcc7604739816a0e2a39ac36f1d391cce0338eaa8e5f091475c472d81923a5a392c16f1d991c760b78eac8e230db475947078b6a39d2382c5af1c7d1c0e2d78e3080bb013c02e44c98b621322265c5b10995131e2d884c6898b16c4262440b8b66102a203c5b3080d100e2d98402891315d4244414b80c6052a0a6c0630299053e031814e86530154194433580ce0cd2193c055064d0cb602a832c8657015419541f180a607c2087c051021d042e028810a821b0144086410980a20422199c067066501d60308074877715dc1dd43b98aee0ee21dbc577076d08460328210866f019c19b45bf8b5e16fa16bc5b505ad10262d98408880b16cc20242dd8b6a0b7216dc5b505b50b662da82d88b5315cc2d443b58aee0ed22e0c5af0b8117162d785c4890b15d424244878aea121a379c7250de51b0e39286c28ccb1c94332464b8e4a192a373c7250dcd1b7e39a87328d4b1cd435246578e6a195a319c7350c65177e38e85de8c2f1c7430b469d8e5a3a8a2ecc72d0bb11a26396869c8d0f1a2434346738d1219ca32fc6890cbd193e344864e8c731a2431c46278d12189a36ec6df0db91b3e36f86ce8d8b1b7c36246bd8dbe1af2353c6df0d4d18de36f86368dff1c4437f46f58e221bd2374c7110dd1178e3a085e28df31d0437c46ef8e821bba33dc67b0e0d1ace33d86b28dab1b5438246d38e061b4a320c7030c81177639785dc8d1b1cbc34645b98e7a16e239bc73b0b711cce39985b88e63) (ReplayFast.packedGroup 6 0x1a342fa4feb80ae3faa18fc31f0bb93fde27288929feb0e4c1da4ff38b220b347e94ff184d20c3279bc30f1e6d1f663e182690fb13fbe3e681ed10a91dd63ba875a908f211c0f687c69fd731347f58c2b00ae3fb60928c329fd7015c6268c46997f007c00a80fa989b3134094812b197d3136668812719cd043e0f88621021d30de0948d54985b015c61b8c4d024a30b26e0c099011606e26dbcdb7092237027f4c09b0132016402b82ff057d3f9e1828fe58d0e1d2a3b0c2e50ec13f8e3e681a50f853f8642281a510011dd60f687749fbf068c3ab4fdd85be388a7edc2e10ec13f6602b8cfb18ca04a46a74fd780b2314c6b882071ab53f5610282031abd3f4e02c805704f20b127e8c2051b213f3e00a802103c13f362fc8697064e001402e4e2d9c5a0c1a7e5c091011e173429a4fc98192057c0a64fc78b2e17427e2c23d015a399a7e1c3ff029d3f061d48fbf862e15c27dec23f03e13eee0bd810e9f573d8c2d44a5d8d721a02337c3dd0cdd263e1c084cd062e0d12337c57d0afe15e45b4866f16a210d42e985cf05be147c52e8b6f0ab2154c2b98faa8cdf15f42bf8b690ab215e42ab85551f7629744c785cf09e2147c337498f85be10744c782d90ce319c436784049f7715fc2aa85790ab215f45b485d109e2147c3378a5c8d9b1bfc366466f96de19bc4c7c149131d3ee602c81f9004e029238bc5b304ee052438b46c78d8e0592717c0731c5d3ede28c8fb58b26173a7d9c57d0b453ec61cf8f6b8b3a15c27a9c465090921d62388ef710ea1352783c33f06c93bc621084029d9f13cc23384c49c5f05a471283b89c4f13b40ed82630465385e17583069aa31bb432782089a3735bc6bf84c31b093416373870c99a7130c6bb4cc78d820f1a65cc0e70f59199e2c9866699330b7c2e8413389c204ca64accb919320d3c64a4cb986a20d4c6824cab870e39ba449cf6908b121fe77887248e271c4c431c6bd07691e2e277878a905f3344663815d190520ae665815d18f50d8e037806906c516962b985a4900f01bc0358435082d1e2e037806d09c613b43c547dd8662100a2c6c395076d03f6037806b01f9051e2c68e26826f16d4431413388ca083c19884ca81fb0e8420c405f900e03f402f802501260464090809505f204dc0a38133059e1ef22f3c4970ae1051e1f387bd04ee01bc03581470ce60b640a48ecf10a1051e035874b028e21440a48d1a828f01bc03583a70bce106c449841d0e0504de0128093023204841f387dc826704dc0998146900f03f402f80250126046409083e70fba0b84412466f89c6083c16e84c70dfe19ba387c70f0e351f2e38d87a58dd212123d0c6ff098d1e4e7a984c68f1720bc77b882a8bcf01bc03583a7087a106a260c06f00da3c121edc4e309d221fa153c5b51f55051e034806b028e179a07ec2a7004a024c08c813b027204d402f80fd1aa21e2a07ec05f012600940908119054e04ec09c813507b603f46a884c0854f00940498119024204d465c82a6828f051c669815f19550a9e02f87a50f96160413b80fd012a024c03482f9100e0b843c982a7028e0b643cdc66b0cc513062c082770ae616d4037806d0f421e6c1ca82e1054e198c33587150dbe372423084c11e0d344e70b87448bcf179c6894d51829201a40358d11194205846634cc98bde1caa65cc06f00d63b3a3c9c58104ee0b8471747518bda0eda02fc7930ea2017a651c5eb0e351fe67b587188fcf218c1da47e38ae6168c39087c18dca1b7c2ad84868ea30094049813b0231179e66481611945051e0ad815d190904c6257827280bf1f8c3e080250126048404a82f900de01a403581311f62017c0a383a708360bac21e87f882631f8c3e08093004a048404a82f9011201a40358131036e3c3c3fc82eb1a3632e40af8cd880bf01a47d8814705c2017c3f24147997205746a6405f9f62051c3a883c100de01a402f82e705d61fe478787e7034632a46a88c471a9e02a418983730bce0c9a7d8c06b1a22346c0d182e105d61f9c78787f89f5f094c0e781f89f5b09347d04fab89c6083c3988e7105ad3ea60ea81d70ae13e9e6e3841f0d923e9636c84589f47019411b860e9f43071c0fc4ebf9d7e0cda7cfc45d089d3e76248832a9f37032c34a437580ce0dd434e4f998b0617027cbc0c1030a02927cac0c11f27061c0524f91849638127c7c1851e993e3601688791b9a03ea7c5c4e510291cfe39f871e9f1311942444f8786a20d3c6434e818ae63a046e74f8584ce37aa7c1c5411f0317ac3934f359e6a0c9a73dce7b08091856076861500b90aa605e8c8c85470a8c2ac82a89eff096417c4f698dba1cda7acc0c7019631da7a6c24f05f1397e0c282f89c9317742fa469580a21a5243ec43705f521e623c88578b3615c2424c16f1cbe043241fc18b04aa0be213ac0bf00f509b613a808f04d9205623184868f5b0e4c1db440b8726102a3bbc4631c911b862e184590c731b743a4440b8b860edc35c8744880f0e9c20a43df89ea17021ecc3d9107e1eb4203887900c60184205885707ee0f7c3bb884901ce0e4c0b38e25076d102e3d6840b1e9e2052205c7ad080e21e4205819f07f21dda205c6390dc2101c43c840b10fa116421283e310910f663d6840710f2102c43e806300c20fac1ec83f110ae21243bb8425033e38ec0b286330db1))) (q (q (ReplayFast.packedGroup 6 0x3874202510d884a41ea885c2670a812e962798ba4a213076411951078b5e16c45e7510586fe0d12881c5b10dbd17662ec868b0645215e20e85d288df11bc42b50dd8b6243725a1c4e3168544062c0857d13dd43fe1328870a1fb099487050fb84ca08aa2b0c5870ac143e61318304a1ef2dfc1ca8b32a1eb0ce41af50f386fe113a878c57b0b0215f450f50ef88ce13cc26350ed81221122875c41f16e93ade0518eb6a1d33a444594f558e563d52873c4f51f352c5e27184ef162d2f362718bcc9627138c5894e6180a23982806d00d1cf92e3627484e31719435e27190d6a1cb138c2778b14a1c73f9c2e0504588564112870cf831cf9437e2128dd4a1bb16bc2d98b90a1b71b7c86cc67f06190d6e1c3807306b5435e2748bca979b13a45e650d5884a38ea589c4e909de2c4a869c4e909da2ed2868c39b0805421e21090869927041464950cf85d6170a866c59b08f711ec2b850cb885610845ae50c78ad6159c86350c99b02081463450c783ea1292862c42b16a9430e73f85a29c6718dc71950c1874201241df50bf85d637aa85ec2631bd5381e7038e7ca17713b436f48639ea61bae43186eaa1730e54847c39316a5387e18e8e1e8d4f423c2d143478d4e0d1a3f3c4eb063a1f9a85bc6e70d0142d628285830b7d42ce0ed8ddea1630e4c2f1509da13a1baa857c4250b7d1bbe377871ea15b118c2be8ddea157068c18650a98b360b12853c6871d151f9e2bb87e6a14b067474550a38b1e173a84dc04700fd3efe18a8fbe8d4f028c04886a6a02b1b9c80a4b0789da13bc58346a784d6426a1aec0730e6e1a9c1ae50a183463a7284fc4e109be2c2a84ec6bd0775426e1c08548a133109444950978b62119426f90959bf6121a849c25d0a9142462ca8570a11f1c843648dc6a11b068c0ce8922a117166425249199b8e2462844c41f1125415682a897896b310ac5ac48a183462282843c4251699388671082dc9e8b139483e46ff8dfe3d1274ace950b453d1626f8f44a10b161c17585c0a1070c5c1a54f798b2611bc25243b98772157e35e86ea8a9f157c2a6854f09961b34204455f8e623de470e855e9bcf379c7a04f618b261292767c57d1ec23b3a7a4c57b1e9241ca840d07b20c341843a241598312056283fc1d9091941f636f8fc18e4216a27b6cfc1069505a67b681688f97118c27287caa0f7160c27d85bea0f32b8c27d8adaa0ef13d42828ba0a0eb068c4db5073872a3bc2838cdf30ae141be1d585709c3f0e547a08e1f076941b6210873ea0d702ec75845a781ce169a834ca731f1629ba833ceb90611419604f81b88db71b6c2d44ee788ce3b9a831c2e514f91b8621282e503461b8252eca5d0f593d8e7b18dcea0c31c8c73e4f9989f63e6282fc2570a9141760c080a4909301444244f798b623de282dc5af0dbe1c8473e505989ba2eea82bc7210b4541560cf88e4a09b15d482650538b1e174a828c1a315cd413e0c081b6a09b16c426f84651ef140ce5e584e5176d1dd614b87749e5b0644796465182ee19427e6c0b51f993f160308fc485e70904179473d86e21cf239dc0b50e75405626f90329f87014c80a4f9d82f23f0a779c37b1f3902be0578ef29f2f093c7cb4f9f830e3e7a749c0af1d251cd605c87348e670dcc399472d82561cb2199c36b0665412e0c68fe0a02700ec8094f8989be3e22767c4dd1d9d1c0e17587028e4b014439250238932408a6f0c2551c09103e0c6840e9acb094c6f04c5b9ea20d1a2afc55f0811314662d8c51040a359262dc2010406316a824c38708ad17b62f68dd0a08f071c0fb50458b0a16fa821c657045d41060ed84ed102940fe12681fc8c0f181c000800b1e6940f60e381faa0771a7400583269f0315147c085a8a07315bc16250378702095c268852e889b0e0c0c985cd08993ef60e08fbca06b10f42035033863a3e225a1c4e9168540c62c4857f0b0a2f22817cb41063a2c42816cd050a8140ae0e481e0a0530e8420a5027831a3dd2812c47b006137562bd8dd486670c441a783329c23073c7084f1d85fe3c7417c452d88fa0cf426a42b780de015c15e82b71c7a15c418b80308a5714ac051852c8ac313ec2e087450cca1bcc15285610929408e2b2856b1c7a408612681f8a03f13ac242501d872a0ed26eacdd50b7d17a62f485a89ed33da422d501b861a116c36e8684a033159c2b782c8a023048c808501782fa0f0c085501382c2404a80ac06503821772809c0ab00e9404604c808b0361403e2b583bea01b3e0429f500b8b320f4a804c7270b51401e1078dc8a00b068c22d5003910e099c410473f8e7e39f2639c09b011609ca611cc7306a6308a800c4d1042907160e281c30bc53ffe34b8e631bfe399c003810a9ffb119426f84869ff71ee40d188209fc711bc2464fe188220bf22fec0630bf93cf679e85f29b8305046e04f9b8af616fa612c33f09a930761898332983705d47cd4847908e309c60c815d1849211e4238c1d02be30ea423c16102b6306a3ecc7d90ef33fcc3bac5ad0136022c02c83f9097212c43b3877904e61dd41348d708fb33fcc04c808b024606e42d6809b07c612e42588273108e3f8c3ec8d3e908f016402b88471002204c08281ed19d9211e04c808b024606e402c8057108e3f840d281051fde33b2423c05900ae34c46738105108d3fe601c805d0646) (ReplayFast.packedGroup 6 0x17ac404875584d213a42a04703a01e12322a1c26509d2438227ec85b0136022c404827304d213f4381854310c11c0e02c84ab10a61394258885d1cfa1c7c8708dd309ea216438184770f9a166c252454380b213f47bc885310b612c442e884521761f3227ec85b1012022c04d82730eaa21542a187d910ba12ec2be84830b461c9c39585eb0d0e13f22a1c5430fb221722a1c85510b6022c04d827300b220241348d7709e6216442d880910aa15f42d1872b0d0e1c9c2f5864d0116026c13982690eaa33c4429847109fa41fc10444fd84d2015c02681eb0a86364462c8cf31b42370427e8d9f1a86366c05a816f025200e4723454380ae12442a0854319ee317c27380b5061a3674094830f1ff133c62d084830975211642d88090b521c7c6e982690116026c13984830b4244dc42c84bb0e070a5c404809b0132016402b847721163d84422886106020bac3818d99078633c289bc581228542ee02c80570b3642ec252856d05920b7c2d4872b0d0e39e440450bb89e23ffe40484e50b5209a47c14ff79f520852179c17705e527c609289f09f9b137c8a74f8d89be44da545c5af15153cd60178f8c880316cc2004e598aea3fda502c0511cb10bbe0b882ee93fb01447ff49f182de042a38ec1291f9a37fc38e800f00063cd23eac57521751f062ba87c087d747143ea91b7140a0fac4fe843708bd0fae1f58a230afe47042d3895487d7276c8e08955033a0fac4f887d508be10d450291c92381472e0ce91baa38f16d42d251c587d227c28e1c67b0a2114a62c985290ba147061fa88ba944310ec22f47d78b9a117a3ead1c11cbe276c21b89fd086a28141cd841d0faa28840ca895504d20c3433f86c9080a05244e347d5a38206543eb87d5238a27c48e38435087628148e185d10fd606bc4aa88bb239346ec4e351c3a386471e8e08e5f8b9e174c12e8e5ea38b47040ca83d513fa11742e982df13b60fac7b38a22a38710e43eb87d50b9a3e5c2a451c193b615e42c78a23032a46fe2d190a7a14e1caa8dec26706111fae28d87eaa3770e5407383b71c4a38e28dcc2511f2946de21a845ea36b068c22c51b3a3662f2c2738b14a36713742708b188a63023c0488530a363027c0508530a35f135c6b284a4a2ef01ac0378418975745c48bb4b7396e62eac20f8b90a2d704441624c318256049461844a3894615c28acc2e5115141960479064a197432c8b58b7e945728ac57551178b3a445a818d03122b139be2128e6ea35b09e443c4fed841e0b6a28bc51723361522626c20f045510c62188406985731346238fed185546ae10e8304951716d42d88a8aa3530e8c1df51a79ba6152c71451a58a26135a8d1c5591c5141be2cc906ea3430b9416c519f81120254135519d8496085a7b5c3a71ed546560519194a337092c12884d6a333092c10951978312046a8cac09104d502be01f80aea327062406b81188bfb0d442fe4d0983da2cb2675cd0908aa33aa085c0c70215464618a8342a31f0b14160818f02350ea68c49177075145260469148a31b13c426b518b84b207e2879d0f30831306e1e18c1a94572a3c1708a2aa0fb15cc83e517585ca0c1a7b8c4711ee2136c0e49174a31309e47b5518786760d7a718ce31057d423e83b908f165145b62cd91710ae145868b0916ca30b13bc1194fd58df2131a62bcf2d0285313e62b8c4f1faa356a8c1c2630451460655482e514ad45fe162917d81b615c28bdc08f011a0bfa8bccbcf041e2a3a8bbc59d20dd45d626d8517042545c613f9170855b0ab42b85173879e0f2c2b85085811e024429a4c57a10a315a8b8c281006145be12d81f88b8b16fc2e2858315060b9456f516d947a0bb44ef516b884a2d4a842c2070402314a4dfc5c10b7e421417289c1084226fa8b4c2e505ad459e17088d8a2cb318466c812b1a9944e689c8917085624228b1c921083e245262bcd711faa315a303c0550c0d458617582e51395034e06980d50ae1457e0c3844ea2bb061417f515b838219428acc57d16d9455e1d68344a2ab0e54887515393b623a40828ab2a2a310ac873514f88ca1312105c12704152d461ca839316a145361ca839315593d162ba8f44a297076c6e2510fa21e1cc273bc5851cee16fa89ad135046545260488450a28f3e2c56f5077872a0e6c592502589e641da366c6cd1bad11e623c9024a28b43340184e779cee0f1a8a1c46509be42ca8a0c0b91d6140268048486a0c341842e14cc7998e1c7a89fc12305a142c685886e2a27b195c33f46058c0a0e2a804c6e9201144ee3a885a8a0ef13b42ba86df0e62425c38586f90a82087489b50158aea16c480a4fdd8dda1b94343870b060a3f742a04e7b8b0a0e6c2158e7b1c51008e0378022975f1b9c7c54ba5a0ee2e945d74f69870e3da2869c4e321a544e62108425120d44de23284c69ea716c46fd8f52a26b197c3764dcb84ce372c8928304a267119c2c584f3226307b424a512f86fe1122896c3811f7e0d2a895c02f0761405680a8718960f138c58351298aea425a431c31d10c5449e048844ea24b17ac3414dc384c6370a891c4f1083a428a1d4c3a91bd144861c18448a23f164c2e84fdd89e23f7288ec3a9212143f627484fb21f9446e0d290a70b7144661328540a22f0ea42b84f81870e09947c0511589ea4382889c32f06bd4446133870ea21f)) (q (ReplayFast.packedGroup 6 0x8d4051809f01760dc429e86110c1219ec315850b0a1e130c2dd85bd1916323c22883fd082231dc7ac810f85a6053a006c17b00a20a740048e671ce6190c00681f08013001c004810e9d4b0f042478c8900aa3a9292ac53d20d545f606c917ca4a749446464ebb991a494464480c118f23064094816f00ca013c64680a70122023438e83c31e020f0464785f30bf617dc34e86b3248a090c6428c911dca173429b8ebb089d49461b68c88a49f048c094811918e9112e1b7844aa49b320c72a8c7aa497123c2a38532a49305c411d869ca48f054463b524580ca090473352438276320a920c20518f948fe1028c80a47b080c91dcc83056631f291ccc83056631d291ac19102353e8e1038c188e0348b463e81c701761c0473186d506f6015491a848f1f5e3e8463f82591f4632140bd8c7503f648de1598c82a46b48ac388523386fe23fa089c113058548c61578c82a45f0a5c63f883f18ed48b61028c18a4570c3c64352299f5e31fa913cc191f4248961038c7aa4473cdc6434eef9dde31e22f3c49b0bcd48863f5854894cf16c45334ca1926e26b459e8a7f23762e1a417cca1105d418e8318ad6a3a72a841728a4e950b474c54282e1143d487e50c8ad905c229fa8b3d16713ae0bb451a516785d60b944e149c5a3a60bac4e25161a2b2459c4775159a2b22302515d161145548766e78a1899c327541768a3294cf16cc2da8a6699bf3e1c66f4353a43a33841a98c8ca43b0d641a78c8aa05f40bc5d9521b818e281290cc4391e313fbe1a78feea42f1a544fe9215801e0c9a8acd1591155270617282eb1381484e126826aa42313b46f549c585ca27128efc2e523bd483e2b98deaa41b0b2c7bb520b84ee0b8415347ed8b6a16c43f65209841e481e13391c89c370e5407383b6996b373c70d8dc8993f01bc034806d00d601cc65a8c9f066205243f647e58b6616d43f247f5841e1fd26c4c20f09e636227eacc4d041e3f5432a486989ca137443491f9110548162748f84a407083c8e452019ce23722665cd4d025233e2661c12719b120ae4158cc2994b3294685815f199547fe2da81a321b547f60af8ca6a3f71a1c87c4c31812a024c17f441b874e106a270c5b109c21b7a23dc59308f5106620c8c31082510ce19c8433082547e6036806f1ded47de2d884dd0b493b1e21e8ec69bbb24ac1c388fa8def37747c545ef882237c2151c2a30bde1bda466c8cd12493b0e7618216a3eb3a147d951f3816a3a7a7a9c4df1ea547c62218f189dd33ba45cf5163a272458c49651ef8b360b228f6c47709ad44c62c59130a3d711dc8f4c51f09ad479617091df8b6a37aa8aac41b1e660f4a466c8cd096224aa84bc1db1ff9415e17b811a91ff0c54206834a919b415c4939097116a23342da84770b2609e42b8851f1e72479425589230aea17442e782f7083a477c206891708923ec444d915511fd425e82b89270a3e11dc26b88e30b0208342d187210cd6372446650578956248c2ba81db212d409e20c90270825326618284f1193120b64169056a3cf011403f51e5895613b44914bab975600c28dcc3832371478e2ca84450ba547861768581054a332473e51df87060dfc79c42a583da0a9261ac04f00a2015461a4d47816a02c46a351dd809e02cc11b8086a3b710847cd51d98afe107c70451d589de404a8e0c2ed04ee0b5a3eec39b0fb9469623b91a4994347548e08ca0a3af151c81b40d581a2035420a45138a263ce28eac161194132760b0815b1939474e5708a3705da27628e8c171017218428e7c52b0a5e0e0c2e951cd8b1607b442951c99b920b8433451c58aee1b7a662cc7d198a05746664ca19952056c65051c182be34428aac14922a9465e7d48212a29f3ea47095143893215c265ec31306e60ca216cc27705b130c60c681509853064408f499f997a30c4614489f933e227c0d2897aa26f073c12981f6a20b035c8cb4fe79f3209a47f350bb884a42ec0d281a3112d42ee46f819f12e9269e4d38acf11de067c4c149a7a176269c0ce892ca17706940d188a6a0ff0df4288505b867e1062807c43508294026067811c9fff096c0fe4ff9831e047a7f7c36b07190eee07383ba8fc715d43f185550aa642527bcc56b082a106418b91049e970dfc1a14ee994da0bb45034ea384f20b020f1c2df03c60b02723c57320b5368613b8f4b05c218c473882d89b3b13ac58a4d9b8302054400f8f3a9b3338f40fd421786e60c4c19341d7842e084c0eb84d49aef05f47744cbd825604a465e4ce99a92350c1e18ce499ab11c426b4cc18a2a135a42bc2df10ad30b602b8c2d19d233540948cc099d3049c0958ce89a27161468985c299ff1f1c1f2875a98d733e41e18da6873b031c1ce83c6986f33fc61b8c6a99ef36bc679c4911b4d33c619784d498bf13441a24c5982923a42066c0cd018e0eda152c277054921860588ea290bb165402b83a7087a0f4a42dc4ed2011216602c80570ada1594162480998a6124463244fd89fa202425c885c90ab1d442d1485384ee0b8415248099012215427e84b510a6118c2be84ed2165202625784fc8f9b1adc7fa44fd9012214c3e684fd09e2216c2588fff10b9202625587cd901221743e684b710a51f3642a880910ba13f47f987cd0b163fbc2788463092a1bc4422c6e52081202642d885509fa13c42be85a30e4e) (ReplayFast.packedGroup 6 0x31dc0bb8ebb18fa0314016802b24a6456c1798c8b219a08543238c7f07fa043a179c1bd22b632247e180d718ee018c25181771d7631f402980d901b6494c30886a3204619dc72980c500562f4c18984cf042a14d463f85bb0b8e070416982f30ae219440a7829f053211842718400899f014c08684bd066e0ff49148571099e431a914c5c707a211428adc1bd1f86035c63b8063094605dc75d8c7d00a600b406d92530c221a8c8118e53018a00ac647915b19160ffc7ce82d318fe085425e8337062632228adcc77219a10541a550cd80a612f426890c7a2b631fa83fc36d1919408e7e180d718ee05dc75d8c7d00a6018c2519253010d06f60de8fc3831232327acc4bd042a31fa0decc9101ae31dc0bb8ebb18fa014c03184a324da399c73181bd07823bcc64441bd81ae31dc03184a302ee3aec63e805324da183c36a81bd191e49ac2de84a320fe12f47e141bda4da322475d8c7d0922014c06b8c7700c6128c0bb8e670bee398c0de8c2902463d6460c41bd9d7631f4248805301ae31dc03184a302ee183c2f282971f7a07c463f81bd245a31ec7c88c809f87035c63b81771d7631f4029806309460314016802b042a31fc0e082d31f8608442618c8b183249b40438e53040a053c64083fd232a0d2a7e1c063094639a493686089d7748dc75d4eef805607e275dc02b03ed128e75d8235005607dc75d84a31922092442444a39d7608d4015849d03f1128625084a29d7731f41228c85047e31fc0158e129bdb173c2b284d4889705cc225427f84fe431c866400382f601440c48129000600142f985f70bc2186c084800f19120db43889245091e48a2002c18900b9000e0bd8005000600dc0848c7b0c463eb434d848f0e22322224bc3710492399a15bcc8502f631d40b88eee83a301bc1bf8497192237b463c8c89190e043460c81d1091e124463e8fad049a3af48118c7b00963ebc81f81f918fe00ac75d88ff056e31d20e8c30f06da01540c48f370652048c094869b190631d41e681d11852441463e82b118ee091c642806323a137b6644836d190e062408680c118323af422e8c7d09223cdc09181b8892f322464382510a8e125c6f68c78892f151c60c836d03123f0c2478f37024604a463a8057079a3a6c6148019005a036c24b916c9f8700e4187836d00aa062481b8ee518fe321403281710482399c30485f71d3e048c0948c7524b63a6c63e80c51f8548ae0c48c8b06a60dac1c549fda45a3202397c9fd064d19ee2f28fbc831302d460c410d991232340868c7d00a605ac050809f06da1cbc63a818f031206440c18c8518ee323c63c824500c6115405c8e67010e1a7473186770d52112c1c585370cf63244915848f0a6616ec6438353206e07b4934467b991a30640868c7d00a61cbc63a818318f202e41b6818918ee018c0b5818f190a091473385f71cc619ec2488f5980ba0014194472f991a0db40868c7d02d61cbc63c80b924a20f0c6478193031a321463b8f59048a0a740318a0502523062928cc8d0e5e31e41b680b9247b1c7460c472f991a0db40868c7d0302061c0c28c1918ee323c64280b507861cba800d0011915488e0598c18909348c464242439f2231fa086c10d1832090c63a809f0cf63244641925d0566411a121c09f24ce0a5c60c810d0cf604a46488c7924ba06040c38fa11eb2323c2478c891aee0f0c1bc86230d360caa086c16b013e30640868fa11f5e07f463d925d18fe0a5c91e8c9100ca090c63a8c83055e21246468c7924a202d40c08f591409043660c804f02d6023404f848f093a3244644837b021a31d40c781890322060c6428c77191e31e412485bd00c602c430786d50a1e14dc1329222821b12746488c8906f6499c0868c8f0326061c93252679832023404f81f7038e31ec103826b190149964248c78821b32241e1848f02d60a5c086525d98f6081c9328c80821b0434311869b24cd19ee92e867b18f14976091809f025231d4641926f18fa0acc0fe925d03ee127c1e58e3ca4df49b40948c75191202c40b5804f031e3214124818918ee018c7338e6324d648ae9158328a4d71244644467ba4da060c0c08187030a31d463b8c8f190a19ec63e926b0e5e0f0c644526d86f6322233dc12918f2014433d926b816a3232933c3c3065519ee0c28c850492061c64785bd06fa060463b806302d6027c04386110cee19ec933850f091e07f47d7829724d30bcc63f5267813e14dc6f68c810a7a3232911c2731901212660c80b1190a05ac04f804f10920a5c823913703fa31ec63f849d191232441bd92450bee3c02424cc19016232149118c7b040e32049328c9110923222932c08d1d3121260b5824906f621241e18c8f031a31dc7ac8063140921264fe884900ca498e0058c7f065a123c7d75223983202c404f8fa11912123c24e8c9106f6488a930c29703ed23fe26b88fea4bf063c090440f824604240b7814118f10746811836d049a02d40e8925f057b00e464341d180aa17cc2fb85e10652123c7d781f903fa31fc0e882b9057a15c4642924502fe05dc647840f18ed497e05a836d00aa093402e8123220a31dc031925b091e12741948c911cc6497415c8c85049205dc733525d83ee00ac08e525b849a3eb40fe923d18f50c461b58311066949662479257991a094c63f8065049a320412d8c9100a2)))) (q (q (ReplayFast.packedGroup 6 0x1232028c13b023604641e583cf055900460b98374801b411c9124009991241fc7e180111912043c63a8c8d001248f463c4009801a0024647801f0496320401291951f29003600880df18fa32240878c7509463f0c0288c91092200340de8c8480a3004406f8c7d021e31d425180c504ba095c6428c7f02f60a7476240119f8632240878c750782037c63e8009191e053c63b80c5003e0094008816f02f6041c63c8c8508ba0aec60c81ff1922322c248831300a23234102871119021a5c7ca8dff1c06103c641405188ba023c827401181be31f40288c85002206f612789fc8023004414b80510a6a3212008c051190a0f040048c8f003e00940e881bd192207c41c182bb0b9a37d4008924b01850146644810f18ea0f0406f8c7d00a2128c062829d03a206f464881f10c122814008832501be31f40878c7500a203140f385dd00b63062008c10f18ea128c0288e670c86398c06f8c7d002232220dec1d101be31f4644810f18ea01442518491037a322406f8c7d092213c40048c8f029e31dc016801f004a0434032806707b231fc645837f08220d2c052914909a63d820e8c1d11902092e06f821083a3037c63e8c89021e31d402884a304a2092c6488c7f092201947258fbc81bf037c0e8825318fe0194251824d1902488c0878c7504b232140bd8ea524b107460048c8f01be094c63f825b19220194251824d1902488c0878c7500a20964642817b0c221a8c177869d0c76183c33c80a3018a00ac08681d118f20c0c179817b0782112422884530b7606b408282f085df053c63b8c8907fa10443998c8a83a3037c1298c7f00ca128c1268c812446043c63a805104b232140bd86110d46096c64880a30012323c0a78c77191207441e0845d03fe37c464583fd0e65074606f824d1902488c0878c7504b232140bd825318fe019425180c500560bca06fc0df1912043c63a80c500563bbc247832b0d2e37fc0fb82971f76212206fcc8d0012323c0a78c771912043c63a84a300560f0406f8103183204a463c845d03fe322c180873a81bf30640878c75078232347e184a3018a00ac06f860b02f6321401581d085770e0c2e68f9e83ff0dfc2f740df8012323c0a78c77005a04340338001191601741bf8411068617ec224834d0d66114c1c540098056002463e82ef04b249840048c7d05de09640878c7502fa32241e1814f18ee037c06e84a3018a00ac6bb86230d363f0c739806500ce002c63f8c8b065a123c70881ff09a60aec2b84301891e07e2177cc85191203140878c7505de35dc311869b1cba002463e817d078601442518fc31ce6491493142ef801231f414b810f18ea05f420e814f18ee037c01581fb03ee402c92c4009821e31d4004829d06023212004cc8905de3244248810f18ea05f41e184a3018a3f0c0048e72860348b46408c8905de324424883ff083a053c63b810f18ea128c062810d052e320c41f830118fe428c0328fc302fa0f0c89f869487ff32240878c75018a092c1278c7f190a0a742008d7685df48b4640810f18ea05f464483c30946031408682511f8607c4739829707fd07c6015806500ce400463f414f85de07c4648814f18fa043c63a817500c6322425180c5003e009408682511f86144405280c1183231e4646812906da306c5028c8f052e133a288c1f11922043c63a817500c6322402884a306d20e041c186111916323c34d831307860c9a177cc81029e08420f8c14f18fa27f40f8814f18fa043c63a824f190a0a747e182ee83e33f0c0f843ff853a0be464241f1821e31d40a78c7d05de0a7464281f10a690bbe644837b021e31d40ba84a300c60144308869b0c1e17940a78c7d092200420f8cc8906f6053c63e8491021e31d40ba806300a2128c14b8fc3037b183c30885e50d36004600881f0829f00ac0a781bd2446408464041bd829e494c01583ff04a609641268c7f190a32040de82ee87ff3bbc0a7c02b029e09640e8d23103ed053e7e1848f190a126424e814f191232441bd810f18ea05d40318051094603143088e730d360f0c64783ff1902323460c8eb503a2322a1ffc10f18ea123c642849d192212640a78c8906f605d42518063018a39cc1e083ff00560bbc1098c7e85df32240878c7500c605d406284a31ce60f0c6478a050246014416982ef1da231e21ffc17524ad053e6448c9106f6043c63a817500c6014425180c5005a00ac086829707fe320491181f7226e18243078611014631fc31586d50d360b4c0a783fd09ae0d2c645831309863e741968511191e0f047924535821a0be2267c29d1dc23212200c6211f790ffe126802b24c10bce73981bd852e07ea087c10f037a32441288c8104b608469168c7c837b06f408780d718ee018c25182f3190209341088c8918fa014c1bd8fc30c11084606b8c77021e0bcc640824f190a092c63f82d3049a31f40e081bd0146128c062802d1cd218ac108814f097a130c1fe834b19150bce9168c7d0056036406d8c83056607ec24f9142837b043c05180d718ee007c012816d02ee31e46428f9704b230649208c80821f043c6428ebb18fa48b46418ee31901043e75d8c7d00a6035c63b8063094603140158177037a3f0c8118e53021e0da41c183810c2232246478c8b0d460ffc7ce831305a63d6419b410f837a036c06c85e72046394c0de8fc301ae) (q (ReplayFast.packedGroup 6 0x39c42a453b8a760c1263cc4e90e3131de07385ed8bda1eb263ac31d0726039c7174c71874243047764c6f89d243ea620c4dd2229306e35b87ac8a0b306c5e285051795306e27a84fb178530665e48bd109e62f3a5f0cccb18c12f56718811897a705cc0b8873e93fb3c9c20b485b80e63764119435d84ca0d72424c51f1e711cee2cb82c120ae0b1239ac33f204e0ebc07d80451e0d1cce26d84d504ae14ca156c2c3058a0964156471d9a6233b40948c528e0305240ce82e11c723d5c16c46d59e660b0a34ac10517c119e619886cd098919de0a482d8875309e41d4467589e23b1a315cbeb1d7118862da82770e29183e21e860b874e3dba303c36d071917be098856b20b5170e17285c28bcb0db438e45dd879a30a22b1c4630b12158a2dfc3a1067e409c1df410f88e204c406f8f070392011c0874527893a3ffa21cc5930872149c2e745bd98e20d44637453f992a340a29ac01b005603ea296c2591dfd14460478f1e8a1f02f403e450b8b6a1b7a269cedd0ba5133e0c78f7e8947022404981b683e3083c0f8449f84f246b48a24497808a01ea242c3af075a37a2207c5150b2a1742184c2e11b9217c41844401a1962ec21ffc02f0426086412b852c879f0cfc78243cb87960f3c62282031a5d0f3e103820118810f2e6918c3f040a347a1bac02b003207821aec4e909f640b4820432da26a121a180c3870a7d0bce28a85d085e30c7480f42ef8ab6377a15ec279059603d414a42b784f20b2c7b942b385662e1c2aa82b6857716a409686250e510ade0ed885a856715ec2be84ab17150aae07387f8855301bc1bf8f9284b733f466d8253824e31a2128c18d225d090e2b3856f058508fe8b784d68473027c0fc416997aa2f5c0b4421189ca118c29f8d05090907fe277835c83e3137487741e789e233520e8c2eb21f106f61c9831d076906260c9844e82630cfc26d4115833a099c6a28d4b098634ea087c079011e383410a410da19616fa083c56d0aca0b02042c4e909e6119c7ea405186de05fc34e403781a20bf2006c0b704a100268ac916105d60bb4461400781723c52002c52b0a660e0426d4003800e000c63e8239048e3204648854704d9000e0018c79000e021460c800d190a08ec6408c8d021e0012001c00301823204003823b190a08e463e8fa32499001e929800718fa0024006c003011e04340838c82800f00240288c750006029c60c804f040a32040608c79025205bc003869d0be607c2003c05118ea000c0608c7902de3064094806500c648bc003400980a231d400180a71832013c642817b001a32040608c790252002463e829d026100260068c8100123214002cc191c8631ec01b800300a231d40608c79025232340bd80a7009e44dc63f92450bee0012006cc1924820034004cc85022a002463e414f88ba07fa004c14f00c631dc004810d02a1053e14b805118ea05ec00180a7011e30640278e671cc639740c4814f1902321c1038c7b1f423224247824a8313014463a80031832002408682a918f238fc923414f8006306406082bc822b0a5c0288c75190a05ec00180a71832013c08a8131800e1a7450285f31e19001e001805118ea029c60c8007021237fc64385f91d3d04560288c75000630640948c79018248fa028c003014e30640278009021a04c41e08115018231e402885e124a6053c92781d1190631f41588c85191205c4122903a829f062463e814f24a601440018115018231e40538c19009e080c63d8c83056232140b882450d3a01941214189a46e053e0c4814f18f9062664480510bc2000c08a80c118f2323409883c1014e3064004836d1de6085c1958c911916123c8eb8c7f047e181c0b981bc829f01442f08003022a04c41e08c19029e123c6449253065501460018115026230640288c7d029e16641e58e3d1d0648ec028c6a91832080c63d8c83000604540608c79191a04c40538091001204341e685ad00a23224647848b06da11541c58735190e0d3429b922b09760c5c23b8344822b306464092410012043408a923702310456098811519020036001808f001a3062098c009021a490c08d40238272046a001c131042232246438c190262320c9118023046a096c648825318fe0964642820718f6323429e837100ca013c086830f031240f400182b318f231d40a0817b0d3a1aa476d41899832013c004810d091e126438880511cc6079c63a4023991a04c460c810d19120db40c4848f093a127c24c8c91047a14f41038c7b19061c0472a90470566143c2858c85055631d425e85bd0ae205ec647873b19160dfc20680228313489c098cc81232a322415d8c19191a06241b682ef19163ad473186ad026231fc17885371f0e0e32098c2ef191632246469195021a0adc63e824d02623ee215bc2bb183208fc39d8c831df20ada178c10d18e6396a177d195021a01bc75e8c7d1832320c101828d18f50af60878c7885773a6464882bb24d631f215dc48f021a09348ca8fb8855b38f40fc4251847a399a125c36d1d99079e0c4825904a6096c6428c7f192205ec03284968007320c0f38c81000632320f3c1d101620a5c0f381f1857a01720f3c303001204342f986751db2491a0e8c1292471053e0a7903e837b3cb4647414f818231e4646810f9906000e14b82b3055e31d40018c84820f0abc17c40df88e2) (ReplayFast.packedGroup 6 0x93c781826b1aa6029c0b6863d23aa37aa043c15f0192018c6d581771dfa3f246c683fd1f22359470282571b2a3604160809f014608d46df8fc7015a014c2ce808708a20df46de4041824601046a9812b18d101060c18511036238140608d8d043e3652009c0ab1e66347466d8041005600b406c8295021232ec08c81230026063c7fc85dd1dbd004e0918f331a3a057c01d80c900c6302c6d58177029618b472986170c0603bc0bd8d8d043e0b4c1208d950f1a252c7218d8118d2070414c829f015218bc009807508da0e5c18c871282f7048c7998d1d00c63e446b28e0504ae36546c082351b7e02b4029808706fa17746de414b9e6634746d581771dfa052c6c6894d1c0a095c2ea85d107a230a208cc15f0076032407686130c5204646ca8f9102f636340c78efd1b5504660af80c9007603b430b86010c2618a40568075043e0d346c68d651c0a384c12b8d811b5636fc02981771f8a0df41bb8fc91b7a36ec1fe8f4a808302ac7998d1d19b601040ad815f1aa632ec0c180bd036e04641f08120808302ac0fb81230082014c3ca878d0f0e360417082b91b5507de08c811d1e16063c0c191e308be36ac6a98983134d010666d80ab1e6634740648041052a042465d803b01da184c30b862903ee027c0b5818f1c0a052c6d582d31b1907de0bd8d95043e36340e48e051c26095c6d58dbf02ee3f141bd8db482f73e446c68efd1e9a36aa020ccdb01563ccc68e80c9050e09ec6b4804101da184c3148c69040e36548cc8d8d1dfa36ac0c78f4c815707dc6ca817b01563b546b4820718d107de0bd8069015639ac6b482951eee3b4c2b4856d002a12347c78dab03ee076c75a41f78ba246e42e9417b997605ec6b4829504f607dc6ca9199044636320fbccbb02f6089c6b4417b99b632ec01d80ab19fa031c0bd8d950182484c6c0825b03ee36ac797861d1c9a03b40af8d1d1e520dd425a826c83ef06141278e5505f209e42cb82c482f7336c65d803b00c233f40568253039235947028e1304ae360404f82351b5636fc0bd829d03ee34740af825b018e3bac34841f799b633f4063815504b628141bb837d03ed094e3968cba83ef36f42088dba8157336c67e80c71812302c6a9812502de094c65d803b02c202ac076863d0c26185c30d86010e4a475414b861503ee36ac6f58de10e5b087c6c646159ad20a54113822304f636548cc8d8c84a731a40848d6904a602fc1038d9484a7042414a827d0ad23ddc6a98c690162050c66d8cfd024a01f41af825302b63474798818b209636ac2e9800884a7336c63480350c290426023810900f107de0b880c701da18f430983030c3636547978e431b01042605e8d5319b631a40958035017e3654053810919fa3ccc68e80c902b605b431e83031b56081415c8d808213336c634803504a6031c163808f011a029c05e805d1aa617cc0b7872d0c36042468e829702a200ac0fb82f91ee518566348cdb19fa096c06386149ee736047978daa9833019411b8e668a0b141460c432d89da098c0ed832c9eb30c7484e82f09eaf13b42778b0a9eab13b42718bb68cf30e6c0a486789ea7165c21a85d29e6b0cfc79c4f2d8b0610847144f27833e46ea792c1491e0d3c7e71691cc8f373c1c3cd91cc9e3315d47a94e39831a05523fcc3950b6a1fe24e7c9d709d6273a2a2c3870a8938ce7198e389d0b0b94742473f88421cfa779c38106850bfe17f824f21253aa613489b89d0b0c1c7428e7c8ce315b42b5811701c114862908f3884b305241ca867105b1090e12182591a89260e4a68ea890fb21f476f494d9de6260c176894c9e2b15648d04f1185ca468c8d04f0d97a209a45754f0785c20b62779c2e505c2256a76cc43d206a16542e98edb1db13bbe0d191749dc715b41564ee18346224a76ec48d01be3de276dc3a7087a40d47998f7c9d9b3b3449984df12813b660c584d29d9b139426e89309d8b23d427288f8848b09141208d6e9143228456489a1033a249a75ecbad20a226e275dc98f08251cfe172873e9d73062c79844079e66101a75ad167243d3a9628a8ec69d3f15a42b78ff69d07036492f4e7fa1962e5a734c585215d31362718c4c9cbb01948ee4c1d86e630726a3c34f0621133e1b68efa85730ae426740238306008a059c0b31a8d396e0548f109cab093c8ae4d778b4235da725c59523e138fe0148f348b8b3e6c2e247138aee1c4a2a7c5b30a9d38c6140917e90c7137c4314e2f89d640526fac5731ea9377e2778f809bb316c48124d778af640c203bc07706cd094620882509a97095c268821a9a8b159c81c4d1f84b207f2450c8a1033e06944be48a1914223a2416c31d10591b6e36d8e3a9a27068c80d4d0388c606f42af82f08c770b840a34639884a433c31c91b48bbf15d42ecc26921b511ae231846b0bb107be0b7830f008618fc31d8e631cba177c34e824b0e4a07bc23584ff0929332e21282ed0e81331e27685a4991704146454c919cfe3742647c43f1e31323632d82328c8b0e4c2bf85a321861c8438f87290d6e1b0436e87ad1fea0f1c1ce8457008605bc09280ed0172185c3224c8b85da09dc689461f8c3e021a644d041216e3a2a180c4e70601321e0d28458828f09dc0a34c858aee1fe2641c58505ca3a247f28e289903331c2d14c7f8292443a63ecf830b450aae2bb82aa98f7))) (q (q (ReplayFast.packedGroup 6 0xf041fc83ef0fb61f146e8857f072606a4390871f0e521adc36086dd1fea010c20281ef078e46d41ce819b1de9101627e8dd10e561a1c39486dd0afe108c2138789019a1d3c091805900ae068c0728e9508b60c1c05d823b140a30bc1028ce2835306e40bd87ad0d7a1ca46e881a88373048c67f41a9859e1f6a0bdc1a9037217243b583e9035206e42e4876b07ae05ec0d485c90efe13f43b6857f019a10143ab45c9837203342e483f509fa0fbc1f288370afe1e7c202c1a3080917260dc817b07de21020dcc1a902f606e43bf83f50b9117b623187a48b9305ec27e80cd037206a43bf85c900ae06ec7fd83e502860c1c42580e314b9172602c805705be0afc3ed82e10fe106e60d480cd00b2015c0dc85c90bda0b7c15f8fdb0eb517b627e809900b2007c1ee876d1ba23d9c390872b0d6e1a1c3ab8151060a1eb40ad8c3d040a34522e4c1b905470fd427e41b9819a06a402b81b9054606540d185c907ca050c3d180e30bd9172602b8059057e0b7c42c8d4523123f4c3b6859720c21e0a151c1b908a63f4c2bc84048373114c15181b907ca1e34202c0cd00b206ec6988c47040a3a520dcc2a308a603340d480990116016402b81b90eb6339c6988c471b9e0a743958687040a0c2a151c2a3019a06a40d187a307ca1d5a151c3931ba21c8435b83b701c60f0422983b302f60264045805707f606dc0a141ef8f1a430a0d4c1230352404465f8fea8353048c04c808b036205ec066809d0132016402b8fd907ae0fa427e81a519ce06a4425810507861f6c61b82bf1fa6172c22741a980ae13f40d28ce71fb2016438e81a903de0afc7e982df0af23d920f7c78d0b461ca436e87c70f120f0c71d41a9853a3d8a092c269020a33ba066c1a9102607bc410857d024a206c04d808b04e6033402c84e904ca36446b8849118f907be04581a91026033404c805900ae3fcc3e181ed07f20fcc3ba81b90e3906a6092809b0116005401084ab04e607840668059189d049609284af102504960668059024a06a40f78d671ab612446b541ef896a076c40741a9802a008425a81e0824b04943e180cd00ae016415f8fd30b923fa2092c0cd011607b425a8e991f9e3f5a066c0cd103612bc409812509722082092c1251002374439086e5019a206c25a9041101d04961f183e507ae20843b387fd024a1af439485a8824b1f2c413885d0fbe2012066c0cd02f6208409287d909fa1e5c410880109fa15fc2d1871f0d821c9c37a87210d921adc3a9804d02460fbc3fe82a30726430c3d6880523b210147fa83c7078a05bc05c839d070a056c0f781a88fb305ec4108125100215fc2d187210d6e20aa3cbc7670db61e5a151c4fd104220042bf85a30e521b7482487fb1c1a47dc40b41258f96209c42e8805019a05ec41082a3086e13f42ca809b0a6e022c139805900ae0f941eb85a90ece0b443fe87210e5209e435b86dd0592163422c8457089a038c4cf812b024a14f461c42a38f96209c42e880507ca0f746e083d70ece16a461687fd0e42038c35b858c82f70fcc3ec40cd819a20840bd84b7101d05ee0bd881308c61074066882107c620043e58827214613c482982df059a0b3c3e18767020a44c40f682a282f703342588820819b1f2c41380cd1026260c0bd8816930701644a6c4770a3e3d820bdc0cd102612ac40784e50b6241f2066c41d019a13c43e58827013602640bd494b984a15ac7b740cd8afa168c39086b70f96209c066880110ba0f5c1f288050ffa1d9c3efce1b0f2d033624780cd0afa168c39385eb0e421adc3ef84fd10570fd43b3882b07d21ff2415ccb90f2d1f7e29b809b013a14bc180841f0ff6383440240cd8afa168c39385eb0dea1c8435b875300ae01343ef83e510020fd427e830107de1ff43d68ff5008637046758ff507860334249846b88d211aa3efc5a1083a1f2c41385cf0b2e0b423eec05900ae0b4413c91ee8f971e5c3e5880107c620841ee84fd0af6015c1f283d70b461d9c3fe8721033e039c35b90c3076e10741c88f7d05a11f2e3ee83f30f960fd416847dd8f961f0c27e87d91042418417687de8f971f2c39486dd0e421adc3cb82cb0ece32e43fe83e921aa13f23e5c2cd1cfa20823cac5750f951e362bf85810f8d1e1e12a8e9e8e5f0bdc8f142a585c20a946648fb28e5b1bf47e6462f8c5e20aa348c4c31b2518f6035905c8c5f32940b0815b193518b632f8c4c8c3b2e142108b9c8c33485c005872e8c2f03447f0461580c63982309c40d06fe4642008c4550021180e0a48e7a8b3b098c574453f8c3a1a341914521976a2d8c5c187dd161111b61988e1e88a315d42bb8b3a87a337341df437b861e0dea1bed11717550dee02a837b1cc90dde8c5916f1f8d0c6613c8ea0862b0e6c54e429f8ae20ebc1d680308533289c57382e11519096e18a91ac84a7325429f8c9706b2341a120c5d108a1088e1b8853d071d087623885210e6507de2d187210df631f410e84c6838302841a1417b9e3a17520a5c5af0b6a2a3a08ccda30786367a084ccc318c103be5d28ba681db35946fb82c0815b0e0462f40ab80c63a5a008c36b017200447564087930625344b74041a18a2e7a01dc37124a9004e66d8c09181602ac7998d1d0192004c13c8f77021232ec01d815f008203b430986170c3218a4300808705be37846c6821f1b2a) (ReplayFast.packedGroup 6 0x23c6f7478d8baa061478e47898306047a3c1c091014206c2221c4430149026604c8c23069e0d64610477f8876174a294c2f50a51051e17081a51c5a051a3bcc57f0b491dd605f807c8edb118c1e8c0730659005600a83d08c7b005431e429f802a0a7a1bec01506f9121600a8484855300541544479802a11e224fc015093d1dae00a92208ecf00548b646cb802a1b2a3b0c0150fd50ea600a83a88eb700548b84757802a38fa3a9c0151f291d3e00a8f3a8e9b00546f440a5802a0292018c01500611c4e00a8dcc8dff068c7f846f5833a0c32376c47d22391bae21a8f6e879f10d48079157082d075e28a833f079e30940eb85650d6b095417945e38d6a09dc2f146c18a2a194c2e785670aca165c20a883f19810c2e28a843505460c2c32985670b2e330441f900e8d470ac47fc4699863a07bc2aa85570dd6407a33dc0e31eed19b60a4879a8c5b072466046218ad215b413d82f31c26330230cc477235d0b660a48e1b0cda0b622afc55f1ff917261708f848b7b41040ed82630abf18b437641bb837609540eb855f229d06ee78281bb198111b62328331072a0c7423681bd0e261aec16a86fe8ac300ac895455f8ace46443098f0889fb149410944e1863a1e52213c07f080b01141df437b80fe011c06f435584d23f7219bcf8b0abe0eda190c33f1eb6105a185c4350ad6159420984cd05450b9e00a8ed6835f06bc8db42ab81ce058a151c4350b9d07167f891250ea906ee23e8f4a835308340f3417b8a3e3ed2066c6a3066d0276067811a813745f408d40998b7a307a045c30f064101662a9855d10a9015e1c98c84809b107c63f402183da158200fc395055500560bd85ad009a007c3ee82df091e0b4414b80cd0136022c02c80150042015c25584af10ca09cc443826903c243e46e581db0cfe35846b18d590cae092c8a5867b0d31015e066817b0b5a013400f87dd05be0a7200fc09d009a026c04c808b00b20054010826b03c2007c0d883ca803f022c04d826b035201340668057003e00540d284fd07d203ec131899e813b12d4066809d10e605ec2d688770b521cac34387270bd609a425d809b011609cc02682d104f206a402c805721f23fc43aa82df133e0b24148859701be21ec27a886e813b05ec2d684bb0136022c13981a9019a015c0dd826905ce0764148848b133e0274185867f0d06195c2f58dc50eaa083427884d705450276066817b0b5a12ec0dd826900ae026c0458273035201341738291133e07641688279013a016416f82c90b2e14cc0e28cd5041a3fc489e8dc485d309a474a41c582f601342d682d104f2016402b82df0592165c06681c505ca13ec2a187f085cf026c045827302f616b425d81bb009a0b4413c809d00b2015c06f852f05460b7c164856509190a8e04d8021042a0334134817b0b5a0a8c4408d890fe10a8e066829d837216a20e2c0cd04d205ec2d6888f027e22120ddc17b051e03340bd85ad110e16a439586870136022c13981a900ae06ec4cf8e8a8377098c06641a98ef20134066877f03521e0c73e872b0d0e43e402681a90f061d8406641a982f6013416882790efe033402c80570b2e0b2416f81a90eda15fc2d181b9a3f61caa0d4c17b009a0b4402c805704f2165c16482df019a1dfc1ee84fd1fbe3eaa0d3c56f077d066e17091ab1b9104fe2be813e809b05ec165804c827f13742798c7c809b01340d481b907de2104066879f0b020fd427e8119834646fa03dc4630cf101360d4813f053a013403d83e50f4501ee066858105463a52026c29d019a04fc03d81a91b9e1cac34383f509fa42ac0dd80cd1b9e1c8435b84fd0f5a3fd402187290dba1c7c36087270bd60e4c1e085810aee048c04e80990e9a1ed46398119218638241ce83c5034e066c187804d0892071482487b11c1a1e720e2c4dd0a8213cc27c837a809b01640268c0118ba35d40e28e4923e5046602b841d19d2115408c8cf4853b04fc03d81a9019a0b9c0668581024605ec02b83f5028213f40d18f6306aa0a741028c2e85cf09a43da413f80f606a40bd813f059e0b9a040c08100b90b9e0bd8141200603343dc809b0116016413981ed1a5e0a8e0d182a2827f01ec0bd813f059e21da09fc57702f603342588c730956221c43284e504d20fd40a084fd1ff618ac186407b83720ba409f81a900f60ba42c0853705ce109a174c07b0352101427085370b160b9e066804d07ea373c27e87210e521cac0d190c30c661b743438307061a3d3c22d82e905ce0dbc83544e1837206a425a81ed10ca033404d809900b23f3c3f882f903b60b846ae440583721ee425a87a71f661c8423181a90b1615dc1f287a3072618843c7407b87ea13f42bb81a900f60fe409f8405084f12bc3d54405819a373c39586870e521b7439081a309c246d470b8f63083a0b7c20284af0ca621ba202c4af10f504fe257887680f715dc0d4812302f60b3c1fa83e5027e050427e840500f5108e16f8652880b162c0f68355096a10121aac0cd1b9e1ca436e805900ae3d8c8618e9508b6338c69982e905ce0de405d83c30c3101ee27e801501160d3403d809d0132016402b884b1ff61ee40f68ce317ce34cc6538ccd0786224c0af8d3906aa343422484111a69101606681a31ff61e9c0f7c4eb105906a61fa81a883730b3c0bd41a98246033427e81bb0372)) (q (ReplayFast.packedGroup 6 0x24ac0d188ec92673b1427384eb12653326661898a998b066c65d4cc3948e279c57e8701153132fe2ba90949977250c4528913123e235c49a86cd11f5329e1a088129143228459d4ca58b6616d45354847908e308264ec5b30b6a298a64dc5b30b6a29a264ccba9084a2dc264bcbcb22522eea64ace8f170d31fe10980048cf326345948a5715e219e45924c75936e2edc5b88b4518ea2c52639cb47128a26e45c991bb151909665a38a2713722e4c12c8a8c98d30cf426d4c5f9f1624d261ed0f30829007e4d9893d1682007c5c44c398b6a29fa584c4e909da13bc5844c2f93722d1c5c98a8d128a3c9c5d64c2989d213b45dd4401a196100473f841f16f1308627484ed1265211e27484ed13522e6c53d8b391e4e2e0a084c10919f1130e2618d1a8c2315d430847e780e64612317c62f108d0d4e1a98cdf19b918be31782030fcd18460ed87de857f441415f40cd819a18425e0d1370a4e3352348d02b09b1001600284d689b3135c26c806f05cd130e348820509851a466c386911b2d2b2654885a4928313a44a04ab3805a007407d4a718aee3da2396c72d1ff9289601a80330005282e6b68cd31ae5276e05881ac938f3fe461485d2914326ac53e8a1704b22e1235fd1b10706113a313c5b5190904b657283f907da0fcc0da88a112fa23a455280e715920f8c5598bc10d7e1adc31386d9025a38ec8a983c3059a353a4d7c0e708c63d62377c6ef0b4521761af83458696191c42e42a38efe165c21a82a313fa0e041a283cf005a05424b4c597054506be3bf84390a5206bc05249558afa15fc55848cd8b2e174a442c8cd1259066e617819b110a0fac51289db1cfa1cac34387db138d22160cd8c2f13b6255450581a3214e16a20cdcc3d07ea308444285811872168c390872b0cd61a1c62f8e810336319c538419b8b02168c395868709d21f2c2c085a30e561a1c390866b12d2066c2c085a30e4e19344da8dc3094e26ba62ec36301ee3172633c2e10442372262fc5810b461cac34385b512d21f2c5384885984216042b988850b461c84395866b0d0e317c53c82e11b92142c110c2210609317e2768c558b02168c39081db0f8122165ac8581110920fe41f85d48987319c63684c318a90c568a6831498bb212c52ed1a914ba0efa61ecc2f187a276c45d85a90e561a1c13186f512a930f661785810b461cac3438c3d11d243e417088d2987b16042d1872b0d0e30bc61c90f905c242944b44c39987216042d18c2f11021c8c2b98c79096a2b8a61cc88116b241f2617c5b1185b138c83e49a3833a268a611c5b10b4930862c085b10889307e2b385d2981707b46984c099c2a4242416c82d01f530065538aa303e228ba222c4e30b49110e2228442909712341b1884a87b70f6c246884b90961c0a4d1c97f034a268a5f3cbe7211a4154562427b8ade09ea111c0bb04450a962be82a485df154c17748ff86fe23fa2f2c0b10bc928e62b48a3888a315cc22842b5856a3a0a3c9c5b10f2500ee11e803a8ac715d42b142ef8b6e0bba05bc0b72491001e0b9800686b713bc1ad4be792f222740d2899c97832a943d68ab2902f204c1a280a11eea205a5dcca6720f92e9e5d3907c947315bc51c900e88f3164c23c480f89da3ad223cc479101d2ed639586870e4e17ac1338c990ea909ee13d87fa862b0c5454d4bab886a397c8db4ba78b6a154c2ae85b112d2294c63d88d2974b13d47344b7d873610ac63f4b51805a0d121dacb5107692a167878f5d1ce9278e2bf858113f101068438040938b271454247e7998a32748fe8d0c8aaf16942ab85810afa44044f187e714252a462be8a9096b313b42718ad295d3098c8ff4adb89c62ee254ec4ed09c62cda548c57f0b0227ea502c0731409227e2b2889e94bb0e943a64a39886a3ae42e94a378af61702502c0e700051e9e13b87a69307033c91a489f8ad610d475d82a282270bdc08948938a460d0a069c0d301f5223e131920e910f15f4432c4e910c922162d288818b6a16c451c487b85ea14747e3487789de2a5a439c4e3128121be2d083fa909711cc425426f813e0234137486589c62f0242ec78308bd216e2d884e30dbd21662778a90847f3ebc11f4857913e06740d1892490ab1d3423983a8909711d43ee4841a1ea113a41bc091014206da3d0cad1154225e44728aaf15a628d465c8467041e1e8435d47f194ce2ac456d8a95154628dc3f88abc905b3854069477f8b2e0bdc3bf482b87261f9a413c4eb0dbd20862da889310ae419a40dc02f003a07823e3c5b50f8d01060208b7a902f40a41bf88138742409a407c7130ae12016046912690030a3c16247fd874215c23fdc7dd077d1f365ac8b7c882f1f343a143af875a0ebc1a28f29082d1d5e00e87568fe315fc23647dd81f21f723f5c5b50fa91f7e277885a8fbb03cc01847db84c63a22140c28122d51f662d785b117711f2e0d18e8a8f8f16c453c47c5819e0b123e1ce31231d1ee66b291ea863f0d0426a431b86360c7a3dac14520511c1e0ad87068f4f083c3d34717883e1c5a10ccfa904311ec60d1816980e605a23d5c1db21591b360a4839b0d991e9e198839b0292388420447a586623e9a363c6c708111b36366813283770bcc0dd85ce8f471b8c37c8f8c8f3f06747f8479d8b2611e42b8479b81ee48323cbc26706111e56896835e8f1f) (ReplayFast.packedGroup 6 0x2e745c2807319bd205e26d84d50a4a3812409c8171f7e204a3d8c1b515f1198e4d78d35036a358c07191e70772198c3d8494f8b2e0b0c91a85d28cc726bc3318d38927b253c170895e8abb480439842f18b6616d42ae8c9d14820bc4525489389b2224c26d44e191f624f4270890487570eac6044cc39d3a176414c4c5f928a317c49e4a05940a23b2649c3a7087a40d48138f750316263c79f42718112025413881148ac732944fa8b29164a2d0459d8a57192641dc13b86730ac5324e4fa8b45200e295a63acab70f5a2aa2244c4891f12118c5e146c7836a26044ef86c715312d465088991134a42244cc4af98f6223b2363cab71a3a01cc6494169999206d40a38a1102d10f3e2da90a086170c2c1d7d1b7086a1e0c1d783cf08262d447944003940a06740018c7516522bc452b90770662052403986c688db329400189591366262c4d5899112da26642c5846c8007039c00180731985051e4ac899112da051c4d249e79606291c4f3814715f135ae4c089df15322adc51e8ac10f4e2b926b4c45d1cbd18ee0ce863a940b260454c8a0515511ec647d88a50f6224aa69ccd39128933960da8ce48cc715d42ec87d5033a198c31dc959132218ec4b64b1997962c645138b7513722e4c3d38a8c9acf159c80747a595ca2a6455b8d1d159a1e945604d638b6a16c454443b995ce2b5c1dc8ade86a728441a94d619bc637dc2e84d5d9256229466790a0917f2e745d48b3321ee218a184c20f0611209646b8945117e23b49048942822b025404b87bd0f022094441888b0a5e04524d7c9af15ad2a165428f0f086e028476f4d399a722a326acc98111da28f45608aa91e4e2b326a9ca7505c2283a34ac1b50aea2d945f389350d2a285a6a2ca8d128a2b9c69cca2716ea051c5d64d338426384c04f80a30a4a34ca697d2051a5e1762699c2410bad34be5088cce9a0f0a6416c4ce593022a6468e8168935f34e45ce4259853209624bec98111da2b7c54c89af1551175600e856512fa148c6f684d703821752291c01d0036149429182130686136a670c155031606342e9483f907e10520e0ce1304aa0be401781c0999f235c17088be996b13bc2748b18988b3bfc2e7499f933e333c622812719c925861b3804500f20d7c048908292a325444b08cb512e5262627484ef1311329e27788f991f2071446d44d38142134a4bec5c71e9613524bbc95d12ea25f44b8897312f211b44bb4c319862041a18fc4ed1a650b9e26c806d05ce0c7c0184c798a2a169c2a4856523323302633cca70fb9307e8c384811ed513f617380311f7e135427e84da976b3efc1af4b9b81fa34ba58fc7e3193a41f2527ca4f0b5129ee8898ece8cf7118c24a44878ae61b9436f855b0b6a16c43e3848714a6076433d805894c316a42b98b09149f1c8c38c85b30b6a326c5da8a308f3f3d4c3bf843512d20bd47a189fc86431e7c1904751880643441ca8b1e844315cc3a88a4f15aa298467085a30e561c8c34384ed044231e450a4221996a0b841104a4f99c216923a8c5b707ea0c843a8879e9353066c527860f14ca26a2530c4ed14c126a653d8ce10b461694390872b15aa19ac3ea868718ce26a253dc5a920fa1c843ea8a6094cb16cc2da896323ea2992527c19b1522293c2b985a30e421cac33586c90d0e29ec36f8ad50faa270c5308c6712a6280c62c89f894f719ac0cd85730dbe2b543ea8a61135217be78385ef1b9129862748a7a949f168c39586871c1a258e2da85b3193628c44b186ff14c1270e2748b9a86b728cc1ad8a2c935313a450a41bb8a2a165475281ba8cdf16d42ab45a78a2a06ea190c3211612351451a89c314f616041338e811d2a16cc0ca91b714c50c860cd83210cde233c4e18a4f12ce298c2c085a68cdf16d483e8c2109d219bc4d4479f9612307c2da85530aba37d42d186870e421adc683879f1aa5341e52a8d07076d1e7e3cf81ef12be31ec4624c1f9e8a3572375c9e511f218ec57b4321886a1bac1908c1e8ea335643378d610b6a15742d18a551a0e1d426b0cd591abb19bc2d24d5983363d146fa85b30b6a154c2ae86871aa635643cfc8c70f3e25826acce0d12c631ec4654d5392ba230c63d8a2e9a8b16d483e4ce18afa160450985530afa16047a28a1a82c706740b14ad589d213b456a4a11834a06744d249c1942227046704d39926a285c53e814716c917be10681450bdd337666e8d1d034a269269ad09f1b3934ce2778b0c9a5f0b9c3fe4d1d91da33744c043b99bb22b92178c31d07720bc2315c04506cd0d4e7f882670c55094e5a28a5713ea401c554409986a6026409382529a372eec9028ad685b32a344dc8a27128a2d1c16c8b929a1b24d459d8b8514fa26ac8e58ad69a0f25ac52a80e711a933364a2920511d92dc666688a48bdb1c6c2f68b7099ff177408f818308bd33f62308cbe98af315c22f4cf5841e29f2634cc69148d336e49e84fb129131a654c89e7200e2c525b8cf1917852b3e5a2820f14ad11f666d8b7117750ffe23e83ff18d1284653b8acf05c22842675c08f012214ca673c5af1cd92ce62768b3899c72ccc5a3838715e1337e0a48da097072d1c27a8b4a96e313942758b18967313bc577482b968a2c544158b7093532e0c59c85a7135124062ba8577120133760cf819d1599336e27384e51615334e0478078999b))))) (q (q (q (ReplayFast.packedGroup 6 0x107c77046338c662a22330c4b500bd18ce3198a228c772a24319cb8f0cda2f0a316ca83139629ac5238a8903da0cc40398d730eea32c22f1c2630ac517560ed86768af30994573451b87ea000a02fc05f0975096628d8b9304b243ac5d6451b8a3613a4026451b84d213a428d8563931a25b44ac857723c9146e2748ca5055615dc450871b0bb20584646432183b2066c5488471102e0cbc2d187210e561b24343832112c616942748ab51596371c55f43219522168c39586870e4e1934190816382c61f2c269ca9721f10c8654885a30e561a1c4b1831589d21692026cca515822aa44c08ab7147a2b3418a8577009904762d187210e561b2434389630b4a13a4277811c80bf0a3402f42e983da01cc65642ab965227d45a0866d14ad058e4ab8dc31361017e00180df00be12342b2847306be0d2c32384d280bf0fd406f819b21ae299c6b58b1907de34bc2bb85b9198619cc66f801309e64442009d0751751000e02f800305a20a5400981631ea20fea152c3750d21058e21a84b506ea117c5d58f291acd004e25d82d1052a017c0098a5d07f5024e19f88748027017c00184350026333c8db401385a20a5402f8003090a10d42388f6f0ae215e404984f107d246dc0ca909b201e05140098a05038a058a009c1950026168c3908633054a0c8447c82ab112a0ba445142ab82ca41f41ac8c04854b168c39082ab1312146c4bf895713620a944b5451b84ca31f2155c6330556146c55389f314aa0a9459f451b8ae60ba442c850b145d024e41f8cd480bf01ac03480890126017c0d882d1185620bc3ac45178cf22d12236cb5d14ea2dfc5d489a50d9a2c0a1dacaff16aa2e645bd8a6d076a2672042c26501090ed60a4839b1bad04765808afb1b8e2bda001c2d1052a000c1fd82d1235204741108a5d06ea055c236835f076a146c1a5446d833606d484d8d6b198a20bc0a342218a2a08841dac3671cd61522110c5a718f21594316411d94ba12ea001c2d1052a000c40d91a9023a060625a8220823b000c1688295103646a40168157023a007401783ff09fa21d419784b52136060413682d1194a28146398cb506af099c5fc863a830315e484d82d10b52004c39086c9030235742d2832108be20bc20e889921a2225a190c1950a22117465384f10f1906062d4872b0d0e1c7c33087210d6e15e41688c2b032a06041908c9b0dd60ed41ab85a486430ba451883150b4a31ec4c4418183023a2c553418185d2216451885a480070b4414a818107d2088425a885d0336158c65d909b000611b44db4221833634bc86b85770e010606168829507d20604238847f03c2011c110836718f108862f18367064106061f482d1052a08840c081e106ea011c1d8857106ce17520c0c2d1052a0fa428b81810e99145e66085171c09060643a832f03b20b4467f81810722159c6b48c2b08be357420e887d120a0964476857709d218ea43eca910b461c8439386c90c9a100c48d88b31b8623820c0ccff01c205540c08a20844307240ee8cc10442178a403cbbb126a2b5c133899e88630a542b881d919f9062e7878431031621f2173c51f05cd1e5e4d58bbb15f22e7456b8a7d142e068c3cb41af900e06ba63ac59317561c066b187370d7a31d46b1863b18e50fae54483eb128626dc3808b8e9993332447d49e79532279c47d4d9f87423d4407e847b0fb9270e27689c29b3b2f9c4728abb12f228d48dd8aa09b1b13a48884d75834625aa6aec5b30b6a232a26fd03309be41620b1c9b9128a2dd45a380e702c6389465c4d2f94ae27d45548b47159e481a64eca8d05320a9c5e541138b2e044a2aecf5508a2358c52b89f515522b3c2ae45638ac62aa2520cca508a22b5c53e8bb31676285c5208bb72172162c13b8ee696a7327456b4b2590ba0d9c28a89919e261522450cca50e32264439b484d970a2d94450841f173919de652871b0b721ba433986769087213402b884293231ae43678d2f164a26343d68990964b2c943fc87ad16a52c965928b2918b22cca697ca570f5a297a33bc6771a5e451c56b467793722a3414c8a270cee2e4a697ccdf1a5e20544d548a195ae32744504d2f99be205453e8a171e4a2e1262fc451194a34346fd8c5f102a2a0c56f89b31682472c5c44c7395ce26e44a2819d18e5341e2288c29194a30bc686801f175f2ebc38c4c759aea31d235ac56d0919147657289b715122e3c5a291cb128510de6b086b51889061673a8f0f086e147417c818508bd333e3c18d8c8bc730a42288ca51a0e343431d89df15be28f4554914d1aea31d42c584630bc518ee66192050e62333c330863a934735746618d2f13453636288852f0f19362600d80789aeb260447680e715512a5e5398acb05c22832375ca970dd629122f6c5750bd935b62ba8eaa96d7418c5df42f18ab60bc2415d0e51ac61cc44158e7118d238bc1294a1d9dba123403586ca8f4f2a0c4d98b6b171228743d38b10988b145462282f29a7328d453681a312cd34d65b58b41037a2c4267acb650f5a2cea66fca8313662e247928a1c993b29f41708a168a9f2c1c5858bb714fa26ac5c28af902920cc42a74c0995ae2edc53e920b142d2be667a8bb69483290450b4a4b96162edc53e89ab142e2e143d38b6494832edc8038a7c8cf32d042338678946316cc2da8a3092bf2c2c53e89ab142e) (q (ReplayFast.packedGroup 6 0xc09b8621097504de00182870d6a000a042c19b010a070208ec4510e6e1c6c35e86e919ea205469a410f94ce168c39086b70b4a03565c6858d1685021665a808480b316d42d8805914a5000e06a84890006038c08e8169021e114409b82f106420a940eb8220854b05a4087800301c6122406a811d026e0bc41908451054a08861108c088643114456b8a3d155216d432242a59eae1454228814701ea03c415284d9041a10dc36085cb04c60c845a98c031bd50c8613181db17e6376a178c19b03ae066c42c851515220bc42ab866f181a2fdc603849100b22942178cb390b461c8435b87ad09da13bc57941378976043e0b4811d01aa122400184b501c60bc409b810f21ae07bc56f8ae700bf017c57241ef9a5e19e42bb8758826f038c1788cb503de2adc51e8aa90aee04dc3d641ef81c60bc465a91e7028e03d407882f103de40f450e41ef84da07ba178c19b021e2a4417883210b4a16d402c8a2e864309b42d2826317f50bc654884e910ee060627485a30e561a1c74590f909a613bc0c04169823a0354244800301ee40240da8169096a0bc434a89af09da051c0eb82930442076c68e8d24828f06d480480e323ce279c3d886c7028e28440398ca885e3000c24480d5023a05a425a80f701f2066c54885150d820a9420e854904be0bc419085a50b6a2fcc0ed8a3486432a442d187210e561b94343830d17ce410442b42f185e213b45628be719222aba178c5a30e561a1c18684ed17cd06060d1893c82d312ec13680fd01e603dc0b4819b1ac6435c6a28181230e1d34425418181c6479c67289a304ce2fe20b4c0fd18ce077406f411d81aa04740b4818102c507060cd8a2315ca18ec4db4181896a04720b4c11d01aa122400180f702d20a4c1b38f130a923ffc627416981c6479c0e0819b1ad643940b487b0823b035400180e30302047422882f1135230a445042f188a22c241788ac9114104760c080d50006038c19080f1023a0fac0cd90d706ad0fae8fc83ff075f1d3406f411d8302035400180e3023a32d41abc8a1009a15dc155411d81aa066c5488471023a0d1e06f819a823b205c197811c8643060406a83fa830312ec00181810526212a0c0c003091203dc28d835681ab000c190818107d20fd421a80d5075e0c2a0c0c18109750c861fa818100060fa455984bb164a12240c083e9000614d425d80e323ce31e4190418187ea0602155c2ab1319060600183470526212c06f8181086a03541d7c62b01f50d1e244800301c6479c2ae83af06160c860cd8cc91ad60d1c1f582630bc640fc8ce8321041e18b44b6432199660c846c545e39b2632dc190c33106410ebe1d7835784da066c6b190e51ad60d5c58c455d8006146e14980de89130a3c00141638ca6058a220ca8312da291c3b68a3c879f2e744d581a315ad024e0ed809309110c864cc807315f904ce37e813281274104817408596321e9c02fc26509e61504385870d0df61bcc0f891331395000e001805f052a146c04283ef08a212ec049819b04b3358c2ae8c090c8a08860cd8f550bc5058e228819b0c65024e1ba851504421b0422081210f1e050a042c4b50a36017c14a81d90006058c62e832104b2024c042835b951a289c5a382770aee3272042c35b15be28f40428ae486b7435c13682690ac62fe43ac43218336024c190416380be146c1368295207a0764001909b07de058c1ad81ef83de0f3c4dc435b8e0226020f7c26d04d232d41e7856282c707640cd8875065e2a4413681ef06b616946fa85b50d0e193c0b18a3a86b7168c2d287210b6a1a94326835b12b919361348bfa83df2a4427485a30e4e1cac326868702c621da02fc00300be0fd4330878d03de075c0cd8f551ac60fbc228855d181219142f1c5e30cf119164ef8adf156e28f413b858b08c642c482045e384c6178c0d191ff19122a0a0f7c78d00060fbc22881ef033630240ed882a8bc729d43758ba883df000c02f83f50cc21e341f7883f109a216414686c1083a094428a87750c5e07bc7ab85e3130107be28a8a910b461c8442e854904be07bc1068cc10aca0bcc1278c4483df168c39486dd08b225440f7864512e907be2d1872b0d0e0c1449e81ef1a7247244a9485d933a1fac4b247758eea152242cc1fb226e074c6604423a36a068c20e8423060d213628a878f8f1e38642a4483f8a2a3c1426a8565086d1e3625a86608e2f260433cc2630cf1198625d800307ea19840cd8d6321ae0fbc69785770dbe1bc43c687590e2d1e360cd89df15be2b9c8998ae48eb3066c6b190d719863af40d18d531f091c5e75485628e032aa451e8a9915ce15dc13285b50fbd0f3e65a82e9168e0a645468bad0aee0f3a174ccb504d20ba40d18d13061a338c1c3867f0aee142c52342e9941e2e8c1748b028cc30a3406f405f8006017c330851b0ca6066c1f784510c6721342ae90b90c662b044c089df15be2adc51e8acd0b16118c38b4633833618ca375cba30b7a2e72329c5150a92465472784490ca6093c78e46cd8382066c5338f551ad6257c2ba846d04c616e433c86870f95070628a85a70aca330426a81c10ca60dfc7a58449005e027c109469188ca076c131855f07a2291a319c2630c6619e64b68959240626da319c26314ce0aac2bb863309c619e48ff8b7f0cdb283c3368ba28cf329ac52f8a750cef) (ReplayFast.packedGroup 6 0x14746fd909685f3000c1df83fb04f2165c2b8889f0096094c2d38e1505aa0be428787d70ee90be60018279077e0fec2cb85710096227c12985a71c2a0b5416f8a6719c20be42e7854908ba097c110c3091a1a088428e43098bd22554317897685f30efc001859704f20fec0258571113e094c16f85a7160e118427885cd08be06541788d0d211e1474502851710c61a444c542f1960e3eac3d089552165094e2288b0914c231cc6528d0d18be25f427086df04ca094c33f86f485d3023487642d980063ddc1578fc685ab165c1648e9b0ba50b4e250916e854f45bc14cd18b0ba1012e00182790b2e15c423a846f06ee012c1df83fa8097000c13c85970ae211c4237804b096a1e7a025c00304f2165c2b8847308e201b424587031eee12d41a2835f00960a62152c0970a5d0a66589826d14ce17442e786a308ba41f4639851d04ca282c4cf8c51123e0cc447d404b86be12d4245877f0b2e13c414c80190096046c28787d705910a662388b1314ce11bc03f907d18e6281428b82898aee4442141c549097501b603681a78006165c6b0417b82f61034424406d8006095403683a107f61dfc4b4843509a227f2036c00304aa01b42cb8d33005600bc1d880030b2e069c13bc4bb07d2194a036c06d0006165c12e81c9090a34ca12ec56b091909562cb914f232e14947e3425383b626aa127d1290f822b9433f90f884570f3c56b8b6504c633a20fdc0c30ec107be28a85488317098c2bc4185845644f487c41478aee338c5fe40f581e203d401841338f463ff208cc8371be103ae6fc8f22812704cc049408588a2439407580850506046209dc6fb0dbe15dc2a68b45159e131a075cb9d177603ac585413789de13a4522408585062ea202fc2631041000e00183e500063b6402f84af054a017c00185950316066c0a38185036a021409d819b05a2338421b81370e2d04ee1688a3d11ae25b409d81a301ce07ec29a8cd08317017c0018595188a103c28a824f0a91060651e896d214229d209bc1b5026e344469e8bed02920b4c16a82a7171d04ee51e8a83139625b40d18c0a82332d1458a857701d70e1c87f40e58b2a0e9c21e8ec70ba60974297838122a9017e001805f01d60464072819b1ac6137c14c89b915ce2eec2ba90a1175a0f5414c818b07c20b62075c05f000603ac08c80e51ac6137c09d8ae505062b5a09dc0eb0232000c02f80e509be358c09d825507ae114412985c90506285a09dc0031e1e0f5416f845124090466255805e81d7017c001819b01cb11dc28f87b92115017e00180e5150a066c02f8a27151a2b9c75e8bcb04c60c2202fc0e50336435c075805f15bd03ae00180e5150a066c1eb81ee81cb0a2408c80e505322f145138a8d15ce3af478f40e58232000c2748181069a183c652813b147a2b7c4ef8981103e208c56082770b160a945548577072a1fe438c8de501d6039435c846b203904ee144811900060604307826509d20a9409d85628303046414484e904da060451e8adf159a277c54c85b503da09941c388710aea2fd45e08ad683030a2408c8269000613a4152856304da165409d83a71b320ba41bd84ba827702140a38ca5034615dc66141198512000c2b9813b0302183c64d811905e21c6208cc0030302183c144813b054a046456e8ad5154e277455f897f14763ecc0a482770e4219ac36482dd1e8208341978ef682330be450d8957141a15f408c42f98b02168c395868709a643e474582e11ae90606144813b0ae6060417886810e3216d45398a3b0f9625aa178c5730e463ecc5d08a8113622ba456e4181851204ec178818110ed0bc627789e4830316040c0413b8512000c2ca82f1074e10f430782ab0b6a04ec5168ddf146504ee136864d05a204ec1e942f185122994155c4e920f90a961eb800285130f74001425592da29d45468a7d147a068c2ef42538b92288a0e0ca57148e218c53e41698ae61c3a001c003095e095400181690382094c1ad90d71ac634bc0f782650aee26044ef8a3d156e2b942dc8277041e0e4c32f867305ba08bc0af8626834f11dc28f81a6838307040cd4287a0fa37d4343896282d3095400183f502d109666b18265240a0962142ca8d13722f2c5738b93041e05241318d1684b3260451e8ae504b22b020b4c1690336435c697857718e9095612a84af00050a0e232827b83b632fa12ac3e904a609541f7826d05a206d46a2882504ca337469f4259841e052468b42558336094e00181c18a3e164c23b81a78f7212920b4c17b0876147c88f82f904aa47b20b1d1b316822d1c2798516802746cc5728b45162a2ea45e5801314e1051e1558aa8810b021453a413783463472042cacd16fe19b44d24003826e000c2b7808502d2066c0a38163230e45dc13d825882c7000c09b808502d2051c0e081630512069a0e0c19b0ade0ee40e0918722ee09ec0f741c183361e5c2ba8f550ba9051e0b4819b010a04dc001856904fa28e4141828906ce35a40d3807114820c8462b851d08ca0cb2042c137000615a40e0816903362c1c0428253191e051c12cc45104b1051e0cd827d0ade106462d828501ee051a129c085038204dc3664085838205a40cd8d63026e2c1c3cb80850aea17b43988e7118d20c741298f5107de198a0e0c137000628e40b4819b149635ac0e082630443076c2af844082d3))) (q (q (ReplayFast.packedGroup 6 0x5c0229189025a06d43978597038a0f242e74093896a007a036c0030056007c017859704f21bb426082f30a2a3a9416f8e750126037c0f7825f00d90396276827a80db114403685e91462367404cc4ed20f9024e13c8fb108fe1f7200fc02f0526024c01580e5005e024c035802b07ba038c533809921ae30bc28e801f04ca13cc2a0813b0e1502661438887021d024e001802f005609e406f83d707ba024c7b587351925024e0d38847050e051a03fc7af0f6615f4222406d9a1a35646529210805f00ac0018ed90132392c43d872f0b2e09e4017806d1eda0d7a036c4c103de029405f8366805f01ac0a9802b00063b6404c827903760eac16a82df07ba299c5838451005e343428e818100fe22fc03680931581054e25a8099813207640358003005609e40a9816307ba069c7b5860f039a307a0d3c847163e341a0b1c09902a60dd40ec806b000600ac13c81631ed610f416a8ec705ee263c0a8841a82c72c2458f83dd1a0d054e04c80030056165c13c828d05820b1417a83cd022e45cc2e7885508e20a9204cc0990975051e0ed8d0c825b0f7401540998056000c76c8f7704f204b4246856b013211d41b186cb00ee054c17a82b108863df2096c00300563b640358279091a02642388475000600ac1ee8ed91626069c2cb8ce104da09e40a98bb905be30bc0968265028d02662cb8671022e055417b82c880d70f5c015c00300d621ec01580990a6a058c25781f882c7058c04cc00300d621ec015859704f203cc04c828f176a1cec4a782f705720fa40e08fb71b3e0d5a0e0c00304f2165c14783bd0559026601580f901e6000c035859704f2026440981fb1f6e199c3ab82f7038207d46fe83e9089107ee01580030b2e01ac43d81c103f20ef471e41c58a8e07ea0e0c00304f2165c01580f3051e463a04cc0f901e62e6c2d3406b80560a4c03583fb038207140018099093a25a204cc02b00061dfc7ba809904f2165c03581c504323f8c86981c11c222acc6f984a1223e0b7c08a4219956611dc39a907082c70fec001816300550456228826d149e04b204cc06b07f6000c13c81c5022a35948f5802b00d6026208ac003038a00ac03585350b2e09e408a91eb07f6026655982a31be611bc04c41158426384c08a41c5800600ac035853506ee0706001802b00d60fec0b1c59704f21dfc04e8800822b0454164412d84b20a1208ac09f0139030e8fc83ae80d7000c01580f901e6165c13c83bd0ae20fa4061847708f611bc23c821900d201bc1b080fd00d6096a061c4bb00060fa40da82790b2e00ac1de857101f203cc23886cb043201bc07e83630f160a1c138407b804a00a41d8406d88a21b7c33f86d921f20b7c466841d236a321c452404b82c62d12015c06d009615ac03d80c307f60e8425791e9095600ac0ec80030b2e09e408a82df05ee026c869826d036a08841278806822b0e947e3849d05a9030e03d80030efe00ac0ec804b0ad601b4061881b06ea04541f483b1026225a47a98435236e0b7c4fe8195065e146427881c11ac6114468d872d1796071409641c19f562204869907c822b00ac0618375103601ec025806d00060fa41d891eb0545030e255807b809607041fd83a507420e8c015806d0006045412180c300f5090e001806d009615ac01581c107f60e942cb827909ae14941984115836a297425a806f0fca467c1b1878b23f241f408a41c1838200ac001859704f20dd41218f531c82094a121c02b0382012c1ba881b07d20ec20e0c04b0056000c2cb856b0efe026c0ee828d0ad609e43e1824303f100ae0018597009607041fd83a119c201b42b5802b23d2097413c84af04b61e5416c8f6084b7434c13681b50442153c65d87a5050a15d41a94221a1a60a1a0e0c02b0872000c294877f00da012c2b591e904ba0fa425780990642096c1af409985460c22015c04b04ba01b401583fb018602620a9cfc722de0b52061c3a10ad6000c2cb827904ee1e541af88ff0b9d0266025802b07f60e941d083a3000609742b5806d06f601ee1a48b070b2e00bc2a78cbb08da01fc04c88cd0b9e0b7c278807a81333a6c174807d013101fe5888b15153216f4523407b8aea299c0c0807f156e260456f8a9915ca01ec560407fa1422d42017ca67160e41f2015c04b04ba0be41dc800300da012c2cb856b0efe026c43d827924320974185815307d23304533839100560ec40178029003a01fa015c0030efe012c18581530b2e48642b5806d1982299c43d809b072209e40158025003201fe0fc80a500fe0b2416f80c304be3c8411040c3960e152406184f1032a0bc450285171a1a147443181c10b7a2c42178cb0705e23eac3d084630fe10ee6025825d09750dee26b85231125075e0eb865286b7000c2cb8e3d22de0b621abc2e9089209ac04b876a86633e84129c28d231d012e00182790b2e15c402582531c7a0b4c2e884992315012e00183bf07f61dfc02582790b2e15c417c84770a5221e421c832186be0d9c1a2874f236d0be6001877f0b2e09e41af836306ce12ec43d9219014a1d3c05f91b703de44b42a44253877e0fec025800304f2165c2b8889f0642000c2cb82f91bf20efc1fd82790ae2227c02580030b2e206c2408c7904a50be61df83fb000609e42cb8571113e012c17c832188ee12bc184c597160e299c2288a611a1a) (ReplayFast.packedGroup 6 0x43e276810e8233076c11841179cfa1cac34387da822b11dc3b3404d8b420132089c4ed1c8d0446275810f83b61f8a07bc20d22d103d62778afe81e31ff43ca40ef89c607da075c4e7195503562c28cca814702e4225409782ea185204ac0a30439024e0b58448810b09943ef407f84ca151203dc4f119e101de2b58ee2800b07cc002406d8a2a335202fc5531e8d00be25583470b42004c02f802f0919017e25a80df00be1684009848d0ad6159403b8e4700da391c43280171cfa1ca436e871f1ba61c8435b83dd00f601fc20e8dd5216a42040779079236a26d203fc40707a501ee5a180d5171a039c03d8f4923b6108464384bf20f101ee27189a080db017c06f84b500da01dc2d0801710ca2d0c03d841d01be12342b5847307f60d7c1b383450866117c20a85111b3501ee73e871f1ba642d48408b6f18ee26d203bc5a100262f345d3406d96262e9a035d1950a9100be23a84730596483415e80f101ea00bc6184069a3363a1a02fc05f01be12d41ed8e4680bf212c2d0801301be2c5c545907c809b0d1c026405980b216d42d2855504f5016662a89cc809b004c025c04b1c8e203c2bd85af198e39f439586871612066c02680591cfa1c8433591e1238208348d284ef1609016687c89ce809b13bc521404b809616d418f85a50aaa16044f489e112b60f4450c404b863e29fc51f89cd12de29241e885810ab61692013c4ef1c8d007e0ed8bbe802f21cc26e89408027007c1f28013095e000c00f8013002e009c02583750b2e09e4165887b1f420b1402682c105be31c402c845103b201a46b18f550e361ba402f9129102a2f0a02fcb9d079e29f402f8ad680d3076403487e30f8e41f2034c29d16b10166001801f059609e42cb801310f6012c7d082c5026a009c00b8c7106ea013401182c10226054470281d70d823c1484d81ef0c26097c02c8f570006007c165859704f220bc4d5896d0b6a10c202cc2df105e17a44bc89730d3225c2026c4350046117a025c0030b2e007c0098017241a09e4165804b01ee038c0138135027a0b141568faf072215ac660805906ce0d7c789832f24660a0c278804d1eaa358c11581db0e5a32145a2404d809a44ec54e4059960e01346b1811d190a076c59d404d80b241f2025c435027a117a00bc01f0026009c00b83f50006165c13c82cb10f6206c1ba811306ae173c28a80eb07de0ec200bc00304f2007c1658597241a012c00b402b8afe3202013c4b50025005e09a82c48027007c1f280270006007c16580690b2e004c0268017005606bc0ec806b1aca3b2424c849d008e47a42e78fc706ce434c20e82b9028606540368d63010a325a036c4870db21c8422c85a30aaa154c2bf8cbf16a901ae034800304f2007c1658113009a0dd40a885970026005c01581d905820bd403591eb00da15ac7b084f121a6114403b8d630276325c385911880ef434c24387210b4615542a9857f197e2d8c8888aae80db15c4776841522ee3de421f8077014900ae07b8f50802f013400b80030026007c24e82930596165c7e385cf0572050c22e8118802f005c013c2930099005e0268013000609e4015806d004e005c03d846f03c101b6009800304f2007c165859705820a04015894d14ce013417a8e0504da044c0aa806908a2206c86983b107ea1e742f380470b9e10c4398873706ce107417486471c3a1b7429081b7076a412441784c3130d01a62558012809b000c00f827900260af490680f701e212ac034804d03ea0b9c86980e30b2e126414f85710fda0e444218c850b4a15fc41c404d8006007c165920d04f20132035cdf702f60952034c01f0006483407b82cb00d2359413c80130956044c7ba8597093212748f4806d1f8d01a60018279003e0b2c009920d009b04d4854401380260f9400f4013802612ea025d20d01ee165c02582b90ba245bc2b08e3c80970b2c13c8319055a15848c540138026000c13c801f0596044c2cb804b1c8207747d081df063245bc04a80a30222175c3a686cb04820eb42b8404b8006007c009920d057a03c4246802f83a61b2c04a81f88027000c2cb8279003e0b2c16281350976000c02582790b2e007c1658281241a07740ef802f0f3e00ac16082f51c0a044c0a8848b053e025c3f683630a5e128c037826d002601a4417807e8097000c13c8597003e0b2c140920d005607740ef802f14ce09b416082f51c0a044c0a8848b0ae20fd41d88fbf06be2c4c02584f11772004e261801280972c4c533826d00d6012c0268289050901ae58985730b4a15fc2be895522222da2017d1f909f900ae1f7801f803e12bc01580031db601ac0178093003e043c6b291eb0229024e017806b0125043e00f84af0056000c76d802b003e00bc087806b01260456533845121a61c6c37482871a1a425c28e4093803e000c049802a821f11dc28f908a8127165c76c8ce11cea3c3c28f8de300db0b7c8698114805f12ac00fc02b0006165c00f802f00da07640e38fa11c8245bc04a809f10f63c3c79f843d02aa069c13c88550752045c757867080db000c017801f0056165c036887b03f214d471e8f77055e0f24466406d8976000c017801f0b2e01b429a82a680db09741ad402f803e00ac001859704f23ec41cf81d305a60a6200fc02f052600bc0358535156601b4001801f0056165c049882d0902)) (q (ReplayFast.packedGroup 6 0xc8c1c68e590715048605b8caf002300446c0400b995e314c6c080a717ee065400580ab0c021ab46bd80bd9cb617d434685f30bc200cc1b68359099e404c1c6808b09d2015a05bc007001b02f40558d7b017a34c405f8d7118a636046be836d00aa029c048808f00723cdc02e848f0be617ec2fb86890d66003429b853d1b0a3b942978d79097a05c49228d471ade13446bf400d9b02178426783c1017a34c405f8d7106da01540538fef071e35fc22982511a2a018c0b680b7001a30646bc8d8505f235ba055cd3105e6314a003c0071afa023404780911b02360c22a8d310e9e32bc00880ab1afe023404780911b021154698874f195e0184629804f018235c41b78227043e356c6b78d4b0436361425e823d0a7a00ec39e84290a1a1ac2055cd8108aa34c40608d71011a023c048874f195e0dbc1898d8106a2029c0478227043e356c6b7821b097a0cd434486a904ca0e32003cd831afa001c65780ab1a62030417840ab8156314a056c15919d902ae6c0836f014e002c356838b00230d646bd400b832a36040468e630bee396c091871d0256335c04e83c1099e35ea003cd7d00aa360c6c080bf017a35c469880071afe019c0058d85047a14f4051400b9afe0c4c05e8d31017e35c462980551b02360c2788d7b00720a241a786ad0d560044103868f0d3e08dc19181331a8d001e05e8d3102e602fc6b880551b020dbc053800707160e3c111834d0a6e36140568d6f183202ac731800a815b02b481b849b1f7d02ae1878d7a8017360405f8d71044636141b780a707160d344c7838f0a6e02f4698817318a6024404683270e220f041e1848f19da40dc6758d6f0b763974369842d07fa46441a18571005a165c0904007817a34c462980551b020dbc05386ad0d52398c1848007000202ac00581230e3a345419383c122090c2605f8d71047a08dc6c28d6f1a96313a000c04f0d5a1aa42fb800700020172178cd71011e087c1788c4e85f313443c392330bce3f2a17bc15d0c2e3452179c1230e3a04ac1e6898319ad0bc67028d6e85cf0f3467642d99a62314c38e812b1d82335a16bc2e10cd217ba076c59104f20b340768d8685a73544820422b84ca076c2af41d38b220b341f183f903a503863c185110c7a3b2c0704141828206d2112ca8305a626cc115867d1ba619fc32b822516220b6456f82e503b6098c27780731766142c117854b041a083c2e081e7178508ae3ed8ade844b0b640ec8adf05ca16d43ed81db0cfe19f45d9866b1ba6212c5a091c5044a138c16d82d7178605242ac8b890456170216ccadf05ca26cc3ed82630cfe195c3358c4d17861f9c58882d909da2ecc23882e70452083466a813109e22e2487181491e290b9e56f89b304c61f6c33f86570fce0b5458842d98cae1f9c588823305ab01c41b3424f833e093a03dc42120e601ec67342d380262f22162c2e503090b0e2d790be858322d4456838711790afe0cf845a857b30a467342b989d24462157ca2500b90ab62128c82854f04a48f942a580aa019c1b98e6684f7149c13d42a38962004a141c1c904263e4482f4041850601045b3429f8af6169207ac4ed01e90a762728bae812b3bdc04a8e048533037c23884b509561ccc04882c706c106de1c98583084a39a40db8e770e861d143a486b70d861b743d683c508b2010c39283250a7d08fe10788d682a31c8438f86c91ba60542002cfaf000a08fa144c36b069e1ce2143c61b0bc20f0c1bc9215202d0a1601c805d23e602c469b428380823252140c26504c623aa0c2c263030909ee711852d214509de0468f3084e3347c7ff8e228383159c0e0425f9afa0de46c1425d8fea220a12dc869111508e6673823884b3098c3ef41f3977e2dac3018a7c839b09e42c881d3039a09e40f940778aca01da12acddd1289094e2d7877921be14e4703424f8fa638ac2c6424389d221da120c5b30ced08e65e791791792119c3c9422b89e211c4612421d89d213ec10e422189d208766519118843316bc2d98b8683f7071c11f41f989c613a45714155838e05520fbc575104d07d63d68e2b21a9074e13c81d303e70a541ba918f1c823e8416181ef813e046a0f0c20d08c246320ebc45b08ae42ec4d341cd839a03cc1de8e3d231d074e29a81cd839a462c3e2918e839b0b0c1608239013907162da85b111a507062b5856f0f8506ee15f8414835f15d427281ae837316bc73741b7882e39a20d7c58909f6109467341a7874230f20c0cc99179d05ee2ba877682d70cbc26d4155a2de3eb42a44153867a00c202cc6f71f65000e0aa85a10006044c0a98058828f0fa40a34163883a252a0aac5550aa603920a9c5b7198d03be2bd84f501dd05468ed807b1de1051e19f83a107ae132482d818d1081050e6338f50809b1684017810f004e2a4c4c2804d15fe068c0098b0d1d0a290a09dc2df11990136013802f021e16840098b0d009a2a4c4c28e7d0e561a1c09d8aef0f36429447a413b804e00bc08785a100262c3402689851cfa1c8435b83dd15e61eb463b80e3241a23d209ac2eb037239f2013c02f021e168400984ef004e391c5b3857f025a1692013c02709de043c01785a10026391c02f89ad026a098c1f086f5126d04d6723805f0f962e7a096c5af187104768f08a34804f00bc08785a10026009c56c405f8ae619fc340805f0dbd) (ReplayFast.packedGroup 6 0x99c27485b5059a09b45fc92050dbe0b7c172870b166a3f1c2788540802316d400884b3095a2cac596801988c60392008cb330026045c59a400d8b62138c008800d149a12cc2568b2b0b7a2cb2006ca4d10762cc400c800d16650066133820f09c616c42b981690e6216e46ed85a500be21c427b84f91ce21be432f85550ab23fc4265822f05ba00f42fe401196660a7c0098b34801b2cc4133820f097a09b4076400ba2f60b22003ca2b1a9900060038d7d000235fc0088cd7001636046298035016a00ea003c3c1001a34c400c8011000e008c09c802501b6036407040198022335c6298ced018e00046bf8d7d06e60034698800b1af601d400c8d83078211746c0800d1a62061c0008d7f06e6002c8f980b50be617ec79b86890d66351c1998fef09e60ff48908d848033010c77d86970d3637fc2fd8081021500366bd80011afe00346c0845500160062006cd831afa00046bf801119ae00cc00683c1079a085c02e8cec806735ec0008d7f0016114c6c08019806e314a006cd7b000235fc6be831306e6002c6c080b9069e314c8f98f370be617ec2fb848f0bc21a243598333066a181c1fe853709e6111c6c285c70706024c01940018022335c0068d31000232bc0b08038800335f40068d311b02004466b8d7b001600fc68a8063019205b40ad8049000200640378007046a02940c98d79049209146c284d11b120852024c36d00aa02e4021861e807f00fc000c0491b020db40068d3101720d346c18455071600046294019809236041b6800d1a6202e41a6801119ae002c1bf83391b0600640b9845503560e2c0ad86a91a2a0a1c056405d9c0227c200ccd7b001618fc2fb8088801b36046be800b1af6314c8f985fb0d6617cc2f085f7016a013c041807d195e001c125800d19da008c09c805d0306047c00c8d1500c6022c0bc81771b0635e41bf82a905ea3e7a045c36d00de001c7338235014a0e046c284ff047a181c6b8834d04e900361b68083001a002c6bd8c5323e617cc30d85f7016a013c00390171b06117412882a91a2a08d403181751ccd00360088cd7018a031c00640839af6002c04185f3011347cc6294083878205646bd407d80fa01c462980a918a60f046bd801119ae002c6be82af0be6178430d8efb0106097c08582e680fb004466b807d1a2a057c01c407d80ba33b40a78d830022335c0638d7b001636046be836d00eb405c1e186230d363bea02ec0d700450126003807c807f104471c403b9d86017201ccd811af6002c7498c52806f47cc7538288802335f46c08c5306da35ec01b845300160042000c1730172002c35686af000217dc3208e5b1e02276c65782611ab639ac6b84011a3e617ec3598010806f00dc6be401180221ce201bc039027a34c46c08c530172002c0038bf71af647cc2fa85fb0bfe1acc05e8036807336040da8c53007234c2008c007069a004201ccd7b000e00dc00591f30bf61acc2fa85ff01722fdc05e8d7c806f395c657403386260a9465e8c1d066a08d427f83fd097a361422691ce80230d6424b8cae801736040058d310246001c0d8800b1a62060c676801118a6049c7288cd6802335ec008812300163c6c6984011995e35c4019868f1ae232bc008803386b21a8435682270e7a087c6ad8d851ade07246a58257042a35fc25e8310802335c46298359007e01847318c4f0022335c02480331afa335c091808b076603ea019ccd7009e033c0688ced1a2a05d401d8d7d061e0db4194808b099e0c8c2c4867b18361bc2008c00b1a62049c6768d7d061e133c19183c109060dd4011400d804633b2005cc530256335c005809f000e0a4c1358c4e801704ac66b8123032a1c7400580cf02362f54067800707ae03ec0248ef9189d002e13c800b195e0654055812b19ae1c740919193201234541e0825f02ba35f46bd830f064e1a4c2ff80af1b01002e2b68569032a04ac66b871d0246011413c900907ae034a003c08d000e0224008800b195e314c05f8d71001a360c0448d311b02029c01b80331add00de027817308aa0dbc03282371cba028c3208269035900ce003808f016d0046091827905b1002e0068d83011234c46c0845506de029c008838b0d5617fc00580750066314a005c03719ae02246988039011a057400540379b0200346c180891a6211541b780a702c200dc6bd4089800e0244046808f0e9e030465781cb1ae100e600680070ade105413b8006806f0d6430280ae801b001c6c080a702420224698821b1af6314c04d8285007217cc2fa85f90c5217fc32080dd1a2a00340578861035632bc22980bf05d235c41fe8303029a35e406581d4801b00dc0068cae81bb35ec044809b18a60a142f98689000e360404680dd05fa412c09940379af6022404d8c53050a17cc3448d31000e3604046815d006e34546bf80dd05fa0ff4199421b82e205bc6bc81d5856a33b201bc161006d026e0448121000e15b42b4808d0246026c38e41cb844e087c6ad8d6f0396084a044c08d011e02443a78caf01121d4c178413387fa04ca090cd81078235ec0908c5323e617cc0acc5e1099e35f2099c3331afd04861e681231da21c7205bc1d5042500de17b8cd6801700dc68a4007816e32bc6be800718a6002c0908d7b1a6236041b6841d014e2fdc18781331cb6048c7684133806617d42fd868d0d66)))) (q (q (q (ReplayFast.packedGroup 6 0x2342018c0cf119e00c425a88d4806300c446284e7018e1c8446b8013109e2362063c01311b239f446b40318026236446b8031018e234a018c0cf119e11c446b8765005e07741d483ff03be00c4454804920de23440fd81ed05a20002067c01311b2044c46b40cb87da231a063c4e30af6308a062c26303b60b4a060d0411a0a0ae2041c4e3010502fe5fd8718817b15fc2d187290dba1c7c6e98f7b21be44342128bd30a12141c8a0845681730b340e640338b1200ca05bc0e7049d02062be8080815f16cc5be40ad89d23d7a055c26d1b1d02a633580f6814f0e1c43840a58a96438a051c5a30e421c9c32b85eb1b8a06a43aa409b8e261fea04cd0f9208619fa042ca33010a29d40098a77013229b472384e9096a29ca04cc08514ea004c0898a76812716bc3ea4085897212dc5368a7303b612c4537808506ba29da042ca7320d213941aa407f89f6438202ccbd105ca2b9a01dc3f30025005e01d801707da0fbc02c84ed00fd016600b83ed07d20fbc45283d7122624ac0098949084a16bc01d84b5126a15d402c407f896a24d202ccee111d900f62328d6c8077005c1f783ed07ae244c1f4892b0076109401e403b80b20e8400b83ef07da251401d89350aea0fa449583d700fe250c2df88fb04aa017c2138bdb01d501fe4a289350aea24ac489885b0e862e9401e4059802e0fbc1f68945007624d42728575114a0fa449583d71226247c12088ec80770fa41f783ed002e24ac1eb89130076247c20f85b3114a2514009844709d2099403f86c90dbe01647488bff17be056c13781b317e101fe48989490b0a1d0c08684ab19b5016620f85b30d921b7c7488bff1e2609bc0d98bdd02ba2fc201dc01707da0fa41f7892b128a0f5c489803b0dae374c0098949084a41ec028c4ab044900ee7a8801707da0fa41f7892b128a0f5c489803b21821e0400981dd01e6252401884252092461c47d403b802e0fb41f483ef07ae00ea01ec013129100ee4958013109609540eb401787de014401d88d50b6a0f5c488803d1146005c2d4907d0e423b3449986c90b7e316448e401787de014401d88d5114600f42da83d7122215fc3be85a30b4a1c843648c59123a00bc0ee8143002d014625a83ef00a20f5c485803d00b20fa447285a90e521b7444e8be7236a3dec7d5841d027624da02cc051007a0f5c1f7819b0b5212d438f87290e56242c45b88e5113a374c36e8687219e108c49b405180a20fbc0e2809880a300f42d487290dba0fb41f7805100b201340ec82ef002623f4275907c80b30fa41eb83ed07de0d7c19f801311de458c8da88a680a300f42d483d707de16ec028835f028e0cbc02c88c911be1cfc48340598e3e374c39086c91b8e232c2e188e080a300f42d483d707de16bc38f8dd30e4207dc47888db0b86231201ec3ef07d20f5c4848dd1007624a425a8923007a0d9c03888e30e42195c713403d87de0fa41f6803b125212d449188f309d6004c723892c80770fa41f683ef007a024c1f483ef007a016449383d71212374438f8dd30e421bec2bf87710ede16ec8a8803b21ce13d462083df122e0dbc20e823b01761324028832f0d523f341c5834d010901661f783e907da00f41eb807f1246139402c8e471109016602c8093802624b202cc05903b2420420e913907423dbc026407f87de0fa41f6803d07ae24246e887270bd612ac4928013125a13ec15c403d87da004c049803d07de24fc7d9872100fe24dc27285730a16236203fc03d07de024c49f8fb30e4e17ac3908657005e07641f784e900fe099411982d511f9024e25580930afe00f41f683ef002624dc27291c711b1024e01e83d707da0fbc0098914807b0fbc2bd80930b461c7c6e9809b007a028c5d2910d095624e2051c3d707de23c448784ab14f6243201ec09b0af6168c38f8dd301260fbc25580a308e2437c88684f111ee309401e891a814716ec1f483d707de23c4486814722c6420204dc09b09ca391a04dc57b0b461c7c6e987210d9216ec04983d707de23d448590df174a44342788931125e3ce40a3832f1231024e2738e46810b15cc1f483ef125a23cc491802f03b216bc042889a811f09e43fe408b84d2477a015d1d91d22107c1cd83850712025c0154089851a0702041c20f058902062c1858916f101f6239848c80eb0b94535406d89de1c6202fc8fb00e6229202ecaeb1762068c4de404984fa1d3435a403f8b0a10941c985af0aee426402b81b90e6e339c3a0817101721b141b8824924360f1a01ec57f22261a9a01dc4dd09ea403201cc1ed000100de0098bd0806b15f4377849480670c942348492804b31b41028d9680472024636401184d213943e086490cfe08240f18e78801b2a7c012800d13d6293417085b500462cac2ba801121790096008800d13d6293417085b5111e2cca011c00d13d6293417085b504c6008c2598b31240a4724182854b041a083c3408b2f0cca47ac6848852804700344f58a4d05c22cd42c390e3239213c4106820f19aa2cba008c4ed09d22cac598801109662cca008c4e9166213bc57684e3165e13b4595800d13d6160413189eb149a0b848e4830505ae083433e806d19aa374c59a84f1137d0036526800d107620f42da8011166213a41338023166615cc2d2805f1c8e483c6c688710afa3fc4171837123864742011c0111662) (ReplayFast.packedGroup 6 0x2d9c52c82e5155d00c65b281f31709004e2b980311cfa1c840098e4709c61f32018d0dd185a2dca009c4250842216c5a7400f80260fcc00983f9002616b400984b1001e02e4009858f07c6271c1388001186608140198cee801f023c05c80a7002600c41f680c50b1e0f8c4e38c3504e2000401f8097001e041401c81e901fe04040f283d916c22da41c483850c12399c731832b063636c2007c01300620fb404b82710002163c1f189c7186a019c3e489ff13f627e41c48385001e05f442281991f49003e0f58e731cce003c1cc8e63015e0c9c632406780260fb403380968183353c7908fd080cf040c00982710002163c01883e3138e30d40338a150fa2284c1c38389070a07ac34e868b01821eb435d80c70bd604a440482b88183049c0748c6518c60c9419140678026163c01883e3138e30d40608a1b00ce2772060c1db0726040c009827100020e241c282650182032c15c870b0e1a1adc325820b0f59032e1ec81db09da004c27882471c46399c16f86431f7a06144ec40c1800202bc40480c0812f004c138800100620f8c04b89f313da27bc13280c109e220242488e23025236447908d4e812f041401c8b20807f004c05c827100020fb401f80a7002602e41388001018a0f8c04b829b054207b44868393125e004c1f680ca812f00c405c808f116e22f445c82c111620e241c281eb012e41046ec86e31176387470690e8819700c461089010022076c2da817b12760994115822101ca376c0f08938818f1adc36c86bb0bd61ba40188013018e0ae48918458818f28548208a1a818b004c05c8271219200c41368d948173004c25b80b90025023e00980a7011e02e625883e3017102be1018127066d023e00982a304e2023c4ea8ac703da16b4000408f811e029e25b8012811f004c2d680130962004c04285b50062163c1f180b9138e0fb413d800d0aee00cc0478c4f03b200040f68a0d053a281a047c925174228240928b5680cf031464481ed034a22f201fc90303da22ba019c26d006312e4009402b884a16bc01580eb0056139c1c380330a06140422983c10b0a109401885bb011e111c1fe803f033e06840cb80670312113c607818d03220bb45f2809717c5019e1bf8c131822019c02a8313019900fe1e085bb08a6023c22383fd0056139c1c380330a0213ec2c2842500622fbc8af837f182600fc608408f80560e1c2128c14807f0c4c75f8cbc806710942c28e0a806314dc2dd84bd09ea339c60a86bf182d00ae0158033084a16142d780310aea1394065874119ce1b6417284f521aa00fc57283f111d100fe015803109ca15d406a84250b0a1d041728ce709ea16bc06586d921aa206401f8aa4806300ac0478031014e1b8456940a7884a161426e84f5174a339c3a585770d0e2a848e981a3237900c6015808f00660fb45db8ba50e921b7486a83ef126900ae018808f0056029c3708e0d015d029e25880a6815f2b442ba84e5015e2af2053c02b006200cc112808f0a6e10942c285bb014e031c3a18e290b862dac2ba84e5015e2b02063c0330b5e1b240658c591709029e2dd8f35028e13c422882bc8063023c015803309f644340d787430e9219ac35b86c90dba316486a8031014e031c00b8b3a818f38341f68b26814f44343a186b70cd606bc27d87490dba00c437d808f006607c459b83ed176d023e25b84ab090600cc11284fb221a1d0c3a4866b0d6e1b7401884ab0066089488687490dba43543a586871dde005c554402b814e00ac04780c70b8612c454a40c78b5e1d0c3a580cb0d0e3bbc54940a7805612ac3708a94811f00cc047802b00a1023e01988330b5e14dc585847d0aea032c06a86d921aa23ec01f808e80671094129402b89f644340d787430e8a1d2433586b70e461b7401590d5006200cc47d808f87de2bc2019c4fb035e44343a1866b0d6e1d2436e803107da12dc5774031884a0e4c0db83b70e0e1162015c5850b45004601585ab1186023c46784ed0aea029c46c826300220b0c4544011811e233c0ed803100560b34256827900222352018c02b11a200c425c88d48063031c04280a711b200ac0198425006100ce05388d909f6160c06380850b5e00ac3b1875f20f61d0c3a287470e921adc36186f30bd61b74180801707c6231c46485770f5a11641c98ff500660e740218e7708d61c5424a81c3053621fa065c5751d65029e0538085018f0fcc01540a78056032c2bb80cf11aa029c46984dd038a1c64373802b0442425c27988cf09522342053c02b018e033c46a802b0aea139425888d101a2034c6ae80a704d2230a069c0d3002e231a069c0cf11aa0e1c681831d119219d410840d1805612c446888c5003238346ae40cf897200aa063c4b7119d023e25b802a80630f8c464402b819e235400988d901ae034427d88d108ee03642cd8031118e00ac04788ca805700c401588c68063035c06788d50026236406884fb11a211dc27880d3119e031c39086c90d6e00c446481bd118a309479c88cb065e10ac78b402b91ae031c00988d901b20a5c06788d501a2140c39086c90062232401583e90109036646b80d30006233a06bc0d3119e031c39086e5019e235400988d911ae234c23280ef1ff9034e06788d50026236425588d109f6034606780c70e4e17ac46a87551185033e25a84af119e031c39086e52082)) (q (ReplayFast.packedGroup 6 0xfb40e940d780ea01440078081132612e44cb835d09622652006c00d1572238406b8aac8107003c0408083157618e41f18b4c80eb039456080e500a22e1400780810b5e01d4062405181ca003c04084b5096e2e4c02f8b290aee00fc02840e581ca12d42d4872b0d0e1c8400780810b5e1f54007808114c61f6c55d40e581ca29a400780810b521cac34387db157d039600780810af616bc18a40e198fe334c1b340df81ce2cea06ec0df01ba0a5c00180e1095e2b42070c0dd052e000c007811d15b1037e14b800301ba003c2c08ad90b5e2b542d240dd8b020a5c00185a30e561a1c131800f1d6a0c1206cc2e51d39035e07381f481ab0f5c55b83e9001e2b344c0805f15ae15d457585b509da1b7c36c90d507de004201dc1db007503162ba84ed217902ee11d80bb0189034e15c81a918dd03467098d652031033627480cc819f3c5c8688b22803f003c00f40a797ae05045ec407f83da0a34000400785a2019c00340359562029c5b084ed00fe2da4133800f16da076c2d780350cfe195c0fb823305aa2bd203fc4b900fd029e25b807f844a003c6bb80351e8e1a0201ac00f16da2ac43ed8a5a800b00d400284b1154500d601a80cf154100d600284ab154500160688aa7000a13ec053400581a2123c5538005154a300437d870b0571001600680d3155216440078aab01a200d4550848f154e11c400282b90e12374c7cc82df00fd034e2d487270bd6034415c8aa6806b029c0688aa7001a00d45548483091e074a03fc2cd1d4500d627d846309ca00d403f820121590036069800d1551034e05380d1154e034c87e8aa281a712ac550800d00062aa2006c00f07e600344e88aab07f2034a068c0d1155212d406a40d189662a840ed80d081a7034c46e40d1801e2aac2d780d11546118c2768cbe81ab2a8427680d10f562a8a068c4ad01a1034e1f18a9b191628ba068c0cf094e2a82067c10f155103362718a86819713bc2748b1a817b043c5cf402b805602f2063c02b1c1d03160158eb0817309942ce40af84f2077c0ee848b23f20df2056c7db01090266033810f17cd025e5b28fab155d024e00782fa81070fcc5bd408181062e5c25c808081070acc04181d9005e024a041c0830127043c5c34083810612d45ca408384ca12ac5c5813f1722028c5614081801e2b0c131826d172a0fcc5c08081059e2fec5fc899b09d2068c2ec4081801e2b0c1368b9507e62e042748263124206940da8be917d6446a02fc05f01fa0d8c3de91f910a220d412e8c9e80bf020407c80f300be1b2c1d1809281032974381405f87d2003c040805f07ae100202fc29307d2003c1eb8081083a104c04183410302441c25a833b196a0cbc1f78fe3044a141423384c50df2017c398408381e603e43a6884b1439020600784b50526037c4258fe321ca141400783d7044a0204041823881271d342464083802e048c02f4061874a0efa02fc3e9096a019c0da818b04da2fa2008c061126a017c482857711da0044007894905ca16bc25a8ccc80c323b4008800f12921f6c049867e80bf23b4008800f12921f6c33f805f0fd624d202fc05f11da004400789490f02212c0ec81df03ba0054041835f01e6025c4a1405f91da004400789490fb619fc13182e511f613bc030893500be142c04c854b041a08fc87181e7128501962bb85b880c3076c007894911f615d445288ed007716bc12c402b80563f04030800f0076033405640618cae00ec015806100ca00bc0ec9182815b195c01d806100ca460a031c4dd220500ee015806100ca00ec40e84e9001e20a41328e7d0e42195c11681d903b600bc408403b807612d4408403b89da00ac00788291cfa1c8432b80b8805702b401580c50ffd00ae056802b0ed2031c01d806300c2039c0b386350d7232e41f188028057031c056803b07ee202c1f38803001e20a43f085af0056207425684b307b2006440840ad818e018c03080ad02ca18dc3428e8a815b098c05680c7007601940d1819d015e032c8e48084819700ec05680cb018e068c0ce80af03b6098c0308065019e1dcc00784b50f0a1dec17584e90131033e1fb803a8197098c063806100ca08a4067819d0195033e32d86831d15032e063826300c20194114865d0c6e3d3c056803b019602be057875c8197003c32d86830caa39c40328dc903a21fda057c3f70f9d02b601d806300c201942c880af0a6e099c056826d0cb61a0c18282df059a09e436a8d18815f032c01d800f015e12cc066c06300ca098c0ed886d0fd2033416d40af911a1fbc13180af019b17c474440cb80761644166827900c2019413182290cb2196c32586830412078c18240c78f32003c3df826300c2019406387b709d202641728790818f1e6401d8061096612b43d483d908c60cb2062c3ed007502be03180650fde0b6c40e403b904600ec444806100ca02b4057865480771eec411803b10be3d3c31880af9ce202ba01dc8230076224425a886700ca1fcc0ed84ed058902be3f9882300c6019416d80ae817301840328118815f003c44840a7801e2aaa013c111004e076400780af0b5e2e7c56c89ad0346029a057c4ef004e07642b9800f0dbe1c8405787df04c6391c56c40af801e39f44d640a784c63a2c89e87e6800f0bec003409780de054a047c4d71de6136a033ccdd16e100fe2d7821c8067) (ReplayFast.packedGroup 6 0x43c25a803100522f9c7458ac48053043c00384b50b521ca436e8be708b21f4c014886e8063043c59e89ad126e00c405e402f81a6010200ec02d001e010c0228471005e00740ee80e0808b010c2d084ba8007013c02a80030086011402585af005e076400790f10ae6016c09a897b15ba1f7c73e84e9152a1c8400391c50009016e021802d13b2028c50d4055808a000c02184b504c6099456e4045800600bc0168bc100fe01140258003096a43f4028c26313b90116001804b005e0764022804f1f661cac34390fd13ba1f6c4e4404f896a000a025c003005e0764021800f21e200b402589e1014612d4514404b800600bc0ec8043001e43c401684b50172011457080a3178d01160f68e8d1f65000e0078043021e03740018eb5142647d487c40438956010c022800f0095011608784ab0086003c75a84ab021e010c257804513c6043c00780dd0006286450a80510b4501161ee802d0b3212ac08780430c3213c400784af00ea1c9c38f85eb1ba60114087800f1baa1c1420e8ee90c16476c006404384f2010a023c00f021e009c7238b0c808712ac2578043021e003c58485a90e4215cc09686de808712bc003800f005a010c23b859b0ae216a438f8dd30e4e17ac255810f07fe013c2788045008e3e6a027c47709ae3cd42b083b101b60342023c4ab001e043c01680430b521c9c2f580450a862d8c2158e0d0019011615c8bbc808700b423b8f6b0956003c08782190b3615c41c88043008a15ec25783dd13861692022c00f0956043c25782ab1779010e0168477001a003c2d481510b521cac34384ab021e12bc56c8bbd0dfe26b2016c02d0b521cac3438721001e15cc25a8a8b0dbe2f340fc87db019901064dd8b77169232e44a3402d801e043c3ec907d021e2b6c2d4872b0d0e043c5ac87db005900c62d487290dba189439086b7021e1b6c0cf8e1b01ce0eec65c82bf025e0aec1db836f00b605f41cb8323085e1b44345402d89c629e2014c41d0c16003200ec1df005d006e39586870e521b740d191b5200a0c1c186836f02fe02ea00ac5a90e3e374c3828e3720da13c400a40038006020200ac1630019004e56b89ab001e2efc00a8b9d002629f200ac015001e006c1f08030802b003c00d800d0022067400a8a7d16d600a406f8e32802b0054008800f003600345df8b9d016e2cec0038f56802b00440ce800f00362efc00e861d20c6005200ec01d0053003c00d83d500610076008819d001e2efc2d7845101b229f200dcbbf14fa2dac00d8b650b0a16bc3ed867f04c6320c871841d09e200741d08b3b238a3d5c4a58f54803b1f6c33f866b0d0e16bc20a81451fda46845db85511ede3d5c2dc401b94fa2efc00983dd1739005e098800c802b16bc1838e9d234e19f2009cad705ca114c13190f9055a19fc33e8b650cd6374c0098b0b002a005c8ff89aa802f2b5c17290f900262c2c33e8dd30cfe19ac13182ad16ca30a47aa8017001a3cb42578224802f0e9c82d8f6f028a1074788401595ae0b942a5855108a238a48b4839f083a18747b78af8802719f46e9867f0cd61a1c56b82e50b5e114c27780650dbe2cec2a585511c52468420e87b50c39002e418802b1601001e1f6800b07d2005c001800707ae003c009800f07ae002c1b184ab1096167c0ee81df01361c4c00a835f062e0a2a00bc3ef07d2001c00583d7001e111c20082d100ce06d46aa401381ba01044a98a0713f2275c0d18c90800f16fc1af833907d23d441f7800b07ae004c814800f22be001a009cf2b001e001e0cd80068017002c1b383e91ea20f5c0078e451eea069a005c00b002e0d7c009834b003601aa00bc0130016005c1b3835f06960244163848d12c21c0a00bc01307da006c00583e9001a16cc1f783d721a60d7c037834b01423adc25d801700c2380c13f87dd133e41f40c54013802646a41b3801b1321004e8d483671ca2005c1f6800b07d20fbc1eb801d00fa0a44007805f088e39140098061186d00761d1801d005a00a41f6849f0975006e005801b00860d9c257800f210a395a021c01b00160d9c00785311cad006e00583bf0ace15ac2b780f080170fb4005835f06ce010c1df8045003603cc26c401b877e39441f483ef099a01a4149848d01320a3c00d4043877a0fbc1b3836307ae010c0238015038e0222021c3670ad601a41d2848d02ae0fbc25e836700160fa40da8099001e0f5c1b1835f067a020c14a801707660d34223800d00f2013c6138c4b18763124621804300aa0c3c06481bf018d013e223804f0166081c4cf8d491a86343c69d82b106f206fc3288d4080f334846948d2b1a5a30fc6938d0b1a4608dc18780b50bb5006e6928c47040e34fa005c09d077e0e941af836306ce0cf404183ef07ae002c10981ef01a1002e2b3801b039e01e4046800a813b0d7c1b18367067a0fbc0228e51013a0fb41f481151f5e3c4c3ee80f30392030c04c83ca813b0d9c022835f06c60cf404183ef07ae159c38981cf008a01e4722800b80c2003c00540838ade10143ad4061813a018408d408181ba275a03ace7d243901462d785730e421c7c39586df1ba61a1c29d8a36801b01d41f6800f010216bc06b80e900ea0fcc028808301d603141f983e307f20032062c5af05d60312075c9d31402098c3ea81a321b1020e0418a0281d301d402884b101cb))) (q (q (ReplayFast.packedGroup 6 0x76c6af826504c61832001c00300820012001c007010600141f480110016000c2ba80488017001c0054011800a028c0364007800e0012005c00f004e012c039801f009e000c2ba800507d2017412c80050b66002c21380a6801b027c71a4005803a0034002801500d615dc131800f006e16bc02c8dea800b004c00e8011000a003c0218269005e00640458e8909e21544228867f01523352008c01d0aee0044015800f00510046009800d003a00442bb800f009e16bc036808d007e027423b801703b612ac00140178aee1cc470e8ddb002e08341ca814902d6102200bc5b90cbe1f9c6ed8065041a005a008c01b001e15dc006801d011e471433f802d00620b7c13486f500220adc019805700dd00ce16f82b7001e00741728057008900c6007808f00bd006e00e8577001e023c2dc865f238a19fc073801b002100b60408e788037003c04780e304ce48147f8808102c20b2c8848f768027003c009802d009e006c2bb800d003a13d4031870b011a1502016c01b0aee00740168029804e022c014402d801a006c009857700c619fc01684f501123fc437a803100b900b6031870b003a442a00dc00d0026010c04b8019800a0074017807f04d20294045400d805a006c007801d096a000c228808f001a010c00f804704c6009c00c8ddb013a00cc03e400d801a12d4228802d003a003c04784b500061f5433f90bd05ca00a4745819d00630fd4008400d801e00b400680790076007402680308077007402185770dbe19fc048400d805a006c007801d0076010c2bb8263007a144c8d2800d041a16cc6ed84a7003d00f6007809d096a01ec001403b805a00ec01e804d896a114201ec5af003a01fc85e403b8b5e00b400d801d0aee1b7c33f803b0a2611dc006805b015900ee04e84b5000616bc00c402d805a12d4001402d803601b401d8013005a083c0388013209a0cbc1b2403b800a006c00e806d001e013c2d7802b0066006404e40338a260cbc006814900cd00b60ed801d00da083c11886590dce4104257809c8037007401685af096a000c228801b00660194015831d03b6003c00c81ff00aa00f2019c4b508a200b42d7801d0dbe19fc01987db005100ce00e802d096a114400185af0b72197c36f867f0fb600cc713401b80d2001401d801a809316bc018c6df0cfe1f6c745802903460212016c00f004e003c02580430aee013c131808f096a007c3ef401d803a020c25a8098803b00742768002803b12d400e84e9006e01ac04d803100ee098c3ed83ff0d0201243258471091a030c0ec80af20de0824030802c803b12d403b84e908e212d400a8075072602cc246800f009a10ac05a84f1208a1d0c3648403065e007205ac4e9096a01d4059800f009a10ac23884d5065e033c27484b500ea02cc007804d0856161436787491c5213a402cc059006102ce006800f053100f60098079007902566a68c6117c204ac7608cd881230174745407b811e0062033c5771bcd01860f6809c80bf02346f5404d89d20132019c0730065016e2d787311c3a01ec839858300ab0cbc289809c801b0cfc006404187da017a00ecf710129004e0308013003a019a009c00700250076009800f00b601e402f800304c61842009c01300aa15dc020800f00f2016c36f867f0fb60072009c091096a01da001c0030025028e00180d4803f000c00f405f8006017a008c003002101660018058806f000c01b405d8006017204ec0030449026e001825a8133000c65a409780062e0a048c0031ea9023e001814a811b000c0c5408980063c32041c0031ead02060018a2a80ff000c8c0407d800645e203cc003220d01de00190d680eb000c5ba406f8006297a036c003147901ae0018ae680d3000c578406780062c52032c0031531018600189b680b7000c572405580062d12027c00315d501360018bd08097000c58e404780062a3a022c00316f1010e0018b4a8083000c54440338006291a018c003151900be0018a56805b000c513402b80062602014c00312d9009e00189bc803b000c5e7401b8006263200ac003168d002e1d0800c8007006c00a800f0b521cac3438027000600a4165801d005a006c2388015009a47e41d4800f00160fa40ec85a90e4e17ac39086b70cae391c0174029801e006c00a826d0b521cac34387230ae6009c72380b9017d009e06582430fb604da005c01b002a01342d48723001e15cc136800b004e02e438c828d17f5009e723800b8036003c021802d003a47e40018015009a11c41d485a90e4615cc2db80cb09d2009c277800b161d009e0368af6803b011400dc0150b521cac343801b096a043c023802701ea26143e58a928037010c00a804d005a055425a881b000616a438f8dd30e42003c08785a10ae60a34141812d0dbe0c7c00d84d7011e13c41ee83f50e0a17140e082df083a06ea00dc10700ee063c17f40158b521c84364802d003a00541fa8e0d07ba043c00384b5001a003c2d0835f065e1d4420e845f032a32842158033012d005600e8537069a16a4007810f096a005443589ad017a006c56c4015805a00740018029001e12d41a685a90e521b7438f8dd30086043c018801505be0adc019802b084a170c8da89668057043c0198ad1101a00aa018c01d096a16a43958687021e02143ed8ac480530074003834d0b521cac343800f005a) (ReplayFast.packedGroup 4 0x102c4f74011801a00040038ba1000a2b1c13480aa801b12c4001400180060f8c004848f03fa00340498001000a33da006c00307f20034004848f000a003c04980110a6602841c1811f18d636b2008c4b900050036004800d0126000c25c848f000a003c299852b06d20e0425e8dab1b52369c18983271b4a1a4c34f8d46801b123c0088003001207f4000800507f23fe42ee90091b5e36b4005800c8023000c004848f03fa000400883f9002a34046df8db900461794009401580060fe40008053000a001c0078247092233dc67d8189004636c46da837f002602c41538db302de3cf2008c0030012123c0fe8001000a001c0078db7097200441fc8023002611546da84911b7d004e0028cf7018212446ab8f210049002604980030972000c2588017001100360028007001e33cc00c4009800a003c003800d1b5a004c04f90650012006400a8001049a0a046c74019924a24fc2128034802f0f8c001401583da23044558fe71179004e1fc8002802300d44fb8b5b00422d7a004c095000b000c2588003000a039425b8002800b000c25b800307f2000c25c8005001e001c4e08087036a09b400480111a7d0016001800f0962271425c8039207a0012004c003033e0fe4004401184ca0142005c1090f124592003c3f300050016136800f1d6a)) (q (ReplayFast.packedGroup 1 0x2400280070016004c8048cf8800f0014003800f0032239c49d8dad04d220141398d8e8027000c0068001002e00d4002800f001604140718a1f07da) (ReplayFast.packedGroup 0 0xc2d68003096e000c00680e50126000c25c800307f2004400b800d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26439 : (runProg 6 (evenMask 217) (s26439,get4 s26439 0) p26439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [57] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6523 := (m.poolC false [23, 46] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  intro h20 h22 h28 h46 h64 h84 h90 h94 h100 h108 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u44 := (R u108 Z2242 108)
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
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s26439 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4434 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z971 20),Z5481,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2313,Z6523,Z2313,Z2313⟩,Z3375⟩,⟨⟨(R u7 Z304 7),Z4714,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1277 121),(R Z5578 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2556,Z6890,Z2556,Z2556⟩,Z3616⟩,⟨⟨Z499,Z4862,Z499,Z499⟩,⟨(R Z1604 u96 96),Z5735,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2833,(R Z7256 u28 28),Z2833,Z2833⟩,Z3821⟩,⟨⟨(R u71 Z733 71),(R (R Z4989 u78 78) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u71 Z2019 71),Z5822,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),(R (R Z7592 u28 28) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4462 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1080 22),Z5503,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2404,(R Z6725 u68 68),Z2404,Z2404⟩,Z3427⟩,⟨⟨(R u71 Z331 71),(R Z4747 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1361,(R Z5611 u96 96),Z1361,Z1361⟩,⟨Z2652,(R Z6922 u28 28),Z2652,Z2652⟩,Z3665⟩,⟨⟨Z545,Z4882,Z545,Z545⟩,⟨(R Z1734 u36 36),Z5756,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2864,Z7399,Z2864,Z2864⟩,Z3859⟩,⟨⟨Z773,(R Z5038 u78 78),Z773,Z773⟩,⟨(R u121 Z2115 121),Z5844,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,(R Z7717 u99 99),Z3071,Z3071⟩,(R Z4084 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4582,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1143 7),(R Z5534 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2443,(R Z6780 u68 68),Z2443,Z2443⟩,Z3472⟩,⟨⟨(R u71 Z368 71),Z4812,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1389,(R Z5630 u96 96),Z1389,Z1389⟩,⟨Z2726,Z7050,Z2726,Z2726⟩,Z3716⟩,⟨⟨(R u108 Z591 108),Z4898,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1914,Z5781,Z1914,Z1914⟩,⟨(R (R Z2900 u52 52) u64 64),Z7435,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z3881⟩,⟨⟨(R u1 Z823 1),(R Z5424 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2189,Z5863,Z2189,Z2189⟩,⟨(R Z3233 u64 64),(R Z7767 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4670,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z1187 20),(R Z5559 u93 93),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2507,(R (R Z6839 u28 28) u68 68),Z2507,Z2507⟩,Z3572⟩,⟨⟨Z436,(R Z4830 u96 96),Z436,Z436⟩,⟨Z1554,(R Z5646 u96 96),Z1554,Z1554⟩,⟨(R u62 Z2780 62),(R Z7158 u104 104),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3764⟩,⟨⟨Z663,(R (R Z4969 u78 78) u93 93),Z663,Z663⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),Z5802,(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨(R u57 Z2946 57),(R Z7514 u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z3994 u93 93)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5442 u96 96),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u108 Z2275 108),Z6173,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3322,(R (R Z4371 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4442 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5489,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R Z2320 u46 46),(R (R Z6549 u28 28) u104 104),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3384⟩,⟨⟨(R u71 Z318 71),Z4723,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5582 u93 93),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2585,(R Z6894 u99 99),Z2585,Z2585⟩,Z3620⟩,⟨⟨Z514,Z4869,Z514,Z514⟩,⟨(R (R Z1630 u30 30) u64 64),Z5740,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2843,(R Z7286 u104 104),Z2843,Z2843⟩,Z3826⟩,⟨⟨(R u71 Z742 71),(R Z5009 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2050,Z5830,Z2050,Z2050⟩,⟨(R u57 Z3032 57),Z7642,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4062 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4467 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u22 Z1097 22) u30 30),Z5507,(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨Z2411,(R Z6737 u68 68),Z2411,Z2411⟩,Z3441⟩,⟨⟨(R u7 Z335 7),(R Z4799 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1366 u28 28),(R Z5615 u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u116 Z2694 116),(R Z6936 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3689⟩,⟨⟨Z551,Z4886,Z551,Z551⟩,⟨(R Z1788 u36 36),Z5766,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2869,(R Z7404 u99 99),Z2869,Z2869⟩,Z3863⟩,⟨⟨Z779,(R Z5044 u78 78),Z779,Z779⟩,⟨(R u121 Z2123 121),Z5848,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7735 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,(R Z4099 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4603,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1149 7),(R Z5541 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2449,(R (R Z6785 u68 68) u98 98),Z2449,Z2449⟩,Z3509⟩,⟨⟨(R u1 Z392 1),(R Z4817 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,(R Z5634 u96 96),Z1393,Z1393⟩,⟨Z2743,Z7059,Z2743,Z2743⟩,Z3735⟩,⟨⟨Z609,Z4903,Z609,Z609⟩,⟨Z1922,Z5787,Z1922,Z1922⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z7441,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,Z3885⟩,⟨⟨(R u65 Z843 65),(R Z5428 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z2216 108),Z5868,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3255,Z4335⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4688,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z1200 20),(R Z5563 u93 93),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u57 Z2521 57),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3589⟩,⟨⟨Z455,(R Z4834 u96 96),Z455,Z455⟩,⟨Z1559,(R Z5651 u96 96),Z1559,Z1559⟩,⟨(R u62 (R u22 Z2787 22) 62),Z7199,(R u62 (R u22 Z2787 22) 62),(R u62 (R u22 Z2787 22) 62)⟩,Z3780⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4975 u78 78) u93 93),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1977,Z5808,Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R (R Z7526 u28 28) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z3999 u96 96)⟩,⟨⟨(R u20 Z922 20),Z5463,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6305,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3333,(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4447 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1049,Z5493,Z1049,Z1049⟩,⟨Z2336,(R (R Z6633 u99 99) u104 104),Z2336,Z2336⟩,Z3390⟩,⟨⟨(R u71 Z322 71),Z4731,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u90 Z1328 90),(R Z5598 u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2632,Z6900,Z2632,Z2632⟩,Z3642⟩,⟨⟨Z522,Z4873,Z522,Z522⟩,⟨(R u1 Z1666 1),Z5745,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2851,(R Z7297 u28 28),Z2851,Z2851⟩,Z3830⟩,⟨⟨(R u71 Z749 71),(R Z5027 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2083,Z5834,Z2083,Z2083⟩,⟨(R u121 Z3048 121),(R (R Z7690 u28 28) u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4067 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4541,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u22 Z1101 22) u30 30),(R (R Z5513 u93 93) u96 96),(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨Z2428,(R Z6753 u68 68),Z2428,Z2428⟩,Z3451⟩,⟨⟨(R u7 Z339 7),Z4804,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1373,(R Z5620 u96 96),Z1373,Z1373⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6965,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,Z3694⟩,⟨⟨Z573,Z4890,Z573,Z573⟩,⟨Z1879,Z5771,Z1879,Z1879⟩,⟨Z2875,(R Z7413 u28 28),Z2875,Z2875⟩,Z3873⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5048 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z2131,Z5852,Z2131,Z2131⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R (R Z7741 u28 28) u98 98) u99 99),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4106 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4644,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5546 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2453,(R Z6800 u68 68),Z2453,Z2453⟩,Z3519⟩,⟨⟨(R u65 Z418 65),(R Z4821 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5638 u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2761,(R Z7072 u28 28),Z2761,Z2761⟩,Z3750⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4956 u78 78),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1928,Z5793,Z1928,Z1928⟩,⟨(R u57 Z2937 57),(R Z7447 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z3918 u93 93)⟩,⟨⟨(R u65 Z851 65),(R Z5433 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2234,Z5872,Z2234,Z2234⟩,(R (R Z3259 u125 125) u128 128),Z4347⟩⟩,⟨⟨⟨Z247,Z4695,Z247,Z247⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5568 u93 93),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u121 Z2538 121),(R (R (R Z6858 u68 68) u98 98) u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3595⟩,⟨⟨(R u90 Z469 90),Z4850,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1578,Z5715,Z1578,Z1578⟩,⟨Z2825,Z7239,Z2825,Z2825⟩,Z3786⟩,⟨⟨(R u7 Z713 7),(R (R Z4980 u78 78) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1987 7),Z5812,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7578 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4023⟩,⟨⟨Z943,Z5469,Z943,Z943⟩,⟨(R u108 Z2284 108),Z6337,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3341,(R Z4414 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4455 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1074 u86 86) u93 93),Z5498,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6713 u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3417⟩,⟨⟨(R u71 Z327 71),(R Z4743 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1352,(R Z5606 u96 96),Z1352,Z1352⟩,⟨(R u116 Z2643 116),(R Z6912 u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3649⟩,⟨⟨Z540,Z4877,Z540,Z540⟩,⟨Z1717,Z5750,Z1717,Z1717⟩,⟨Z2856,(R Z7343 u28 28),Z2856,Z2856⟩,Z3840⟩,⟨⟨Z765,(R Z5034 u78 78),Z765,Z765⟩,⟨(R u57 Z2093 57),Z5839,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3058 121),(R Z7698 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4071 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4556,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),(R (R Z5517 u93 93) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2435,(R Z6763 u68 68),Z2435,Z2435⟩,Z3458⟩,⟨⟨(R u7 Z343 7),Z4808,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1384,(R Z5625 u96 96),Z1384,Z1384⟩,⟨(R u116 (R u100 Z2709 100) 116),(R Z6992 u28 28),(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,Z3710⟩,⟨⟨(R u108 Z579 108),Z4894,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1899,Z5776,Z1899,Z1899⟩,⟨Z2881,Z7420,Z2881,Z2881⟩,Z3877⟩,⟨⟨(R Z809 u96 96),(R Z5054 u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z2161 u46 46),Z5859,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z7753 u28 28) u99 99),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R Z4114 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4658,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5553 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6832 u68 68) u99 99),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3530⟩,⟨⟨(R u65 Z427 65),(R Z4825 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1470 u30 30),(R Z5642 u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7128 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3759⟩,⟨⟨(R Z651 u93 93),(R Z4964 u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1937,Z5798,Z1937,Z1937⟩,⟨(R u57 Z2941 57),Z7490,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z3976 u78 78)⟩,⟨⟨Z864,(R Z5438 u96 96),Z864,Z864⟩,⟨(R u108 Z2271 108),(R Z6063 u28 28),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3317,Z4358⟩⟩,⟨⟨⟨(R (R Z294 u78 78) u86 86),Z4703,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5573 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2547 121),Z6886,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3611⟩,⟨⟨(R u90 Z486 90),Z4856,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5723,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2829,(R Z7248 u28 28),Z2829,Z2829⟩,Z3801⟩,⟨⟨(R u7 Z720 7),(R (R Z4985 u78 78) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1995 7),Z5816,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,(R Z7588 u28 28),Z3018,Z3018⟩,Z4038⟩,⟨⟨(R Z966 u84 84),Z5475,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6493 u28 28),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3355,(R Z4420 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4435 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z973 20),Z5482,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2316 u46 46),(R Z6535 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3376⟩,⟨⟨(R u7 Z315 7),Z4716,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5579 u93 93),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2560,(R Z6891 u28 28),Z2560,Z2560⟩,Z3617⟩,⟨⟨Z500,Z4863,Z500,Z500⟩,⟨Z1614,Z5736,Z1614,Z1614⟩,⟨Z2834,(R Z7266 u98 98),Z2834,Z2834⟩,Z3823⟩,⟨⟨(R u71 Z736 71),(R (R Z4990 u78 78) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u71 Z2023 71),Z5825,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3029 57),(R Z7594 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4463 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1082 22),Z5504,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2406,(R (R Z6726 u68 68) u104 104),Z2406,Z2406⟩,Z3430⟩,⟨⟨(R u71 Z332 71),(R Z4748 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1362 u28 28),(R Z5612 u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2657,Z6923,Z2657,Z2657⟩,Z3670⟩,⟨⟨Z546,Z4883,Z546,Z546⟩,⟨(R Z1735 u36 36),Z5758,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2865,Z7400,Z2865,Z2865⟩,Z3860⟩,⟨⟨Z774,(R Z5039 u78 78),Z774,Z774⟩,⟨(R u121 Z2117 121),Z5845,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7724 u104 104),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,(R Z4086 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4584,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1145 7),(R Z5536 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2444,(R Z6781 u68 68),Z2444,Z2444⟩,Z3501⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R Z4813 u93 93) u96 96),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1390,(R Z5631 u96 96),Z1390,Z1390⟩,⟨Z2735,Z7054,Z2735,Z2735⟩,Z3719⟩,⟨⟨(R Z593 u68 68),Z4899,(R Z593 u68 68),(R Z593 u68 68)⟩,⟨Z1919,Z5783,Z1919,Z1919⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7437 u99 99),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,Z3882⟩,⟨⟨(R u1 Z825 1),(R Z5425 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2207,Z5864,Z2207,Z2207⟩,(R Z3234 u64 64),(R Z4318 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4675,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u22 (R u20 Z1193 20) 22),(R Z5560 u93 93),(R u22 (R u20 Z1193 20) 22),(R u22 (R u20 Z1193 20) 22)⟩,⟨(R u57 Z2509 57),(R (R (R Z6840 u28 28) u68 68) u98 98),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3574⟩,⟨⟨Z440,(R Z4831 u96 96),Z440,Z440⟩,⟨Z1555,(R Z5647 u96 96),Z1555,Z1555⟩,⟨(R u62 (R u22 Z2781 22) 62),Z7189,(R u62 (R u22 Z2781 22) 62),(R u62 (R u22 Z2781 22) 62)⟩,Z3775⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4971 u78 78) u93 93),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z5804,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2948 57),(R Z7515 u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z3995 u93 93)⟩,⟨⟨Z917,Z5459,Z917,Z917⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6213 u104 104),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3323,(R (R Z4372 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4443 u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5490,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z2321,(R (R Z6551 u28 28) u104 104),Z2321,Z2321⟩,Z3385⟩,⟨⟨(R u71 Z319 71),Z4724,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 Z1322 90),(R Z5583 u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u116 Z2590 116),Z6895,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3632⟩,⟨⟨Z515,Z4870,Z515,Z515⟩,⟨(R (R Z1631 u28 28) u64 64),Z5741,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2848,Z7293,Z2848,Z2848⟩,Z3827⟩,⟨⟨(R u71 Z745 71),(R Z5010 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z2052 u36 36),Z5831,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3033 57),(R Z7646 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4064 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4532,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u22 Z1098 22) u30 30),Z5508,(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨Z2413,(R (R Z6738 u28 28) u68 68),Z2413,Z2413⟩,Z3443⟩,⟨⟨(R u7 Z336 7),(R Z4800 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1369,(R Z5616 u96 96),Z1369,Z1369⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6937,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,Z3690⟩,⟨⟨Z557,Z4887,Z557,Z557⟩,⟨(R Z1790 u36 36),Z5768,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2872,(R Z7406 u104 104),Z2872,Z2872⟩,Z3864⟩,⟨⟨Z780,(R Z5045 u78 78),Z780,Z780⟩,⟨(R u121 Z2125 121),Z5849,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R (R Z7736 u28 28) u104 104),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩,(R Z4102 u78 78)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z4614,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R u71 Z1158 71),(R Z5543 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2450,(R (R Z6786 u68 68) u99 99),Z2450,Z2450⟩,Z3510⟩,⟨⟨(R u1 Z398 1),(R Z4818 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1423 90),(R Z5635 u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2744,Z7068,Z2744,Z2744⟩,Z3737⟩,⟨⟨Z620,(R (R Z4952 u78 78) u93 93),Z620,Z620⟩,⟨Z1923,Z5788,Z1923,Z1923⟩,⟨(R u57 Z2933 57),Z7443,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3886⟩,⟨⟨(R u65 Z845 65),(R Z5429 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z2219 108),Z5869,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3256,Z4340⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4689,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z5564 u93 93),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R u57 Z2522 57),(R (R Z6845 u28 28) u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3591⟩,⟨⟨Z458,(R Z4835 u96 96),Z458,Z458⟩,⟨Z1560,(R Z5652 u96 96),Z1560,Z1560⟩,⟨(R u62 Z2789 62),Z7201,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3782⟩,⟨⟨Z705,(R (R Z4976 u78 78) u93 93),Z705,Z705⟩,⟨(R u7 Z1981 7),Z5809,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),(R Z7530 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4010⟩,⟨⟨(R u20 Z924 20),Z5466,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u108 Z2280 108),Z6307,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3335,(R Z4403 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4450 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1070 u86 86) u93 93),Z5494,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6653 u104 104),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3412⟩,⟨⟨(R u71 Z324 71),Z4732,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5602 u96 96),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R Z2634 u52 52),Z6902,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3644⟩,⟨⟨Z525,Z4874,Z525,Z525⟩,⟨(R u1 Z1672 1),Z5747,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2852,Z7298,Z2852,Z2852⟩,Z3833⟩,⟨⟨(R u71 Z751 71),(R Z5030 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u57 Z2086 57),Z5835,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3055 121),(R Z7691 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4068 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4547,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u22 Z1102 22) u30 30),(R (R Z5514 u93 93) u96 96),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨Z2429,(R (R Z6754 u28 28) u68 68),Z2429,Z2429⟩,Z3452⟩,⟨⟨(R u7 Z340 7),Z4805,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1375,(R Z5621 u96 96),Z1375,Z1375⟩,⟨(R u116 Z2703 116),(R Z6972 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3696⟩,⟨⟨Z575,Z4891,Z575,Z575⟩,⟨Z1893,Z5772,Z1893,Z1893⟩,⟨Z2876,(R Z7416 u99 99),Z2876,Z2876⟩,Z3874⟩,⟨⟨(R Z806 u78 78),(R Z5049 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z2136,Z5855,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7748 u28 28) u99 99),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4108 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4650,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5547 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2454,(R (R Z6808 u28 28) u68 68),Z2454,Z2454⟩,Z3522⟩,⟨⟨(R u65 Z421 65),(R Z4822 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,(R Z5639 u96 96),Z1461,Z1461⟩,⟨Z2764,Z7073,Z2764,Z2764⟩,Z3754⟩,⟨⟨(R Z647 u78 78),(R Z4960 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1931,Z5794,Z1931,Z1931⟩,⟨(R u57 Z2938 57),(R (R Z7448 u28 28) u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z3923 u96 96)⟩,⟨⟨(R u65 Z853 65),(R Z5435 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2241 u99 99),Z6029,(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R (R Z3260 u125 125) u128 128),Z4351⟩⟩,⟨⟨⟨(R u22 Z267 22),Z4698,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5569 u93 93),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u121 Z2541 121),(R (R Z6869 u68 68) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3596⟩,⟨⟨(R u90 Z476 90),Z4852,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1579,Z5719,Z1579,Z1579⟩,⟨Z2826,(R Z7241 u99 99),Z2826,Z2826⟩,Z3787⟩,⟨⟨(R u7 Z714 7),(R (R Z4981 u78 78) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1990 7),Z5813,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7582,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4027⟩,⟨⟨Z954,Z5470,Z954,Z954⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6363 u28 28),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3351,(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4458 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1075 u93 93),Z5500,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2347 u125 125),(R Z6715 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3422⟩,⟨⟨(R u71 Z328 71),(R Z4744 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1355,(R Z5608 u96 96),Z1355,Z1355⟩,⟨(R u116 Z2644 116),Z6918,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3651⟩,⟨⟨Z541,Z4878,Z541,Z541⟩,⟨Z1720,Z5751,Z1720,Z1720⟩,⟨Z2859,(R Z7353 u28 28),Z2859,Z2859⟩,Z3841⟩,⟨⟨Z768,(R Z5035 u78 78),Z768,Z768⟩,⟨(R u57 Z2095 57),Z5840,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),(R (R Z7705 u98 98) u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4072 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4561,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),(R (R Z5518 u93 93) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2437,(R Z6764 u68 68),Z2437,Z2437⟩,Z3469⟩,⟨⟨(R u7 Z344 7),Z4809,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1385,(R Z5626 u96 96),Z1385,Z1385⟩,⟨(R u116 (R Z2714 u84 84) 116),(R (R Z6996 u28 28) u104 104),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3712⟩,⟨⟨(R u108 Z582 108),Z4895,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1902,Z5777,Z1902,Z1902⟩,⟨Z2882,Z7423,Z2882,Z2882⟩,Z3878⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5055 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5860,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3211,(R (R Z7754 u28 28) u104 104),Z3211,Z3211⟩,(R Z4115 u78 78)⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4662,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u71 Z1174 71),(R Z5554 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6833 u68 68),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3531⟩,⟨⟨(R u65 Z428 65),(R Z4827 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1471 u30 30),(R Z5643 u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7132 u28 28) u104 104),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3760⟩,⟨⟨Z653,(R Z4965 u78 78),Z653,Z653⟩,⟨(R Z1948 u46 46),Z5799,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2942 57),(R Z7491 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3990⟩,⟨⟨(R u22 (R u20 Z877 20) 22),(R Z5439 u96 96),(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,⟨(R u108 Z2272 108),(R Z6083 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3318,Z4362⟩⟩,⟨⟨⟨(R Z295 u78 78),Z4706,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5574 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2548 121),Z6887,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3613⟩,⟨⟨(R Z488 u78 78),Z4857,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1601 u93 93) u96 96),Z5729,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2830,(R (R Z7250 u28 28) u99 99),Z2830,Z2830⟩,Z3803⟩,⟨⟨(R u7 Z722 7),(R (R Z4986 u78 78) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1996 7),Z5817,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3019 57),(R (R Z7589 u28 28) u98 98),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4039⟩,⟨⟨(R Z967 u84 84),Z5476,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z2291 108),(R Z6495 u28 28),(R u108 Z2291 108),(R u108 Z2291 108)⟩,Z3359,(R Z4426 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4438 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z976 20),Z5484,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z2318 u46 46),(R (R Z6539 u28 28) u98 98),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3380⟩,⟨⟨(R u7 Z316 7),Z4718,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u90 Z1317 90),(R Z5580 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2581 u52 52),Z6892,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3618⟩,⟨⟨Z503,Z4866,Z503,Z503⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5738,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2836,(R (R Z7267 u98 98) u104 104),Z2836,Z2836⟩,Z3824⟩,⟨⟨(R u71 Z739 71),(R Z5006 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z2038,Z5826,Z2038,Z2038⟩,⟨(R u57 Z3030 57),(R Z7596 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4047⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4464 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1083 22),Z5505,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2407,(R Z6732 u68 68),Z2407,Z2407⟩,Z3437⟩,⟨⟨(R u71 Z333 71),(R Z4749 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1363 u28 28),(R Z5613 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2665 u99 99),Z6932,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3672⟩,⟨⟨Z547,Z4884,Z547,Z547⟩,⟨Z1779,Z5759,Z1779,Z1779⟩,⟨Z2866,(R Z7401 u28 28),Z2866,Z2866⟩,Z3861⟩,⟨⟨Z777,(R Z5040 u78 78),Z777,Z777⟩,⟨(R u121 Z2119 121),Z5846,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7733 u28 28) u98 98),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4092 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4594,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),(R Z5539 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2446,(R Z6782 u68 68),Z2446,Z2446⟩,Z3503⟩,⟨⟨Z387,(R Z4815 u93 93),Z387,Z387⟩,⟨Z1391,(R Z5632 u96 96),Z1391,Z1391⟩,⟨Z2740,Z7055,Z2740,Z2740⟩,Z3722⟩,⟨⟨Z599,Z4901,Z599,Z599⟩,⟨Z1920,Z5784,Z1920,Z1920⟩,⟨(R (R Z2904 u52 52) u64 64),Z7438,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,Z3883⟩,⟨⟨(R u1 Z827 1),(R Z5426 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z2210 u44 44),Z5866,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R Z3235 u64 64),Z4330⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4686,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u22 (R u20 Z1195 20) 22),(R Z5561 u93 93),(R u22 (R u20 Z1195 20) 22),(R u22 (R u20 Z1195 20) 22)⟩,⟨(R u57 Z2512 57),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3575⟩,⟨⟨Z447,(R Z4832 u96 96),Z447,Z447⟩,⟨Z1557,(R Z5648 u96 96),Z1557,Z1557⟩,⟨(R u62 Z2783 62),Z7191,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3776⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4972 u78 78) u93 93),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z5805,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R u121 Z2955 121),Z7516,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z3996 u93 93)⟩,⟨⟨(R u20 Z919 20),Z5461,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6273 u104 104),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3326,(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4445 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,Z5491,Z1023,Z1023⟩,⟨Z2332,(R Z6567 u28 28),Z2332,Z2332⟩,Z3386⟩,⟨⟨(R u71 Z320 71),Z4727,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5584 u93 93),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z6896 u104 104),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z3633⟩,⟨⟨Z518,Z4871,Z518,Z518⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5742,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2849,Z7294,Z2849,Z2849⟩,Z3828⟩,⟨⟨(R u71 Z746 71),(R Z5019 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z2053 u36 36),Z5832,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3034 57),(R (R Z7647 u28 28) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4065 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4535,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1099 22),(R (R Z5510 u93 93) u96 96),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2425,(R Z6745 u68 68),Z2425,Z2425⟩,Z3445⟩,⟨⟨(R u7 Z337 7),Z4802,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1370,(R Z5617 u96 96),Z1370,Z1370⟩,⟨(R u116 Z2697 116),Z6960,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3691⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4888,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1791,Z5769,Z1791,Z1791⟩,⟨Z2873,Z7408,Z2873,Z2873⟩,Z3866⟩,⟨⟨Z783,(R Z5046 u78 78),Z783,Z783⟩,⟨(R u121 Z2126 121),Z5850,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7738 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,(R Z4103 u78 78)⟩⟩,⟨⟨⟨Z88,Z4616,Z88,Z88⟩,⟨(R u71 Z1161 71),(R Z5544 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2451,(R Z6790 u68 68),Z2451,Z2451⟩,Z3512⟩,⟨⟨(R u1 Z402 1),(R Z4819 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u90 Z1424 90),(R Z5636 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2757,Z7069,Z2757,Z2757⟩,Z3738⟩,⟨⟨Z621,(R (R Z4953 u78 78) u96 96),Z621,Z621⟩,⟨Z1924,Z5790,Z1924,Z1924⟩,⟨(R u57 Z2935 57),(R Z7444 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z3899 u78 78)⟩,⟨⟨(R u65 Z847 65),(R Z5430 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z2222 108),Z5870,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3257,Z4342⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4691,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z5566 u93 93),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R u57 Z2524 57),(R (R Z6847 u28 28) u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3593⟩,⟨⟨(R Z461 u26 26),(R Z4836 u96 96),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1566,Z5710,Z1566,Z1566⟩,⟨(R u62 (R u22 Z2790 22) 62),(R Z7217 u28 28),(R u62 (R u22 Z2790 22) 62),(R u62 (R u22 Z2790 22) 62)⟩,Z3783⟩,⟨⟨(R u7 Z707 7),(R (R Z4977 u78 78) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1984 7),Z5810,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),Z7567,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4014⟩,⟨⟨(R u20 Z926 20),Z5467,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z6309 u28 28),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3337,(R Z4408 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4451 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1072 u86 86),Z5496,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6677 u104 104),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3413⟩,⟨⟨(R u71 Z325 71),(R (R Z4738 u78 78) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5603 u96 96),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2635 u52 52),(R Z6909 u98 98),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3645⟩,⟨⟨Z529,Z4875,Z529,Z529⟩,⟨(R u65 Z1703 65),Z5748,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2853,(R Z7322 u28 28),Z2853,Z2853⟩,Z3835⟩,⟨⟨Z758,(R Z5031 u78 78),Z758,Z758⟩,⟨(R u57 Z2089 57),Z5836,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3056 121),(R (R Z7692 u28 28) u104 104),(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R (R Z4069 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4548,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,(R (R Z5515 u93 93) u96 96),Z1129,Z1129⟩,⟨Z2430,(R (R Z6757 u68 68) u99 99),Z2430,Z2430⟩,Z3454⟩,⟨⟨(R u7 Z341 7),Z4806,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1379,(R Z5622 u96 96),Z1379,Z1379⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6976,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,Z3707⟩,⟨⟨(R u108 Z576 108),Z4892,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1894,Z5773,Z1894,Z1894⟩,⟨Z2877,Z7417,Z2877,Z2877⟩,Z3875⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5051 u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5857,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R (R Z7749 u28 28) u99 99) u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4110 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4654,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5548 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2463,(R (R Z6819 u28 28) u68 68),Z2463,Z2463⟩,Z3527⟩,⟨⟨(R u65 Z422 65),(R Z4823 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1464,(R Z5640 u96 96),Z1464,Z1464⟩,⟨(R (R Z2766 u118 118) u125 125),Z7079,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3756⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4962 u78 78),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1934,Z5796,Z1934,Z1934⟩,⟨(R u57 Z2939 57),(R Z7450 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3947⟩,⟨⟨(R u65 Z854 65),(R Z5436 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z2269 108),Z6041,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R (R Z3261 u125 125) u128 128),Z4354⟩⟩,⟨⟨⟨Z269,Z4699,Z269,Z269⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z5570 u93 93),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R u121 Z2542 121),Z6884,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3606⟩,⟨⟨(R u90 Z480 90),Z4853,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1597,Z5720,Z1597,Z1597⟩,⟨Z2827,(R Z7243 u104 104),Z2827,Z2827⟩,Z3789⟩,⟨⟨(R u7 Z716 7),(R (R Z4982 u78 78) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1992 7),Z5814,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7585,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4030⟩,⟨⟨Z958,Z5471,Z958,Z958⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6405,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3352,(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4459 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1077 22),Z5501,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2401,(R Z6716 u68 68),Z2401,Z2401⟩,Z3424⟩,⟨⟨(R u71 Z329 71),(R Z4745 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,(R Z5609 u96 96),Z1358,Z1358⟩,⟨(R u116 Z2646 116),Z6919,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3661⟩,⟨⟨Z543,Z4880,Z543,Z543⟩,⟨Z1729,Z5752,Z1729,Z1729⟩,⟨Z2860,(R (R Z7357 u28 28) u104 104),Z2860,Z2860⟩,Z3854⟩,⟨⟨Z770,(R Z5036 u78 78),Z770,Z770⟩,⟨(R u57 Z2099 57),Z5841,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3060 121),(R Z7711 u98 98),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4078 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4563,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),(R (R Z5519 u93 93) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2439,(R (R Z6769 u28 28) u68 68),Z2439,Z2439⟩,Z3470⟩,⟨⟨(R u71 Z362 71),Z4810,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1387,(R Z5627 u96 96),Z1387,Z1387⟩,⟨Z2719,Z7042,Z2719,Z2719⟩,Z3713⟩,⟨⟨(R u108 Z585 108),Z4896,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1903,Z5778,Z1903,Z1903⟩,⟨Z2888,(R Z7424 u28 28),Z2888,Z2888⟩,Z3879⟩,⟨⟨(R u1 Z814 1),(R Z5056 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z2166 108),Z5861,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3231,(R (R Z7760 u28 28) u104 104),Z3231,Z3231⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4666,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u71 Z1175 71),(R Z5556 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2487 108),(R Z6836 u68 68),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3533⟩,⟨⟨(R u65 Z430 65),(R Z4828 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1472 u30 30),(R Z5644 u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2774 62),(R Z7146 u98 98),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3762⟩,⟨⟨Z654,(R (R (R Z4966 u78 78) u93 93) u96 96),Z654,Z654⟩,⟨(R Z1949 u46 46),Z5800,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2943 57),Z7492,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3991⟩,⟨⟨(R u90 Z899 90),(R Z5440 u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6089,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3319,Z4364⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u86 86),Z4707,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5575 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2550 121),Z6888,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3614⟩,⟨⟨Z493,Z4858,Z493,Z493⟩,⟨(R (R Z1602 u93 93) u96 96),Z5730,(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2831,(R (R Z7252 u28 28) u104 104),Z2831,Z2831⟩,Z3805⟩,⟨⟨(R u7 Z723 7),(R (R Z4987 u78 78) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1997 7),Z5819,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),(R (R Z7590 u28 28) u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4040⟩,⟨⟨(R Z968 u84 84),Z5477,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2295,(R Z6513 u104 104),Z2295,Z2295⟩,Z3372,(R Z4430 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4440 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z982 20),Z5488,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z2319 u46 46),(R (R Z6543 u28 28) u99 99),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3382⟩,⟨⟨(R u7 Z317 7),Z4722,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5581 u93 93),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R Z2582 u52 52),(R Z6893 u98 98),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3619⟩,⟨⟨Z512,Z4868,Z512,Z512⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5739,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2842,(R Z7278 u104 104),Z2842,Z2842⟩,Z3825⟩,⟨⟨(R u71 Z740 71),(R Z5008 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z2044,Z5827,Z2044,Z2044⟩,⟨(R u57 Z3031 57),(R Z7633 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4061 u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4466 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1088 22),Z5506,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2408,(R Z6733 u68 68),Z2408,Z2408⟩,Z3439⟩,⟨⟨Z334,(R Z4750 u78 78),Z334,Z334⟩,⟨(R Z1364 u28 28),(R Z5614 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u116 Z2693 116),Z6933,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3677⟩,⟨⟨Z548,Z4885,Z548,Z548⟩,⟨(R Z1787 u36 36),Z5762,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2868,(R Z7403 u98 98),Z2868,Z2868⟩,Z3862⟩,⟨⟨Z778,(R Z5041 u78 78),Z778,Z778⟩,⟨(R u121 Z2121 121),Z5847,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z7734 u28 28) u99 99),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R Z4098 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4602,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),(R Z5540 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2448,(R (R Z6783 u28 28) u68 68),Z2448,Z2448⟩,Z3505⟩,⟨⟨(R u1 Z389 1),(R Z4816 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,(R Z5633 u96 96),Z1392,Z1392⟩,⟨Z2741,(R Z7058 u28 28),Z2741,Z2741⟩,Z3733⟩,⟨⟨Z603,Z4902,Z603,Z603⟩,⟨Z1921,Z5786,Z1921,Z1921⟩,⟨(R u116 Z2911 116),(R Z7439 u104 104),(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z3884⟩,⟨⟨(R u65 Z840 65),(R Z5427 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2212 u44 44),Z5867,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3254,Z4334⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4687,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u22 Z1197 22),(R Z5562 u93 93),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u57 Z2518 57),(R (R Z6842 u28 28) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3579⟩,⟨⟨Z453,(R Z4833 u96 96),Z453,Z453⟩,⟨Z1558,(R Z5650 u96 96),Z1558,Z1558⟩,⟨(R u62 Z2786 62),(R Z7192 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3778⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4973 u78 78) u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),Z5806,(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2956 121),(R (R Z7524 u28 28) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z3998 u96 96)⟩,⟨⟨(R u20 Z921 20),Z5462,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u108 Z2278 108),Z6299,(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3328,(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4446 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u22 Z1032 22),Z5492,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2334,(R Z6581 u104 104),Z2334,Z2334⟩,Z3388⟩,⟨⟨(R u71 Z321 71),Z4730,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5586 u93 93),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2613,Z6898,Z2613,Z2613⟩,Z3635⟩,⟨⟨Z519,Z4872,Z519,Z519⟩,⟨(R u1 Z1663 1),Z5744,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2850,Z7296,Z2850,Z2850⟩,Z3829⟩,⟨⟨(R u71 Z748 71),(R Z5026 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z2055 u36 36),Z5833,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z3045 121),(R Z7688 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4066 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4540,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u22 Z1100 22) u30 30),(R (R Z5511 u93 93) u96 96),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨Z2427,(R Z6749 u68 68),Z2427,Z2427⟩,Z3446⟩,⟨⟨(R u7 Z338 7),Z4803,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,(R Z5619 u96 96),Z1372,Z1372⟩,⟨(R u116 (R u100 Z2698 100) 116),(R Z6961 u28 28),(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,Z3692⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4889,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1871,Z5770,Z1871,Z1871⟩,⟨Z2874,Z7412,Z2874,Z2874⟩,Z3868⟩,⟨⟨Z802,(R Z5047 u78 78),Z802,Z802⟩,⟨(R u121 Z2128 121),Z5851,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7740 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4104 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4631,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5545 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2452,(R (R Z6796 u28 28) u68 68),Z2452,Z2452⟩,Z3515⟩,⟨⟨(R u65 Z415 65),(R Z4820 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1436 90),(R Z5637 u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2758,Z7071,Z2758,Z2758⟩,Z3739⟩,⟨⟨Z625,(R Z4955 u78 78),Z625,Z625⟩,⟨Z1925,Z5792,Z1925,Z1925⟩,⟨(R u57 Z2936 57),(R (R Z7446 u28 28) u99 99),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3915⟩,⟨⟨(R u65 Z849 65),(R Z5432 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 Z2225 108),Z5871,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R (R Z3258 u125 125) u128 128),Z4343⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4694,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5567 u93 93),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u121 Z2535 121),(R (R Z6857 u68 68) u98 98),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3594⟩,⟨⟨(R Z465 u26 26),(R Z4837 u96 96),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1574,Z5711,Z1574,Z1574⟩,⟨(R u62 (R u22 Z2792 22) 62),(R Z7238 u28 28),(R u62 (R u22 Z2792 22) 62),(R u62 (R u22 Z2792 22) 62)⟩,Z3784⟩,⟨⟨(R u7 Z710 7),(R (R Z4978 u78 78) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1986 7),Z5811,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),(R Z7568 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4021⟩,⟨⟨Z932,Z5468,Z932,Z932⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6329 u104 104),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3339,(R Z4411 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4454 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1073 u86 86) u93 93),Z5497,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6685 u104 104),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3415⟩,⟨⟨(R u71 Z326 71),(R Z4742 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,(R Z5605 u96 96),Z1341,Z1341⟩,⟨(R u116 Z2640 116),Z6911,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3647⟩,⟨⟨Z535,Z4876,Z535,Z535⟩,⟨(R u65 Z1704 65),Z5749,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2855,Z7332,Z2855,Z2855⟩,Z3837⟩,⟨⟨Z762,(R Z5033 u78 78),Z762,Z762⟩,⟨(R u57 Z2091 57),Z5837,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3057 121),(R Z7696 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4070 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4554,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),(R (R Z5516 u93 93) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2433,(R Z6761 u68 68),Z2433,Z2433⟩,Z3456⟩,⟨⟨(R u7 Z342 7),Z4807,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1381,(R Z5623 u96 96),Z1381,Z1381⟩,⟨(R u116 (R u100 Z2706 100) 116),(R Z6982 u28 28),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,Z3708⟩,⟨⟨Z578,Z4893,Z578,Z578⟩,⟨Z1897,Z5775,Z1897,Z1897⟩,⟨Z2878,(R Z7418 u104 104),Z2878,Z2878⟩,Z3876⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5052 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5858,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u62 Z3181 62),(R (R Z7751 u28 28) u99 99),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4111 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4655,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5549 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z6829 u28 28) u68 68),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3528⟩,⟨⟨(R u65 Z424 65),(R Z4824 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1469 u30 30),(R Z5641 u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7097 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3758⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4963 u78 78),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1936,Z5797,Z1936,Z1936⟩,⟨(R u57 Z2940 57),(R Z7452 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z3974 u78 78)⟩,⟨⟨(R u65 Z856 65),(R Z5437 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6043,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R Z3263 u125 125),Z4356⟩⟩,⟨⟨⟨Z286,Z4702,Z286,Z286⟩,⟨(R u57 Z1248 57),(R Z5571 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2544 121),Z6885,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3610⟩,⟨⟨(R u90 Z482 90),Z4854,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1598,Z5722,Z1598,Z1598⟩,⟨Z2828,Z7247,Z2828,Z2828⟩,Z3792⟩,⟨⟨(R u7 Z719 7),(R (R Z4983 u78 78) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1993 7),Z5815,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7587,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4031⟩,⟨⟨(R Z964 u84 84),Z5474,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z2287 108),(R Z6411 u28 28),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3353,(R Z4419 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4461 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1079 22),Z5502,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2402,(R (R Z6723 u68 68) u98 98),Z2402,Z2402⟩,Z3425⟩,⟨⟨(R u71 Z330 71),(R Z4746 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1359,(R Z5610 u96 96),Z1359,Z1359⟩,⟨(R u116 Z2648 116),Z6920,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3663⟩,⟨⟨Z544,Z4881,Z544,Z544⟩,⟨Z1732,Z5755,Z1732,Z1732⟩,⟨Z2862,Z7398,Z2862,Z2862⟩,Z3858⟩,⟨⟨Z771,(R Z5037 u78 78),Z771,Z771⟩,⟨(R u121 Z2112 121),Z5842,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3069,(R (R Z7713 u99 99) u104 104),Z3069,Z3069⟩,(R Z4082 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4571,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),(R (R Z5520 u93 93) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2441,(R Z6779 u68 68),Z2441,Z2441⟩,Z3471⟩,⟨⟨(R u71 Z363 71),Z4811,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1388,(R Z5629 u96 96),Z1388,Z1388⟩,⟨Z2722,(R Z7043 u28 28),Z2722,Z2722⟩,Z3715⟩,⟨⟨(R u108 Z588 108),Z4897,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1905,Z5780,Z1905,Z1905⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7434 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z3880⟩,⟨⟨(R u1 Z817 1),(R Z5423 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z5862,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨(R Z3232 u64 64),(R (R Z7762 u28 28) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4119 u78 78)⟩⟩,⟨⟨⟨Z194,Z4667,Z194,Z194⟩,⟨Z1182,(R Z5557 u93 93),Z1182,Z1182⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6838 u68 68),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3534⟩,⟨⟨(R u65 Z431 65),(R Z4829 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,(R Z5645 u96 96),Z1553,Z1553⟩,⟨(R u62 Z2777 62),(R (R Z7147 u98 98) u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3763⟩,⟨⟨Z657,(R (R Z4968 u78 78) u93 93),Z657,Z657⟩,⟨(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),Z5801,(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2945 57),(R Z7512 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z3993 u93 93)⟩,⟨⟨(R u90 Z910 90),(R Z5441 u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u108 Z2274 108),Z6157,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3321,(R (R Z4370 u93 93) u96 96)⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u86 86),Z4712,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u121 Z1276 121),(R Z5576 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2551 121),Z6889,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3615⟩,⟨⟨Z496,Z4861,Z496,Z496⟩,⟨(R (R Z1603 u93 93) u96 96),Z5732,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2832,(R Z7254 u28 28),Z2832,Z2832⟩,Z3806⟩,⟨⟨(R u7 Z725 7),(R (R Z4988 u78 78) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u71 Z2018 71),Z5821,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),(R Z7591 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4042⟩,⟨⟨Z969,Z5478,Z969,Z969⟩,⟨Z2310,Z6521,Z2310,Z2310⟩,Z3373,(R Z4431 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26439 ok26439)
