import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s41011 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277145) (lf 57349) (lf 57349)) (node (lf 10625473221738958618640) (lf 774704905331245084) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15369674957) (lf 1035927978309894198) (lf 15369674957) (lf 15369674957)) (node (lf 61029942616103) (lf 6494001601647080685604) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 614411) (lf 837755296490422283) (lf 614411) (lf 614411)) (node (lf 57727112241161) (lf 94566053412904) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385855918090) (lf 109959619477576) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1630361895557480490) (lf 1044939579503476798) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7674638256168252833928) (lf 12482723847) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226791) (lf 128650914381864) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 983152) (lf 1728595) (lf 1728595)) (lf 7986667575)) (node (node (lf 14563877001) (lf 10200875032) (lf 14563877001) (lf 14563877001)) (node (lf 104466155454618) (lf 102262098051124) (lf 104466155454618) (lf 104466155454618)) (node (lf 977398781112287384) (lf 8559982881516640485388) (lf 977398781112287384) (lf 977398781112287384)) (lf 3260711))) (node (node (node (lf 1597573) (lf 3424613) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 8633895967397272535068) (lf 2886000675) (lf 2886000675)) (node (lf 127007083520195) (lf 117660227125306) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143526599) (lf 7674755351953225105444) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 95118293049477) (lf 327691) (lf 95118293049477) (lf 95118293049477)) (node (lf 102815948431523) (lf 900822184887795752) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679437) (lf 112158240014412) (lf 1679437) (lf 1679437)) (node (lf 69826572574767) (lf 7969930297422576746566) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29139004497941) (lf 14227767307) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702701) (lf 94566456131628) (lf 11879702701) (lf 11879702701)) (node (lf 186922882998354) (lf 8559955857719852957704) (lf 186922882998354) (lf 186922882998354)) (lf 3227907)) (node (node (lf 120407194837147) (lf 837753101628162072) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216672799) (lf 1035944469373550644) (lf 69823216672799) (lf 69823216672799)) (node (lf 122060489179290) (lf 8560145011103226118156) (lf 122060489179290) (lf 122060489179290)) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (node (lf 55528894341157) (lf 116558702215196) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964745) (lf 1035930176393625658) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273498697) (lf 972878685722574886) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187979) (lf 94566456066059) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 109958679560232) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 1053958869493825620) (lf 7449747535) (lf 7449747535)) (lf 1076488969238724782)) (node (node (lf 954848893111279762) (lf 15704342539) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 34638307680295) (lf 112161729380396) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610110881991) (lf 855785093397463048) (lf 122610110881991) (lf 122610110881991)) (lf 3195149)) (node (node (lf 18143888187405) (lf 10201464856) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564849) (lf 15704342580) (lf 1564849) (lf 1564849)) (node (lf 122610177917086) (lf 7969759133148945661972) (lf 122610177917086) (lf 122610177917086)) (lf 3227975))) (node (node (node (lf 79791760533807327459983364) (lf 3473785) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811084653856798556166) (lf 1026906484464451612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502125705) (lf 128656283091016) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129453998121) (lf 891813892698193962) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2214731785) (lf 126453166161972) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 119854284357672) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 14630715482) (lf 16040845519) (lf 16040845519)) (lf 2023635)) (node (node (lf 117659959230610) (lf 128652189499498) (lf 117659959230610) (lf 117659959230610)) (node (lf 16577388711) (lf 1026915281094344748) (lf 16577388711) (lf 16577388711)) (node (lf 48934106603545) (lf 6051198665889813790732) (lf 48934106603545) (lf 48934106603545)) (lf 3162395)) (node (node (lf 6375612447) (lf 10469310492) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 102266795671606) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 8781695095570539806740) (lf 15772442819) (lf 15772442819)) (lf 3178833)))) (node (node (node (node (lf 548869) (lf 3440987) (lf 548869) (lf 548869)) (node (lf 1297054836503805968) (lf 900805692213329948) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1026937276964864194) (lf 100064014762038) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 61029808136231) (lf 8781397866791225835556) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 1026906486276390940) (lf 1663115) (lf 1663115)) (node (lf 57727649128457) (lf 119852807651368) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410282221763) (lf 954875279644983372) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411765419) (lf 936859785516154954) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5570207763) (lf 1053944576715079738) (lf 5570207763) (lf 5570207763)) (node (lf 1450033) (lf 8456699944) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 1035953266674679908) (lf 5839151123) (lf 5839151123)) (lf 135805122822326)) (node (node (lf 119307280490633) (lf 7822194189957278826520) (lf 119307280490633) (lf 119307280490633)) (node (lf 483381) (lf 981894675969933364) (lf 483381) (lf 483381)) (node (lf 52232909905995) (lf 7969732107153134878732) (lf 52232909905995) (lf 52232909905995)) (lf 3162411))) (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 102265050841116) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 981886981401952314) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941351) (lf 8781623046772594769956) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 6346382602072256233604) (lf 128652189450280) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129204361715875) (lf 981886979388424232) (lf 129204361715875) (lf 129204361715875)) (node (lf 1495239061920104460) (lf 119860995244116) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 110621361578709332567834702) (lf 8191291228506517274698) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 46732801122309) (lf 14362435670) (lf 46732801122309) (lf 46732801122309)) (node (lf 3691421747) (lf 819749698637578284) (lf 3691421747) (lf 3691421747)) (node (lf 14564368595) (lf 7969732104954111623176) (lf 14564368595) (lf 14564368595)) (lf 3449251)) (node (node (lf 120409073901723) (lf 112160387203096) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 116556688949300) (lf 12819325111) (lf 12819325111)) (node (lf 69825364451415) (lf 7453178241490100633620) (lf 69825364451415) (lf 69825364451415)) (lf 3424567))) (node (node (node (lf 1155205) (lf 3457393) (lf 1155205) (lf 1155205)) (node (lf 94569074278532) (lf 954848890963263516) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874249) (lf 102263038017594) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454243881) (lf 7969849215037097885734) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1302667) (lf 102263909990452) (lf 1302667) (lf 1302667)) (node (lf 11068262641749675245580) (lf 1035940071326973992) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989319) (lf 981902374967394390) (lf 6375989319) (lf 6375989319)) (lf 62129454063665)) (node (node (lf 10671562899) (lf 1138808) (lf 10671562899) (lf 10671562899)) (node (lf 1396180759362289702) (lf 117659287601196) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 16577667287) (lf 1044936277747367944) (lf 16577667287) (lf 16577667287)) (lf 3326221)) (node (node (lf 88521223397525) (lf 1035911485635477528) (lf 88521223397525) (lf 88521223397525)) (node (lf 1515681) (lf 1035953265466703924) (lf 1515681) (lf 1515681)) (node (lf 6913040483) (lf 8560081965106489327636) (lf 6913040483) (lf 6913040483)) (lf 3457353))) (node (node (node (lf 84122371432581) (lf 3219847) (lf 84122371432581) (lf 84122371432581)) (node (lf 127005875298467) (lf 1035913683719208988) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399305) (lf 8486529204579442917448) (lf 14027399305) (lf 14027399305)) (node (lf 15638249700) (lf 8560262121186212380714) (lf 15638249700) (lf 15638249700))) (node (node (lf 5436088337) (lf 9329115188) (lf 5436088337) (lf 5436088337)) (node (lf 4228243499) (lf 15704342568) (lf 4228243499) (lf 4228243499)) (node (lf 62127843418185) (lf 126459138850916) (lf 62127843418185) (lf 62127843418185)) (lf 1728691)) (node (node (lf 18143619751945) (lf 702645108243398680) (lf 18143619751945) (lf 18143619751945)) (node (lf 1531963) (lf 900819985864507444) (lf 1531963) (lf 1531963)) (node (lf 48933972287513) (lf 828743704692031500) (lf 48933972287513) (lf 48933972287513)) (lf 3293467)) (node (node (lf 10805829787) (lf 85769423487004) (lf 10805829787) (lf 10805829787)) (node (lf 13758963907) (lf 112162400469046) (lf 13758963907) (lf 13758963907)) (node (lf 195720049893474) (lf 828753601236353050) (lf 195720049893474) (lf 195720049893474)) (lf 3293521)))) (node (node (node (node (lf 548875) (lf 3211615) (lf 548875) (lf 548875)) (node (lf 88521223381137) (lf 10469408796) (lf 88521223381137) (lf 88521223381137)) (node (lf 1026937276964814980) (lf 8633977048683239768122) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 128108608643271) (lf 7969786163542802956324) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 81000833945388945089052676) (lf 85771236081692) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 128649974415400) (lf 1400875) (lf 1400875)) (node (lf 129206509461699) (lf 981896876469731404) (lf 129206509461699) (lf 129206509461699)) (node (lf 130857655943338) (lf 1071971072872398928) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14161191059) (lf 102263037575179) (lf 14161191059) (lf 14161191059)) (node (lf 62125695672361) (lf 954857684640104492) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916691) (lf 126452293894246) (lf 14295916691) (lf 14295916691)) (lf 206716307046488)) (node (node (lf 119309428007049) (lf 1053925882802372632) (lf 119309428007049) (lf 119309428007049)) (node (lf 434205) (lf 109959216431156) (lf 434205) (lf 434205)) (node (lf 1558297154224209946) (lf 7969759128750899150860) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3309867))) (node (node (node (lf 1089541) (lf 3391851) (lf 1089541) (lf 1089541)) (node (lf 15235080355) (lf 837755300114546716) (lf 15235080355) (lf 15235080355)) (node (lf 1035945575462789314) (lf 12483166266) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9076870068535266394278) (lf 8560054953404329705510) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 253969) (lf 9329115176) (lf 253969) (lf 253969)) (node (lf 8633859947400709554314) (lf 1053944574500093992) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082829) (lf 126458065109076) (lf 114912724082829) (lf 114912724082829)) (node (lf 110621361574202983892762670) (lf 8781695125257353756746) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 117108257235091) (lf 14630871130) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388627) (lf 102266124582956) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 828753600028393480) (lf 1761367) (lf 1761367)) (lf 3383707)) (node (node (lf 8043618172539944263818) (lf 954846691403137048) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819292319) (lf 117656200593460) (lf 12819292319) (lf 12819292319)) (node (lf 12913288357382577569822) (lf 7453205263087864905748) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3162431))) (node (node (node (lf 73735) (lf 3391859) (lf 73735) (lf 73735)) (node (lf 1026915284114751620) (lf 963856090620674076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027399367) (lf 954873079682203720) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642341) (lf 8781559997477323096102) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695903) (lf 112159514787892) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 14227767336) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 14362214486) (lf 14027448519) (lf 14027448519)) (lf 974947)) (node (node (lf 14429708441) (lf 125351842578443) (lf 14429708441) (lf 14429708441)) (node (lf 12819308727) (lf 981879284820557868) (lf 12819308727) (lf 12819308727)) (node (lf 135804653068487) (lf 7674755336560062316552) (lf 135804653068487) (lf 135804653068487)) (lf 3260687)) (node (node (lf 720662262378037388) (lf 83571340410904) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033746499) (lf 1053968763756265524) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 1071957876316946452) (lf 6913024035) (lf 6913024035)) (lf 3244363))) (node (node (node (lf 900803498022609028) (lf 3408255) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 126456052375714) (lf 94561490010152) (lf 126456052375714) (lf 126456052375714)) (node (lf 128107668971721) (lf 8634112164368642523208) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638233288) (lf 8560199074089963962416) (lf 15638233288) (lf 15638233288))) (node (node (lf 11879456909) (lf 1026920779927552054) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 1035953265466703912) (lf 7449600047) (lf 7449600047)) (node (lf 114912858317001) (lf 15301853284) (lf 114912858317001) (lf 114912858317001)) (lf 8121147495)) (node (node (lf 10805780629) (lf 8486204919017992585240) (lf 10805780629) (lf 10805780629)) (node (lf 34638576115755) (lf 100063074762804) (lf 34638576115755) (lf 34638576115755)) (node (lf 12691900403601495359512) (lf 7674512144379207122956) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3244321)) (node (node (lf 1302683) (lf 6862963500321660567580) (lf 1302683) (lf 1302683)) (node (lf 15369609411) (lf 963870383869182006) (lf 15369609411) (lf 15369609411)) (node (lf 195720049893412) (lf 8560027928508030550048) (lf 195720049893412) (lf 195720049893412)) (lf 3424597)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342687) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 725166411895472272) (lf 85769423585308) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 98531217785703672605851654) (lf 8633995063081749282874) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 936849888569327652) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112709673787525) (lf 102263909990440) (lf 112709673787525) (lf 112709673787525)) (node (lf 90068884532267569981440010) (lf 954863182198259752) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634004080183119200394) (lf 128656551526476) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856929895) (lf 1071984267011932264) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013756563) (lf 13422911560) (lf 12013756563) (lf 12013756563)) (node (lf 91882494582086001678942224) (lf 1035922479140732972) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698569923) (lf 5460866824533992112136) (lf 14698569923) (lf 14698569923)) (lf 1720444884563509310)) (node (node (lf 85231410240267290920763402) (lf 100065759117336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705591) (lf 13690830900) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245001371) (lf 891813890684928012) (lf 122610245001371) (lf 122610245001371)) (lf 3211569))) (node (node (node (lf 1409392645) (lf 3244399) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 8486403079600620503068) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 8634103149472806371386) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870067985174806694) (lf 855785095410728998) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385055) (lf 11543085067) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 954873077803057192) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 14228111444) (lf 1695823) (lf 1695823)) (node (lf 131407344877742) (lf 8781695132953935151192) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108257235077) (lf 15301640203) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557187605) (lf 837764096744439852) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038939215151174) (lf 828759097586614280) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260681)) (node (node (lf 18143888236565) (lf 119856968712216) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819308721) (lf 119854821228596) (lf 12819308721) (lf 12819308721)) (node (lf 122610245099679) (lf 8560027921910960783380) (lf 122610245099679) (lf 122610245099679)) (lf 3350935))) (node (node (node (lf 22541129293829) (lf 3375481) (lf 22541129293829) (lf 22541129293829)) (node (lf 56628003282983) (lf 128653330300956) (lf 56628003282983) (lf 56628003282983)) (node (lf 119311039013063) (lf 981894677446475848) (lf 119311039013063) (lf 119311039013063)) (node (lf 66527500738601) (lf 8560289140584953397286) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1140957193) (lf 425991) (lf 1140957193) (lf 1140957193)) (node (lf 95119165653132) (lf 14362001448) (lf 95119165653132) (lf 95119165653132)) (node (lf 14966972619) (lf 125358956118106) (lf 14966972619) (lf 14966972619)) (lf 811059)) (node (node (lf 14429905043) (lf 126453166243942) (lf 14429905043) (lf 14429905043)) (node (lf 12819292339) (lf 11543642156) (lf 12819292339) (lf 12819292339)) (node (lf 9076798002144061571270) (lf 8781623031379431981064) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195157)) (node (node (lf 87971467526284) (lf 837755296490520604) (lf 87971467526284) (lf 87971467526284)) (node (lf 1663171) (lf 128650914381876) (lf 1663171) (lf 1663171)) (node (lf 15369789603) (lf 8560226080294565445652) (lf 15369789603) (lf 15369789603)) (lf 3391821))) (node (node (node (lf 1138699) (lf 10201686040) (lf 1138699) (lf 1138699)) (node (lf 22542605918217) (lf 11543085096) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 1053952271484534856) (lf 1663051) (lf 1663051)) (node (lf 58830516477995) (lf 8781623053369664536624) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14026940553) (lf 100064887177270) (lf 14026940553) (lf 14026940553)) (node (lf 16040468655) (lf 126451354222632) (lf 16040468655) (lf 16040468655)) (node (lf 941365585509941392) (lf 15436071014) (lf 941365585509941392) (lf 941365585509941392)) (lf 8523800663)) (node (node (lf 10805780617) (lf 702645113209454616) (lf 10805780617) (lf 10805780617)) (node (lf 105015911276699) (lf 12482723892) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441666201) (lf 8781316788803793485836) (lf 119311441666201) (lf 119311441666201)) (lf 3227941)) (node (node (lf 1826975) (lf 8043555121041219354652) (lf 1826975) (lf 1826975)) (node (lf 13758963845) (lf 128655075131446) (lf 13758963845) (lf 13758963845)) (node (lf 15638241445) (lf 1044936279357980704) (lf 15638241445) (lf 15638241445)) (lf 3424599))))) (node (node (node (node (node (lf 90117) (lf 3342681) (lf 90117) (lf 90117)) (node (lf 1297054836638056472) (lf 774704905868115996) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 14295867525) (lf 1053942376416755766) (lf 14295867525) (lf 14295867525)) (node (lf 57731273252903) (lf 828753601907441700) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155211) (lf 837755301926486044) (lf 1155211) (lf 1155211)) (node (lf 26940786647049) (lf 94566456066088) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291233317385788735498) (lf 116561923440716) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355938164155175485482) (lf 936857586492899398) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1204243) (lf 12482723851) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 128651317035048) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 1032304) (lf 5839167571) (lf 5839167571)) (lf 16577781975)) (node (node (lf 14564139161) (lf 1053925882802274328) (lf 14564139161) (lf 14564139161)) (node (lf 104466155389082) (lf 102262634922036) (lf 104466155389082) (lf 104466155389082)) (node (lf 119311374549144) (lf 828750301761896460) (lf 119311374549144) (lf 119311374549144)) (lf 3309863))) (node (node (node (lf 1204363) (lf 3457381) (lf 1204363) (lf 1204363)) (node (lf 3422904355) (lf 819740901605031964) (lf 3422904355) (lf 3422904355)) (node (lf 118211393167559) (lf 963872582355566650) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407143526567) (lf 8781559996377811468324) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112710479093893) (lf 125353654517800) (lf 112710479093893) (lf 112710479093893)) (node (lf 129204227498147) (lf 918836583665713192) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921869) (lf 112158642733132) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324327) (lf 8560226107782356140102) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 46731190542357) (lf 14228217940) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686289) (lf 6863008545114027376684) (lf 11879686289) (lf 11879686289)) (node (lf 1531272257522515988) (lf 6125057697579801018376) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3252619)) (node (node (lf 102814874558611) (lf 8043681219631762702360) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732412989545260630046) (lf 1053958868151468084) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 120410617757850) (lf 8560226075896518934540) (lf 120410617757850) (lf 120410617757850)) (lf 3473717))) (node (node (node (lf 1122437) (lf 3375473) (lf 1122437) (lf 1122437)) (node (lf 88255274378863047984037892) (lf 8486457122796149047324) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259986953) (lf 1035930177333149754) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498665) (lf 999900283486847014) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1302673) (lf 100059182432267) (lf 1302673) (lf 1302673)) (node (lf 3020251149) (lf 109959216431144) (lf 3020251149) (lf 3020251149)) (node (lf 5302214727) (lf 116556689178708) (lf 5302214727) (lf 5302214727)) (lf 62129856913489)) (node (node (lf 954846693886673028) (lf 917515) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 65425170161703) (lf 116559775957036) (lf 65425170161703) (lf 65425170161703)) (node (lf 14967054551) (lf 891813890416492552) (lf 14967054551) (lf 14967054551)) (lf 3244301)) (node (node (lf 2214830101) (lf 10201530392) (lf 2214830101) (lf 2214830101)) (node (lf 1564833) (lf 917556) (lf 1564833) (lf 1564833)) (node (lf 122609909481630) (lf 8560054943508725055508) (lf 122609909481630) (lf 122609909481630)) (lf 3260743))) (node (node (node (lf 79791760605864921497911300) (lf 3506553) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120685952419553286) (lf 1026906485001322524) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 128106595147913) (lf 13422690376) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 936849888971980842) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3288473609) (lf 128652189450292) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 119854821228584) (lf 4228259887) (lf 4228259887)) (node (lf 8781650092566125297862) (lf 14630764634) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023603)) (node (node (lf 117659959279768) (lf 128652189565034) (lf 117659959279768) (lf 117659959279768)) (node (lf 9076653869361651925158) (lf 1053936878321745964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882121) (lf 6124985642184786214924) (lf 66526426882121) (lf 66526426882121)) (lf 3195163)) (node (node (lf 4228112411) (lf 1026906483658653724) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 109963377180726) (lf 15235342531) (lf 15235342531)) (node (lf 15772442787) (lf 828750302701420570) (lf 15772442787) (lf 15772442787)) (lf 3211601)))) (node (node (node (node (lf 155655) (lf 3473755) (lf 155655) (lf 155655)) (node (lf 88521357631641) (lf 954848888547082268) (lf 88521357631641) (lf 88521357631641)) (node (lf 954875284611940484) (lf 100064014827574) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 108203214782563847118798918) (lf 7969759141945038684196) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 1053928081825431563) (lf 1155085) (lf 1155085)) (node (lf 10920940892388331929636) (lf 426024) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 129206375243971) (lf 117661435084876) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207851638955) (lf 1044946176573243466) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1220755) (lf 102262098051083) (lf 1220755) (lf 1220755)) (node (lf 26941189365801) (lf 819749693805723692) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150867) (lf 125352379547748) (lf 14430150867) (lf 14430150867)) (lf 1693419988264484952)) (node (node (lf 119309428007061) (lf 94568200896536) (lf 119309428007061) (lf 119309428007061)) (node (lf 483373) (lf 13422362676) (lf 483373) (lf 483373)) (node (lf 52232909840411) (lf 8560027917512914272268) (lf 52232909840411) (lf 52232909840411)) (lf 3195179))) (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 8412553052910864777244) (lf 15235063971) (lf 15235063971)) (node (lf 127008023109831) (lf 125356808634426) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143297191) (lf 8560289139485441769508) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7526974222789667537028) (lf 7516520455) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129205167055019) (lf 12482723880) (lf 129205167055019) (lf 129205167055019)) (node (lf 182524098199564) (lf 8486484175180238897236) (lf 182524098199564) (lf 182524098199564)) (node (lf 110620845065368920025317422) (lf 8560226109981379395658) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 83417800140907063963435012) (lf 1053959969877868630) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959873587) (lf 7379535393577343860780) (lf 3959873587) (lf 3959873587)) (node (lf 14295916693) (lf 8560027915313891016712) (lf 14295916693) (lf 14295916693)) (lf 3482023)) (node (node (lf 120409073868947) (lf 116558433779736) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325103) (lf 14362001460) (lf 12819325103) (lf 12819325103)) (node (lf 69825364451359) (lf 7969687075554907602964) (lf 69825364451359) (lf 69825364451359)) (lf 3522871))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 125355869642914) (lf 954848891365916700) (lf 125355869642914) (lf 125355869642914)) (node (lf 57730333745161) (lf 112163608428616) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755017) (lf 7453376409769309945894) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433739) (lf 109955995041803) (lf 1433739) (lf 1433739)) (node (lf 97318390292645) (lf 1053954470104891432) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 125358687682646) (lf 7449731143) (lf 7449731143)) (lf 1657386792662138960)) (node (node (lf 12282175635) (lf 1032203) (lf 12282175635) (lf 12282175635)) (node (lf 101717107957927) (lf 963864885774172204) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976631495) (lf 7674737322161552801800) (lf 122609976631495) (lf 122609976631495)) (lf 3162383)) (node (node (lf 88521223397517) (lf 1053925884144992280) (lf 88521223397517) (lf 88521223397517)) (node (lf 1450145) (lf 125351842578484) (lf 1450145) (lf 1450145)) (node (lf 7181475939) (lf 936849887495585812) (lf 7181475939) (lf 7181475939)) (lf 3490121))) (node (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (node (lf 127005875364007) (lf 1053928082228723740) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638143177) (lf 1026930673720262728) (lf 15638143177) (lf 15638143177)) (node (lf 128108541542600) (lf 972878686393663536) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5436219409) (lf 8456142859) (lf 5436219409) (lf 5436219409)) (node (lf 7449468971) (lf 917544) (lf 7449468971) (lf 7449468971)) (node (lf 12396576851988690042896) (lf 128658162139236) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 135255098540210)) (node (node (lf 48930482233365) (lf 7379400274593406222360) (lf 48930482233365) (lf 48930482233365)) (node (lf 4228341803) (lf 12214255668) (lf 4228341803) (lf 4228341803)) (node (lf 66526426865689) (lf 7010429357724455305228) (lf 66526426865689) (lf 66526426865689)) (lf 3326235)) (node (node (lf 1319071) (lf 85769960357916) (lf 1319071) (lf 1319071)) (node (lf 14295834819) (lf 116560447045686) (lf 14295834819) (lf 14295834819)) (node (lf 1603338648727339044) (lf 972878684917268506) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3342673)))) (node (node (node (node (lf 286739) (lf 3244383) (lf 286739) (lf 286739)) (node (lf 10805813401) (lf 1026906483658752028) (lf 10805813401) (lf 10805813401)) (node (lf 1026937276964864132) (lf 900822187572265018) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 128108608643239) (lf 8560081973902582349860) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81000834017446539126980612) (lf 85770362912779) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 7516618792) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314800843) (lf 981896877409255500) (lf 129207314800843) (lf 129207314800843)) (node (lf 129207784521898) (lf 999917876880851032) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1269907) (lf 102263910547514) (lf 1269907) (lf 1269907)) (node (lf 62125695672337) (lf 963864884029063212) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698602707) (lf 128650914431082) (lf 14698602707) (lf 14698602707)) (lf 69826438225983)) (node (node (lf 7969822190145161560200) (lf 83570400329752) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 368669) (lf 109959619084340) (lf 368669) (lf 368669)) (node (lf 1558295504352788506) (lf 8560054939110678544396) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326251))) (node (node (node (lf 872488965) (lf 3441003) (lf 872488965) (lf 872488965)) (node (lf 12013887651) (lf 837755300651417628) (lf 12013887651) (lf 12013887651)) (node (lf 1035945575865450695) (lf 12483231802) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 8781695141208057757862) (lf 828759099599880230) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 647185) (lf 8456044555) (lf 647185) (lf 647185)) (node (lf 8633913991695816810634) (lf 102262098051112) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13758980237) (lf 128657088397396) (lf 13758980237) (lf 13758980237)) (node (lf 131407411994831) (lf 8560262142076933308496) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 117108525670547) (lf 119856096477274) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824099) (lf 8486340038001930223660) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 7969741112153366380552) (lf 52232775721031) (lf 52232775721031)) (lf 3178761)) (node (node (lf 8043618171440365453450) (lf 954846691940007960) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911309487) (lf 14630469684) (lf 105015911309487) (lf 105015911309487)) (node (lf 12913288357382309134366) (lf 7969714097152671875092) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3244351))) (node (node (node (lf 319495) (lf 3424627) (lf 319495) (lf 319495)) (node (lf 125355869642884) (lf 119857237147676) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564270279) (lf 117661166649416) (lf 14564270279) (lf 14564270279)) (node (lf 62129454227529) (lf 8560226090190170095654) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1695919) (lf 116553870114827) (lf 1695919) (lf 1695919)) (node (lf 792728653582860428) (lf 116555749425192) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966989007) (lf 14362280022) (lf 14966989007) (lf 14966989007)) (lf 974931)) (node (node (lf 14429905049) (lf 125353654616164) (lf 14429905049) (lf 14429905049)) (node (lf 12416639143) (lf 125355869110316) (lf 12416639143) (lf 12416639143)) (node (lf 14967038151) (lf 7969930263337716285448) (lf 14967038151) (lf 14967038151)) (lf 3293455)) (node (node (lf 87971467575444) (lf 774704900767809564) (lf 87971467575444) (lf 87971467575444)) (node (lf 5570617411) (lf 126451354222644) (lf 5570617411) (lf 5570617411)) (node (lf 15504023779) (lf 7674755343157132083220) (lf 15504023779) (lf 15504023779)) (lf 3260747))) (node (node (node (lf 109960827576452) (lf 3441023) (lf 109960827576452) (lf 109960827576452)) (node (lf 126456052433063) (lf 837764092583575592) (lf 126456052433063) (lf 126456052433063)) (node (lf 128107132035209) (lf 1035937872975020104) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 7969930285327948841008) (lf 1925227) (lf 1925227))) (node (node (lf 14026940557) (lf 1035927979182309430) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 125351842578472) (lf 11879702699) (lf 11879702699)) (node (lf 114912724066449) (lf 128658296356966) (lf 114912724066449) (lf 114912724066449)) (lf 8121147479)) (node (node (lf 10268876937) (lf 8633778871607937433624) (lf 10268876937) (lf 10268876937)) (node (lf 34638576050203) (lf 100064014286900) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900403601361141784) (lf 7969660049559096819724) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3277089)) (node (node (lf 12819095707) (lf 7379472334386467536924) (lf 12819095707) (lf 12819095707)) (node (lf 15369674947) (lf 119858981978166) (lf 15369674947) (lf 15369674947)) (node (lf 15638241507) (lf 828753601639006240) (lf 15638241507) (lf 15638241507)) (lf 3490133)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 85769960456220) (lf 1335331) (lf 1335331)) (node (lf 98531217821732469624815622) (lf 918836586618650682) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288199) (lf 972878685588357156) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 95118293082253) (lf 109960491499560) (lf 95118293082253) (lf 95118293082253)) (node (lf 96218878664867) (lf 963870381587218472) (lf 96218878664867) (lf 96218878664867)) (node (lf 8634058124478226456714) (lf 13691125836) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826572574827) (lf 8560262132181328658494) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14161240211) (lf 109960491827272) (lf 14161240211) (lf 14161240211)) (node (lf 11216124826914795126800) (lf 1053936877918650412) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569875) (lf 828739306377019400) (lf 14698569875) (lf 14698569875)) (lf 3162371)) (node (node (lf 85232590831888008332066826) (lf 8043618169236979400728) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216705583) (lf 112157702848564) (lf 69823216705583) (lf 69823216705583)) (node (lf 120410684874907) (lf 936849886958714892) (lf 120410684874907) (lf 120410684874907)) (lf 3244337))) (node (node (node (lf 2483134469) (lf 3260783) (lf 2483134469) (lf 2483134469)) (node (lf 29140078370853) (lf 8633977032190565351452) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874311) (lf 1026922977138868282) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 891813892429758502) (lf 1908841) (lf 1908841))) (node (node (lf 647199) (lf 1053936877918584843) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 13422362664) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 1035944470044786772) (lf 5436465227) (lf 5436465227)) (lf 1076488969238724782)) (node (node (lf 117108525670533) (lf 15435874311) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557072917) (lf 837764097147093036) (lf 3557072917) (lf 3557072917)) (node (lf 12618104422856315822162) (lf 7969786148149640167432) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3293449)) (node (node (lf 18143888236557) (lf 125354526933016) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819308705) (lf 119855223881780) (lf 12819308705) (lf 12819308705)) (node (lf 122610177982670) (lf 6494001592850987663380) (lf 122610177982670) (lf 122610177982670)) (lf 3547567))) (node (node (node (lf 22541666230281) (lf 3408249) (lf 22541666230281) (lf 22541666230281)) (node (lf 56628540153895) (lf 10469900316) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107132035271) (lf 981894677983346760) (lf 128107132035271) (lf 128107132035271)) (node (lf 57731139051561) (lf 8781695105466144456742) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 2214731789) (lf 425995) (lf 2214731789) (lf 2214731789)) (node (lf 96768634421388) (lf 14630469672) (lf 96768634421388) (lf 96768634421388)) (node (lf 16040714443) (lf 126458467762266) (lf 16040714443) (lf 16040714443)) (lf 679987)) (node (node (lf 14429905055) (lf 126453166309478) (lf 14429905055) (lf 14429905055)) (node (lf 12282388647) (lf 11543707692) (lf 12282388647) (lf 12282388647)) (node (lf 1777753) (lf 8781695088973470040072) (lf 1777753) (lf 1777753)) (lf 3227925)) (node (node (lf 1302559) (lf 900805692213231644) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 8053981236) (lf 1728707) (lf 1728707)) (node (lf 15772475619) (lf 8191327227616722354196) (lf 15772475619) (lf 15772475619)) (lf 3440973))) (node (node (node (lf 106507) (lf 83571339624459) (lf 106507) (lf 106507)) (node (lf 57727112241189) (lf 1026915279751708712) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829979623499) (lf 1053952272424058952) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098570) (lf 8560289146082511536176) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 11879587985) (lf 100064887242806) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 126451891093544) (lf 11745452199) (lf 11745452199)) (node (lf 114912791199888) (lf 15704391786) (lf 114912791199888) (lf 114912791199888)) (lf 8523800631)) (node (node (lf 12416458905) (lf 837753097467265048) (lf 12416458905) (lf 12416458905)) (node (lf 105015911211163) (lf 1026922976333217844) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311307448473) (lf 828747003226963980) (lf 119311307448473) (lf 119311307448473)) (lf 3162407)) (node (node (lf 14966841503) (lf 94568469331996) (lf 14966841503) (lf 14966841503)) (node (lf 15369674953) (lf 12214730806) (lf 15369674953) (lf 15369674953)) (node (lf 127558718603428) (lf 7674755349754201849888) (lf 127558718603428) (lf 127558718603428)) (lf 3490135))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 155653) (lf 155653)) (node (lf 1297054836638056464) (lf 774704906270769180) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 15369609349) (lf 1053942376819408950) (lf 15369609349) (lf 15369609349)) (node (lf 61029808365639) (lf 7969741127546529169444) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1269899) (lf 900805696709787676) (lf 1269899) (lf 1269899)) (node (lf 57727649128485) (lf 102258474123304) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410416455883) (lf 8486457149184428113996) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411962059) (lf 1044943977549987910) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1812111379) (lf 12483387450) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 8053981224) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 1032312) (lf 6107603027) (lf 6107603027)) (lf 16577781943)) (node (node (lf 88520954912905) (lf 83570400231448) (lf 88520954912905) (lf 88520954912905)) (node (lf 102816283967642) (lf 102263037575220) (lf 102816283967642) (lf 102816283967642)) (node (lf 119311240331416) (lf 7453205258689818394636) (lf 119311240331416) (lf 119311240331416)) (lf 3326247))) (node (node (node (lf 1335435) (lf 3506533) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 819740902544556060) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 119859250413626) (lf 127007486189767) (lf 127007486189767)) (node (lf 127008828350631) (lf 8560226089090658467876) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112711552835717) (lf 126453166161960) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167038635) (lf 954865381221548072) (lf 129205167038635) (lf 129205167038635)) (node (lf 182524299550794) (lf 117661971955796) (lf 182524299550794) (lf 182524299550794)) (node (lf 61030076833839) (lf 8781587036667273412678) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 46732801155093) (lf 116557561659476) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318457409680) (lf 100067101294636) (lf 97318457409680) (lf 97318457409680)) (node (lf 186922681647124) (lf 6493992579054663139336) (lf 186922681647124) (lf 186922681647124)) (lf 3318163)) (node (node (lf 120407060603027) (lf 109961363914776) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732696719070564040734) (lf 116555749425204) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 999919527894007962) (lf 8560262104693537964044) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522869))) (node (node (node (lf 10000375941) (lf 3408241) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 8634031075386093895708) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333810761) (lf 1053944574903140410) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642343) (lf 1044936279760633894) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1433745) (lf 100064886702132) (lf 1433745) (lf 1433745)) (node (lf 26941055082509) (lf 109959619084328) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 119861129461846) (lf 6375989323) (lf 6375989323)) (lf 62129856913457)) (node (node (lf 954848892909928580) (lf 983047) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512784544503578662) (lf 954857686519414828) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804250415303) (lf 936849886690279432) (lf 135804250415303) (lf 135804250415303)) (lf 3260685)) (node (node (lf 2214830093) (lf 10201579544) (lf 2214830093) (lf 2214830093)) (node (lf 12416589985) (lf 983092) (lf 12416589985) (lf 12416589985)) (node (lf 1004422578034032798) (lf 828759098391920660) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3293511))) (node (node (node (lf 79791760605869319544422404) (lf 3539321) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88859811120685952352403462) (lf 1026906485403975708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564335817) (lf 13422755912) (lf 14564335817) (lf 14564335817)) (node (lf 128108608659657) (lf 972878685991010346) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5435957257) (lf 7516618763) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 15301640232) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 1053962167089184858) (lf 1712209) (lf 1712209)) (lf 1859795)) (node (node (lf 117659959279762) (lf 128651317035019) (lf 117659959279762) (lf 117659959279762)) (node (lf 12416639129) (lf 94566456688684) (lf 12416639129) (lf 12416639129)) (node (lf 66526426882073) (lf 6272559594774731063308) (lf 66526426882073) (lf 66526426882073)) (lf 3244315)) (node (node (lf 6375596059) (lf 1035913683047612444) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 900819988549009462) (lf 14161633475) (lf 14161633475)) (node (lf 8634112179769926238370) (lf 7453205266386399789082) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244369)))) (node (node (node (node (lf 548871) (lf 3490139) (lf 548871) (lf 548871)) (node (lf 10805829789) (lf 963856087936040988) (lf 10805829789) (lf 10805829789)) (node (lf 1026932878649868420) (lf 109963645616186) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 108203214782563847118798886) (lf 8560054952304818077732) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 42334217805837) (lf 85769423388683) (lf 42334217805837) (lf 42334217805837)) (node (lf 10920940888539839889416) (lf 125351036878888) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 129207314784459) (lf 119860458373196) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857656139978) (lf 972891881070067792) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 10403094675) (lf 102263910432826) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688745) (lf 837764092583641132) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698586323) (lf 1053968764695822438) (lf 14698586323) (lf 14698586323)) (lf 206716307161192)) (node (node (lf 101715631349897) (lf 10200973336) (lf 101715631349897) (lf 101715631349897)) (node (lf 483357) (lf 1035937872303685684) (lf 483357) (lf 483357)) (node (lf 1558297154224275530) (lf 828753600296828940) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244331))) (node (node (node (lf 1597603) (lf 3457383) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 8486340029205837201436) (lf 11476983971) (lf 11476983971)) (node (lf 963883583378350274) (lf 126456320278586) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 135805189808295) (lf 8781695104366632828964) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7527046280383705464964) (lf 7516520459) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129205167022243) (lf 1026922976333217832) (lf 129205167022243) (lf 129205167022243)) (node (lf 182524299550732) (lf 981901274516242516) (lf 182524299550732) (lf 182524299550732)) (node (lf 110621361578709332567638062) (lf 8560262138778398425162) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 83418980732527781374738436) (lf 117657073287254) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550856883) (lf 7527109346167288709164) (lf 12550856883) (lf 12550856883)) (node (lf 14564368533) (lf 8781388844198808289288) (lf 14564368533) (lf 14564368533)) (lf 3514795)) (node (node (lf 6862900449933387776138) (lf 8486457120597125791768) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325087) (lf 1035945568885194804) (lf 12819325087) (lf 12819325087)) (node (lf 12913288357382577635406) (lf 8559982885914686996500) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3391803))) (node (node (node (lf 1220741) (lf 3506545) (lf 1220741) (lf 1220741)) (node (lf 1026915284114751620) (lf 117658213859356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101532535098593321030) (lf 116561655005256) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 66527500754985) (lf 7674737338654227218470) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1695883) (lf 112155286732807) (lf 1695883) (lf 1695883)) (node (lf 97318390292621) (lf 112158239719464) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 126458199326806) (lf 7449862223) (lf 7449862223)) (lf 1657386792662138928)) (node (node (lf 14429659283) (lf 1035953267949748324) (lf 14429659283) (lf 14429659283)) (node (lf 12416639155) (lf 963864886713696300) (lf 12416639155) (lf 12416639155)) (node (lf 14967038163) (lf 7969885227341442498568) (lf 14967038163) (lf 14967038163)) (lf 3211535)) (node (node (lf 86322065875085) (lf 83570937692184) (lf 86322065875085) (lf 86322065875085)) (node (lf 104465954111648) (lf 125352379449396) (lf 104465954111648) (lf 104465954111648)) (node (lf 7181492323) (lf 972878684514615316) (lf 7181492323) (lf 7181492323)) (lf 3162443))) (node (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (node (lf 100067236438178) (lf 1053928083168247836) (lf 100067236438178) (lf 100067236438178)) (node (lf 14564270217) (lf 1026930674257133640) (lf 14564270217) (lf 14564270217)) (node (lf 128108541542600) (lf 1044936280431722544) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9731940489) (lf 918834384642424839) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 983080) (lf 4228243495) (lf 4228243495)) (node (lf 101553901283135817486237712) (lf 15301738596) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2023543)) (node (node (lf 48929945329673) (lf 7526974227183351070744) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228341787) (lf 1035927976698888244) (lf 4228341787) (lf 4228341787)) (node (lf 66526426767385) (lf 7305577262904345001996) (lf 66526426767385) (lf 66526426767385)) (lf 3178785)) (node (node (lf 12819112095) (lf 85770363011100) (lf 12819112095) (lf 12819112095)) (node (lf 15369576643) (lf 117659958689846) (lf 15369576643) (lf 15369576643)) (node (lf 1603338648727339044) (lf 1044936278955327514) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3375445)))) (node (node (node (node (lf 548883) (lf 3277151) (lf 548883) (lf 548883)) (node (lf 10805813393) (lf 1035913683047710748) (lf 10805813393) (lf 10805813393)) (node (lf 1630279) (lf 900822188109135930) (lf 1630279) (lf 1630279)) (node (lf 135805726957799) (lf 8781442902787499622436) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 81000834017453136398098442) (lf 3489988619) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90068884478223274941366282) (lf 8053489704) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314768067) (lf 125358016593996) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071985919098699946) (lf 1044953873154637912) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1466515) (lf 13422362631) (lf 1466515) (lf 1466515)) (node (lf 62125695639569) (lf 981879282806980652) (lf 62125695639569) (lf 62125695639569)) (node (lf 14430134467) (lf 128651317149802) (lf 14430134467) (lf 14430134467)) (lf 1720444884563640414)) (node (node (lf 1269787) (lf 83570937200664) (lf 1269787) (lf 1269787)) (node (lf 1423169371576303644) (lf 954875276826345524) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 122610245066955) (lf 7969786150348663422988) (lf 122610245066955) (lf 122610245066955)) (lf 3391789))) (node (node (node (lf 1409359877) (lf 3457387) (lf 1409359877) (lf 1409359877)) (node (lf 15235113123) (lf 837755301054070812) (lf 15235113123) (lf 15235113123)) (node (lf 1035945575865442498) (lf 12483280954) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9076843046387410583718) (lf 7969786164642314584102) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 385035) (lf 94567328546860) (lf 385035) (lf 385035)) (node (lf 8633913990596238000266) (lf 102262634922024) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027432077) (lf 14227996756) (lf 14027432077) (lf 14027432077)) (node (lf 131407411994799) (lf 8781623070961850581072) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 86321931657349) (lf 119855223881739) (lf 86321931657349) (lf 86321931657349)) (node (lf 12550824083) (lf 8633913990591875072044) (lf 12550824083) (lf 12550824083)) (node (lf 52232641470535) (lf 8560036922513145774088) (lf 52232641470535) (lf 52232641470535)) (lf 3211529)) (node (node (lf 8043618172539877081226) (lf 954846692342661144) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911309471) (lf 1035947767908483124) (lf 105015911309471) (lf 105015911309471)) (node (lf 105785658223678075989245982) (lf 8560009907512451268628) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3277119))) (node (node (node (lf 581639) (lf 3506547) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 125354795368476) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 119860189937736) (lf 15638012103) (lf 15638012103)) (node (lf 62129454227497) (lf 8781587019075087368230) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 927837191354318986) (lf 119852807651339) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 96768634470564) (lf 116556286296104) (lf 96768634470564) (lf 96768634470564)) (node (lf 16040730831) (lf 14362329174) (lf 16040730831) (lf 16040730831)) (lf 974899)) (node (node (lf 12282224787) (lf 125352782102539) (lf 12282224787) (lf 12282224787)) (node (lf 16577405111) (lf 126455380754476) (lf 16577405111) (lf 16577405111)) (node (lf 16577716439) (lf 8560226073697495678984) (lf 16577716439) (lf 16577716439)) (lf 3326223)) (node (node (lf 87971467575436) (lf 85765396955164) (lf 87971467575436) (lf 87971467575436)) (node (lf 6644359235) (lf 126451891093556) (lf 6644359235) (lf 6644359235)) (node (lf 15772459235) (lf 8560199058696801173524) (lf 15772459235) (lf 15772459235)) (lf 3342667))) (node (node (node (lf 109961364447364) (lf 3473791) (lf 109961364447364) (lf 109961364447364)) (node (lf 1035927981531652258) (lf 900814488306286632) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128107668906121) (lf 1035937873511891016) (lf 128107668906121) (lf 128107668906121)) (node (lf 61030076801099) (lf 8560226095687728234544) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10805715081) (lf 1053942375476805643) (lf 10805715081) (lf 10805715081)) (node (lf 11879702695) (lf 125352379449384) (lf 11879702695) (lf 11879702695)) (node (lf 114912791199944) (lf 15435956326) (lf 114912791199944) (lf 114912791199944)) (lf 8121147447)) (node (node (lf 12416393365) (lf 702645112269930520) (lf 12416393365) (lf 12416393365)) (node (lf 11584834533905444192282) (lf 900822184887795764) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 119311441764553) (lf 8191020978444014092300) (lf 119311441764553) (lf 119311441764553)) (lf 3293473)) (node (node (lf 14966579355) (lf 7822194192156302082076) (lf 14966579355) (lf 14966579355)) (node (lf 14295867593) (lf 125356540198966) (lf 14295867593) (lf 14295867593)) (node (lf 128108474425509) (lf 8560081971703559094304) (lf 128108474425509) (lf 128108474425509)) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 85770363109404) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 116560715481146) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805324288167) (lf 1044936279626416164) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112710479126669) (lf 119856096297000) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816082665643) (lf 12214255656) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058123378647646346) (lf 13691191372) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826572574823) (lf 8560199086184591867974) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1220629) (lf 112157702848523) (lf 1220629) (lf 1220629)) (node (lf 11216124826914795094032) (lf 94565516607532) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8043744303020015894674) (lf 6124985639985762959368) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3187075)) (node (node (lf 85232590957989897410068490) (lf 102264782405656) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705567) (lf 112158642372660) (lf 69823216705567) (lf 69823216705567)) (node (lf 122060489244874) (lf 972878683977744396) (lf 122060489244874) (lf 122060489244874)) (lf 3309873))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 55528357437477) (lf 900805694897848348) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453641) (lf 1026922977675739194) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129454243941) (lf 909828290939273254) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 647215) (lf 94565516541963) (lf 647215) (lf 647215)) (node (lf 3288703019) (lf 1026930672914726952) (lf 3288703019) (lf 3288703019)) (node (lf 5436465223) (lf 1035944470984310868) (lf 5436465223) (lf 5436465223)) (lf 131407344681134)) (node (node (lf 702645114753925252) (lf 15435874315) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1387137825643986964) (lf 109962706092076) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311441748167) (lf 8560081958509419560968) (lf 119311441748167) (lf 119311441748167)) (lf 3326217)) (node (node (lf 15944730714125) (lf 126454038577176) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564857) (lf 15301640244) (lf 1564857) (lf 1564857)) (node (lf 1004422578034032798) (lf 828753600833699860) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3162439))) (node (node (node (lf 40134926082057) (lf 3424633) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540203047) (lf 10469965852) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455614601) (lf 125357748158536) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642313) (lf 7969786166841337839658) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3288473613) (lf 1138740) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 1035947767908483112) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 128657491050586) (lf 14966972615) (lf 14966972615)) (lf 1666396739890462770)) (node (node (lf 100066162573458) (lf 126453166358630) (lf 100066162573458) (lf 100066162573458)) (node (lf 12819292327) (lf 11543756844) (lf 12819292327) (lf 12819292327)) (node (lf 48934106603593) (lf 5682263784414951669772) (lf 48934106603593) (lf 48934106603593)) (lf 3277077)) (node (node (lf 2214846491) (lf 954848888546983964) (lf 2214846491) (lf 2214846491)) (node (lf 1859779) (lf 8456699956) (lf 1859779) (lf 1859779)) (node (lf 15504007363) (lf 8560262109091584475156) (lf 15504007363) (lf 15504007363)) (lf 3457357))) (node (node (node (lf 221195) (lf 85771235426332) (lf 221195) (lf 221195)) (node (lf 26940786663433) (lf 1053936877918584872) (lf 26940786663433) (lf 26940786663433)) (node (lf 99739700883462732043010058) (lf 109959216758856) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545429098538) (lf 8781695110963702595632) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14027071633) (lf 100064014286859) (lf 14027071633) (lf 14027071633)) (node (lf 12819226795) (lf 126452293746728) (lf 12819226795) (lf 12819226795)) (node (lf 114912791167120) (lf 15704457322) (lf 114912791167120) (lf 114912791167120)) (lf 7986798679)) (node (node (lf 14563942553) (lf 954846689523728408) (lf 14563942553) (lf 14563942553)) (node (lf 102816351084699) (lf 1035930175722176564) (lf 102816351084699) (lf 102816351084699)) (node (lf 119311374647496) (lf 7453178237092054122508) (lf 119311374647496) (lf 119311374647496)) (lf 3211559)) (node (node (lf 1318945) (lf 8486276978811053899804) (lf 1318945) (lf 1318945)) (node (lf 14295834757) (lf 12214796342) (lf 14295834757) (lf 14295834757)) (node (lf 1892455) (lf 8560226086891635212320) (lf 1892455) (lf 1892455)) (lf 3178841))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 286725) (lf 286725)) (node (lf 1297054836638023696) (lf 837755296490618908) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 15369674885) (lf 100063612108854) (lf 15369674885) (lf 15369674885)) (node (lf 65428391780423) (lf 8560036937906308562980) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1400971) (lf 981870490002604060) (lf 1400971) (lf 1400971)) (node (lf 57727112224777) (lf 116553870114856) (lf 57727112224777) (lf 57727112224777)) (node (lf 129206509478091) (lf 954875278705459276) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411962027) (lf 1071965575314260038) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3422724115) (lf 1026922976333217803) (lf 3422724115) (lf 3422724115)) (node (lf 8781505959783715651750) (lf 8456634408) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 1035953266137808996) (lf 6107619411) (lf 6107619411)) (lf 16577650871)) (node (node (lf 101715094446217) (lf 774702702281457688) (lf 101715094446217) (lf 101715094446217)) (node (lf 855786745484361882) (lf 954873077803057204) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1794139) (lf 7969714092754625363980) (lf 1794139) (lf 1794139)) (lf 3457321))) (node (node (node (lf 1597579) (lf 3359079) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 7379535384781250838556) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 981886980865081402) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805726941383) (lf 8560262117887677497380) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552966797) (lf 128649974317067) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082649251) (lf 963872580610506792) (lf 102816082649251) (lf 102816082649251)) (node (lf 1495239061920104460) (lf 963886876543598676) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826438291503) (lf 8560262136579375169606) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801187861) (lf 116556688949259) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 819749697698054188) (lf 1466419) (lf 1466419)) (node (lf 186922882998292) (lf 828752500516749320) (lf 186922882998292) (lf 186922882998292)) (lf 3350935)) (node (node (lf 120409073885339) (lf 900803495874592792) (lf 120409073885339) (lf 120409073885339)) (node (lf 96114251522628260181950494) (lf 116556286296116) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1826911) (lf 828747003763834900) (lf 1826911) (lf 1826911)) (lf 3359031))) (node (node (node (lf 11074117765) (lf 3441009) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 954848890426392604) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852041) (lf 1053944575440011322) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129454243913) (lf 1071957877524906022) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1695889) (lf 102258474123275) (lf 1695889) (lf 1695889)) (node (lf 3288702989) (lf 13690830888) (lf 3288702989) (lf 3288702989)) (node (lf 7449731147) (lf 981902374027870294) (lf 7449731147) (lf 7449731147)) (lf 62129856716849)) (node (node (lf 954848893111279748) (lf 983051) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1396180759832092722) (lf 954857687056285740) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 14564384967) (lf 972878683709308936) (lf 14564384967) (lf 14564384967)) (lf 3293453)) (node (node (lf 1946329101) (lf 1035911485232824344) (lf 1946329101) (lf 1946329101)) (node (lf 1515697) (lf 1032244) (lf 1515697) (lf 1515697)) (node (lf 1859683) (lf 7969786154746709934100) (lf 1859683) (lf 1859683)) (lf 3342663))) (node (node (node (lf 79791760605869320014209030) (lf 3187075) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 100617059360931) (lf 8634112140179386712092) (lf 100617059360931) (lf 100617059360931)) (node (lf 15638077641) (lf 13422805064) (lf 15638077641) (lf 15638077641)) (node (lf 128108541542600) (lf 1044936280029069354) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3288604689) (lf 9329049652) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 15435874344) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434573) (lf 119855224127578) (lf 62127843434573) (lf 62127843434573)) (lf 1859763)) (node (node (lf 1253401) (lf 6346382606463792283672) (lf 1253401) (lf 1253401)) (node (lf 12416630936) (lf 837769590141796404) (lf 12416630936) (lf 12416630936)) (node (lf 66526426865737) (lf 6493920523659648335884) (lf 66526426865737) (lf 66526426865737)) (lf 3277083)) (node (node (lf 6375858207) (lf 1053928081825529884) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 900819989488533558) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 7969714100451206758426) (lf 1876069) (lf 1876069)) (lf 3260753)))) (node (node (node (node (lf 286731) (lf 3162463) (lf 286731) (lf 286731)) (node (lf 10805829785) (lf 981870486713958428) (lf 10805829785) (lf 10805829785)) (node (lf 1026937276696379524) (lf 8412616119798322495546) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 131407277777123) (lf 828759099465662500) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 80999653353768227677749252) (lf 85771236016156) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10920940892388331913224) (lf 126450682724392) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 120410416439491) (lf 8634058123372137234508) (lf 120410416439491) (lf 120410416439491)) (node (lf 130857656139946) (lf 1044949475108126800) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 12013707411) (lf 102263910498362) (lf 12013707411) (lf 12013707411)) (node (lf 26941055115281) (lf 900814488306352172) (lf 26941055115281) (lf 26941055115281)) (node (lf 14295916739) (lf 126451891175526) (lf 14295916739) (lf 14295916739)) (lf 206716307161176)) (node (node (lf 119307817394313) (lf 1035911484024455192) (lf 119307817394313) (lf 119307817394313)) (node (lf 434221) (lf 109958679560244) (lf 434221) (lf 434221)) (node (lf 1558297154224275482) (lf 828755799320117260) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260715))) (node (node (node (lf 873787397950750852) (lf 3359083) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12013854883) (lf 8633913981795782049820) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177416278210) (lf 128655343566906) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 9076870068535266394310) (lf 828755801064947750) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7527046286980775231620) (lf 9329049640) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6862972516324592599178) (lf 1035930175722176552) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027432139) (lf 125358553464916) (lf 14027432139) (lf 14027432139)) (node (lf 110621361578709332299202606) (lf 8560289160376162697290) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 86321931657363) (lf 117657073336406) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388643) (lf 7822257251347178405932) (lf 12282388643) (lf 12282388643)) (node (lf 118761551708308) (lf 6494001586253917896712) (lf 118761551708308) (lf 118761551708308)) (lf 3547567)) (node (node (lf 8043492070650799079562) (lf 8634031073187070640152) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819292335) (lf 117655261069364) (lf 12819292335) (lf 12819292335)) (node (lf 12913148743045081579550) (lf 828750302298767380) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3178813))) (node (node (node (lf 1351813) (lf 3359091) (lf 1351813) (lf 1351813)) (node (lf 125355399856260) (lf 8634040082585348653084) (lf 125355399856260) (lf 125355399856260)) (node (lf 12101532535098593320968) (lf 8634031099575349706824) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 57731273269289) (lf 8560199068592405823526) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1433759) (lf 112155286732811) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 112158642372648) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 128657222615126) (lf 14027448523) (lf 14027448523)) (lf 1657386792259289136)) (node (node (lf 12282224793) (lf 1053967664244621323) (lf 12282224793) (lf 12282224793)) (node (lf 105015777091751) (lf 119858310889516) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134471) (lf 8560181037701221892104) (lf 14430134471) (lf 14430134471)) (lf 3244303)) (node (node (lf 88521223348365) (lf 83571340345368) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 125352782102580) (lf 1597507) (lf 1597507)) (node (lf 6913024067) (lf 1044936278552674324) (lf 6913024067) (lf 6913024067)) (lf 3195211))) (node (node (node (lf 83572548509828) (lf 3383707) (lf 83572548509828) (lf 83572548509828)) (node (lf 126455515504802) (lf 85770363600924) (lf 126455515504802) (lf 126455515504802)) (node (lf 15638012041) (lf 1026930674659786824) (lf 15638012041) (lf 15638012041)) (node (lf 15638249672) (lf 8560145030894435418160) (lf 15638249672) (lf 15638249672))) (node (node (lf 10805715085) (lf 981884780365135879) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 1032232) (lf 7449468967) (lf 7449468967)) (node (lf 12396716465226540187664) (lf 15301804132) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 8523817079)) (node (node (lf 48930482233353) (lf 85772107743256) (lf 48930482233353) (lf 48930482233353)) (node (lf 3959775259) (lf 1053942375476805684) (lf 3959775259) (lf 3959775259)) (node (lf 12691760790363645214744) (lf 7453151215494289850380) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3211553)) (node (node (lf 14966595743) (lf 774704901304713244) (lf 14966595743) (lf 14966595743)) (node (lf 14295867587) (lf 963870383332311094) (lf 14295867587) (lf 14295867587)) (node (lf 195719848542244) (lf 8560262112390119358490) (lf 195719848542244) (lf 195719848542244)) (lf 3391829)))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (node (lf 10805780625) (lf 1053928081825628188) (lf 10805780625) (lf 10805780625)) (node (lf 98530627489893313900199942) (lf 112162668904506) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 855785095276511268) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 86321394720901) (lf 9328558120) (lf 86321394720901) (lf 86321394720901)) (node (lf 90068884532267570048622602) (lf 8456142888) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8043708269824413548682) (lf 126457528238156) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 1044957171689521246) (lf 1957999) (lf 1957999))) (node (node (lf 1728659) (lf 13422362635) (lf 1728659) (lf 1728659)) (node (lf 11215841098488869093392) (lf 11543150636) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134419) (lf 8456700016) (lf 14430134419) (lf 14430134419)) (lf 1720444884563640382)) (node (node (lf 50031738740763) (lf 83571339853848) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 981896874993221684) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 8560081960708442816524) (lf 122610245066907) (lf 122610245066907)) (lf 3178801))) (node (node (node (lf 2483101701) (lf 3162479) (lf 2483101701) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 109961632350236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 8486529196882861523002) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 8560081975002093977638) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 385031) (lf 837764098019508268) (lf 385031) (lf 385031)) (node (lf 8633913991695749628042) (lf 102263037575208) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114362968260748) (lf 14228062292) (lf 114362968260748) (lf 114362968260748)) (node (lf 131407344877774) (lf 8781695128555888640080) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 117108525703317) (lf 15301640199) (lf 117108525703317) (lf 117108525703317)) (node (lf 837769598262853778) (lf 837764096207568940) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 65427317907527) (lf 8781397851398063046664) (lf 65427317907527) (lf 65427317907527)) (lf 3227913)) (node (node (lf 1286173) (lf 117657945423896) (lf 1286173) (lf 1286173)) (node (lf 860289795624386718) (lf 119854284357684) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122610245099727) (lf 7969732111551181389844) (lf 122610245099727) (lf 122610245099727)) (lf 3309887))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 30239724216359) (lf 126454307012636) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512009) (lf 8634058121173113978952) (lf 13490512009) (lf 13490512009)) (node (lf 66527500738633) (lf 8560262118987189125158) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187857) (lf 119856096297012) (lf 1187857) (lf 1187857)) (node (lf 96768634470540) (lf 981902372551442472) (lf 96768634470540) (lf 96768634470540)) (node (lf 13893198023) (lf 1035945570495938646) (lf 13893198023) (lf 13893198023)) (lf 811091)) (node (node (lf 14429708435) (lf 1053968765970890854) (lf 14429708435) (lf 14429708435)) (node (lf 105015642841255) (lf 128654404042796) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577650887) (lf 8560262102494514708488) (lf 16577650887) (lf 16577650887)) (lf 3178773)) (node (node (lf 86321998758028) (lf 819740897712603164) (lf 86321998758028) (lf 86321998758028)) (node (lf 1630403) (lf 126452293746740) (lf 1630403) (lf 1630403)) (node (lf 15369789635) (lf 7969930269934786052116) (lf 15369789635) (lf 15369789635)) (lf 3375437))) (node (node (node (lf 109961364504713) (lf 3506559) (lf 109961364504713) (lf 109961364504713)) (node (lf 26940786663461) (lf 981879282806915112) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769480) (lf 1035937873914544200) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 61030076604459) (lf 8560262124484747264048) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456905) (lf 1053942377691824182) (lf 11879456905) (lf 11879456905)) (node (lf 12819243183) (lf 1053968763756265512) (lf 12819243183) (lf 12819243183)) (node (lf 941365585509941392) (lf 15436021862) (lf 941365585509941392) (lf 941365585509941392)) (lf 8523800679)) (node (node (lf 14563877013) (lf 702645112806801432) (lf 14563877013) (lf 14563877013)) (node (lf 105015911276715) (lf 954865381221548084) (lf 105015911276715) (lf 105015911276715)) (node (lf 119311441764505) (lf 8559955859918876213260) (lf 119311441764505) (lf 119311441764505)) (lf 3326241)) (node (node (lf 1564831) (lf 7895981168451274506268) (lf 1564831) (lf 1564831)) (node (lf 15369609417) (lf 126456051843126) (lf 15369609417) (lf 15369609417)) (node (lf 15369789605) (lf 972878685319921696) (lf 15369789605) (lf 15369789605)) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 100066027552796) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 954865383100809274) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608413863) (lf 8560145024297365651492) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112711552868493) (lf 327687) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204361732267) (lf 100063074762792) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478159274122) (lf 13691240524) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856897071) (lf 8781560015069509140550) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46732801122323) (lf 14227767303) (lf 46732801122323) (lf 46732801122323)) (node (lf 11216124826914660876304) (lf 94566053478444) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1744981) (lf 6493920521460625080328) (lf 1744981) (lf 1744981)) (lf 3195139)) (node (node (lf 102815008792731) (lf 8486340027006813945880) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823216672815) (lf 14227767348) (lf 69823216672815) (lf 69823216672815)) (node (lf 122060489244826) (lf 1044936278015803404) (lf 122060489244826) (lf 122060489244826)) (lf 3326257))) (node (node (node (lf 10000343173) (lf 3309935) (lf 10000343173) (lf 10000343173)) (node (lf 55528894308389) (lf 112160655638556) (lf 55528894308389) (lf 55528894308389)) (node (lf 57730333745223) (lf 1026922978078392378) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500755045) (lf 936849888703545382) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81605370723245044590002182) (lf 94567329103916) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 1053952271081603112) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 1053958868554301524) (lf 6376005711) (lf 6376005711)) (lf 131407076245678)) (node (node (lf 7822122132367603810436) (lf 15704342535) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1499191) (lf 8633977040986658373676) (lf 1499191) (lf 1499191)) (node (lf 14564384979) (lf 8781442887394336833544) (lf 14564384979) (lf 14564384979)) (lf 3178765)) (node (node (lf 1946378253) (lf 128653061865496) (lf 1946378253) (lf 1946378253)) (node (lf 12819243169) (lf 15435874356) (lf 12819243169) (lf 12819243169)) (node (lf 122610177982622) (lf 8560036929110215540756) (lf 122610177982622) (lf 122610177982622)) (lf 3211591))) (node (node (node (lf 79790579942186610048679940) (lf 3449251) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88858040197222780681601030) (lf 10470015004) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107668906183) (lf 126457259802696) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642281) (lf 8560081977201117233194) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5435957261) (lf 125351036878859) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 1053962166686400552) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 14630649946) (lf 16040714439) (lf 16040714439)) (lf 2023651)) (node (node (lf 117658348617874) (lf 128650377510923) (lf 117658348617874) (lf 117658348617874)) (node (lf 16577454263) (lf 1026915280557473836) (lf 16577454263) (lf 16577454263)) (node (lf 66526426882133) (lf 5903624713299868942348) (lf 66526426882133) (lf 66526426882133)) (lf 3326229)) (node (node (lf 4228128799) (lf 963856087935942684) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 7379535399074901999670) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 8781623037976501747732) (lf 15504007331) (lf 15504007331)) (lf 3490125))) (node (node (node (lf 352267) (lf 85771235524636) (lf 352267) (lf 352267)) (node (lf 57727649128487) (lf 94565516541992) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291179273090748661770) (lf 109959619412040) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545428901930) (lf 936853188446388286) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14027202705) (lf 963872580610506763) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 128650377510952) (lf 16040452267) (lf 16040452267)) (node (lf 114912656949392) (lf 15704506474) (lf 114912656949392) (lf 114912656949392)) (lf 7986798647)) (node (node (lf 12416393353) (lf 981868287690604568) (lf 12416393353) (lf 12416393353)) (node (lf 104466155454634) (lf 1053944574500094004) (lf 104466155454634) (lf 104466155454634)) (node (lf 119311374647448) (lf 7969687071156861091852) (lf 119311374647448) (lf 119311374647448)) (lf 3227943)) (node (node (lf 10625473221738958618640) (lf 8633850931400998748188) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15369576581) (lf 12214845494) (lf 15369576581) (lf 15369576581)) (node (lf 61029942616135) (lf 8560262115688654241824) (lf 61029942616135) (lf 61029942616135)) (lf 3227993))))))
set_option maxRecDepth 524288 in
private def p41011 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x407e17f86c08ea3010403940bf8ea202fa80ec0410319406e2318072a03303fc26880d4a02f03fc80ac4d301a91c9e3938092a02705e40af801d1f6d40460b9806e8ebb20f43ae500f8d8e13b2806c7bd0e651c9602880810e4a3fda805c45b0c3e10ca804c8511051401e1e88ff09f233e4405f500585ce3dba801c0ff0f812c1e3df87cf90d21f3a3e0c08705e6035224dc08909351d2e02880bf0e96219c3998063000e094a2dac7130b691d3e05f874b0e9e219c42b87330f8201840048416893f022424f4aff95f22bfc3518b06a0030bd406a4fff80ce3ff67d382069ff700cc0494fed81c6130c7f64ff7897601441e88ff69ff301447fbc43d08313fd605f874f0e6e018a3aac755017d3fce38983a69fe319dc2414fef8e6e1f927f6c28908861c8e02887229fd71d2c05f425384a60982428c86b10a21b723a3c08f0e8e1e0a7f4c05104f200dc02f4fe78e6e1e6a7c8cf9104c50e9638983a48f6b20f43da4f7b817e3dec1034791902e1e427f2c1f90a86057a7f1c22705ad3f86235840a8f8f1ee43e34fdf902e1da2513c389144d1c9e39380be9fbb011c1678fdb844e09223a6c74d017d3dfe1b980bf1efe066277dc0bf09de3bec3a54fd99f4e07fa7c4c2251f113f5e1c48c3a9fab014406c808f00c23f4e39b874285270dcc1494fd18a0a14827e7c07f05253f367e0828b1f971e1c4304fc987122cd23d6c86b0f593f1e41e878e9f471fac3dc8748948b1e443a3c8170e8d28be1c48a2e935f020c07882d11f4526464b989911746048c50b497392e604840928a4492e726bc09389729f8b0bd4136478790961e1a7adc5050ad63d6a396c72d0fe53f0e17a88489f831bbc3864fbf90e2201e43588069f7b116c27c485d90be21723a9c753017d1fbe43587ee9e3b2ac41c48a908f131e2478e83169f7707cc1db4fb98c7e3b8a436c86f10da3d527dbc0f502f201ba7dac4d501a93ece27085c093e30e244f84fb183ee0d440ae4faf90ce1e227d6c38916413bde0208ef69f57088430482649f53215c3bf4fa78ee21cde42b87368f3303441db478b8f161e6418c4185807e06123a0c8690e813e967b583189eeb1b747ba881c9f47011c0544f9780fe014c1108f97052a1df47d0c8690f153e467c8877e9f1f014c7cb477b83ba06ec05f80910e4f1d2c433873e8e4b1f1c05f87270ea91c763bd87830e3a1c9439987c51f1d3e7e3a780be8e4702fc3a5874f0e3a1c8c39987c11f1f3e3c0314f9d90ae1f027cdc783102e1f127ccc4d90b893e5e11082609e0b01047824f95811e0c5c3a0879990d21e627c9c089099e03527c8c8570e9d1e76392879c9f1f002420c4f8d82ce01ba7c5c05f1ed302fc7b487329f130c041a7826c9f0f20f43b34f858f7a1db27bbcf770ef53e0e433877a8ec721a43b147bd90ce1ef27c0c0bf1eff1d8c434874c9efb1db41004f7b9ed21db20d8c08503613de6085815c9eef219c399475990d21d627bac86f109d3c2e0448f0a9ee71c943c14f7190e220c6435883084a71e0c05f87250ea5092e125801f04a506d604281b49edf088412f41b5822606d27b6c3171ed702fc3cb8f6990ce1d2a7b3c0c3018a0eda7b2c30110930894136472b8e5621227b1c6ef0e2e3b5676a870a9ec3008401682489de7010c7794f5f810a06d276cc6ef1db11eae2ad870e8e5f1cbc3d54f5d845e08c43754f5b8a463d663f9870f0e5b1cb44314f579e961cc6398886c9eab1bbc38c4f5390b61e8643587a08e631cc442c870e9ea31bbc3874f4f9e1e00ba7a6c227008e09327a5c6fb0e311e9e43787a69e9304dc0e94f478a1615dc7a2c1370a5d3d0e28285229e830ca412d834490a7214c36e47f190be1fc279fc7ed100b21bc4024f3d900a21bc42c47298e521ea41a347f590de1fd279dc38107060ccc1584f39805200ac2f24f37846a0bfc1584f35842a02740ea4f3385fa0aba798c2fb056113fe436886f108513d627a80c709fd3cbe2ae8f2d8a061482795c01d0056102a794c229044e0e12793c381070a021c11382fd05613c9607b806e9def11d403a4d5387be3bda6a6c08909ae0f7c24f4d4b9a96354c21d8d4c9a97353c6aa843f1a953c8e09e8029049d3c8618c8f1f8ef63c7643387968b7b13740fc85530b791ec643387b09e37031c06882189a9f111421c8d4e9e3310bc381842c830b03d40c280709e2f10bc78ac6110c361baa789c5550b753c46066802e9e1f08a411586ea9e1b135c2164f0b89b2127a784c4e101a93c1e07a81eb02f208620c6c0f5031a01ba0c7c0f5031e11b4038480f90ce203a09fc171021604fa782c47300e53c0e26984fc9e0303dc0394eff88de01ca77ec7bd1df7219c3f04ef985f21afa77bc08909ae125a775c08907b23baa77ac4d108a216fe1eb842e8b7716fc06885ba9de703e423480729de307bc26985c09ddf134422e842e9ddb03e423480709dd712bc26784969dd30bfc1594ee7845a0aba772c47b0cfd3b8e38685eb1dc3216c40fc86b103d3b7e02681d89dbb11ec2c94edb8dde18d431c863b0d2e3b663868ed78e2e3b5642c8ed390de21b2768c6f30aca1c3a767c11b035d3b3637286e10c6a18bc765c30304d93b2665a855f19a13b1e37a870e9d8b143c288802e9d8708b417d82749d83141c2c64ebf97da158c5f14ebd84b60a2a75dc4e91939) (ReplayFast.packedGroup 6 0x3eea880c0530f8a3e747b98f9f001e098287fc081098e206a87ec08301de035287dc01d049143e679a80d50106075287bc3d708a610b2804d0090c1943d602480aaa1e7012c12750f18e821efa877c3d1088643b620c90eba01a018a874c1ef01fa4052873c1c1011d439617183a2a1c7176c34650e18ea61e0c1d150dfa01a018286ec03d015536c60898db0a1b716dc289859ca1b307c408981aca1af165c76750d5818e031482f85db0d79434e36185ff0d554346820808ea19f03dc77fc0431dfd43360ba815ca19717e4206841108d614ba864c15d02ca150c0c950c7821a07a40e481aca18b0f5c2a99074a00f0b9c1109006a18706b40d8811b0b3911d6020847500e51e2e15d821f0f153f7e2f18fdea183188431386eaa17f179437543e187c60f8437550bd8f8e105a7bfc07f05d23dfa85dcf7704c142e67ff840aa16f134421750b58a0a16327f4c21d1fd23ddc12f50b388c201c2095c38f025542c626e8434a15f115421750ad837607fa855c4bf103542a61eb854720d9429e0fb80d4a14b3f4c04850a38e7a42863f584eea13f042c0ba813ca13b07e40ae505b81ee416a84dc01d00dd416e01f905aa13305fc792509785d63e7a84ac5870339424e1b982e90ec23ebc84980130531424e1b981e3033142461968384a11f0eb406a508d83f63c22845c6bf0d7a42262ed8692a10f042c0b2503783ee40da842c5fd085d420e0af802b085942061308017083141fe270905ea0fb0d7c1ac86eaa0f70b8430086c50d553c261828f08a0f317543495077888e3f64033507589ba10b22fac5f50dd541c607381c1007241c2837c75b0e8241ba839c46d00e941c615f9006a0df04ac1c7808ea0db1344216506b89a213da834c5a30b89419e1eb840aa0cb00b4206506390361d5439987c700c6002420b4f2185c218043628f2104c1418640d8f7ca0bf0c1435f4f299e52092282ec1b70289416e0c3806ea0b3150c0b1505787ae10d27fdcfa91ff541561b48198a0a73ddc80250518e6e018a827c4df0b7d3fc607184471fe14136020806e9fab3f543c6504b83ee3de2824c305208f137c06a478b85be1e2c14a504587ae115420750438fc213aa36ec7fb0db941063a2877303fd40fe07984b50159409e1eb840ea00f023c52282948f1301fc15d821f0f113ffe1ee83db0dd53fee0f284bf1f3d3fe60f2881a9fe31b1c26084ec8ecf06f43b34fed85c209dc6a7c0dd00760b146a74feb9f2e057a219c54708be10ca7eacfa920093eae1c4812a9f2f1c1c1b14767820a1d9a7cacf9b08313e463c787b507453c8e0288ffe8f130b7c3c44d4f80f63e523a3c07b0e8d1c9e03d872684a7014c1294d4b80a63e423bdc0db0ef521be0408fec8e4b130c392471d80aa1c723b3c2e90ecd0e9e02983a6852701fc149486b897e13ba434c2e30639219e0408ff090bf020480345b5899a16d242bc0551f55215603d8fd490a718ec6a5484f80963c8a425c4bd1ff1210603d8ffa907f0b9c7cb483d888e353a031c05100c5017e028805e80cb0144032406180a20182033c05100cd066603e819884bf014c12f409380f6024a14ac07f0529066e03e819a833b01f40ce441b80aa106a20cc0550831023e03d808e88ff020423f441780aa105a20fc055083d107602a841c84cb014c132426180a60982131c05304c511f6040847c89030204240409180f6024204ac07b01290a6603f829889070204241429780fe0a5a41bc17b204d20d642f88529057217c41547f990be1fe23d4c85f0f51208642f88208fb321ac3ec479590d61e5200cc85700311ffe42b87fe8ef3215c3bc475b90ae1d6a40dc8671fd51c6e433871a8f9b219c41b47bb90ce1f323d2c7bb0f49203640d880c8ff7206c3fd47f390361fca3efc81b0fbd1f2e40d87ca905f212c41a482d909620b23eec84b0fb91f2642587c89047212c411472190de1c82413c86f105d206643788268f731ee442048178f722062401c7b910051fae3dc87ea902b205c41f4801907a20523d7c83d10011dce41e87728e3f21a438f46dd90aa1b72390c84f0db90e563d7839480331c8400c471f8e3e006238dc71b003140be0708051205d40160299004a07b03b401e806ea01713448054f37810e3cda798c0871e613cce0438f32a077013c77f503981fa3c0a24bc089092d02be04180ae815b020c05644998112126224ec08909390ade04382b6855f021c15742b1810e0ac2159c08705653b9e0438ee6856b021c15a40ab810602aa054c08301513b3e0428ece835f02140d741ad810a06b20d9c08503653c361ef8f0c9e0301047804f0581f23c120c7c043031d40de1828fb48f131e2414a5035807a3eda819c16f040140c60f5817b02b940be7ec805ea05b07ac0b88f789fff111c7ff4fdf8bc200ba6d8c1eb02f205726c2cd85037606e46b74d859b0a06f46d84fc785c6039c18b476780fe078c1b9876703313e3601e80ed1f193dbe3b682068ecf1d9c14c47b78b82170c3d9c5130b451d9e7e387668f07205c3db477f9fbe1e0a1d3c2ed03c60dcc7b783a70efe215c3d947d58f721f52792c0411e49404601f90108ec3219c3b0474785c203747b782bf0e8d40ae03d80dd058a00ec0475029847e3b8a813c1eb06a60572812c1eb01a9408e0168410a04308941274ee9810e3ba2776c0431dd9)) (q (ReplayFast.packedGroup 6 0x3d7a916cf5d04d945e61b982bf245a0664002801322f148b63b48f870f221d141498007011d48ae2c5819c9fe7079c1788ff2a2f30b7c8bc522981de072c054522787ce1baa912c01f0279488e06083d9009a00ba910c17102bd487e1738264a3ff045c2a78164907f07340a34793890a436a189c0ed00e50c3e040867704420c3c1298261107e1e1418987b90d550c3e18782950f263e843dc874d062a1aaa187c311061e47fc355521d8dd6486e26d868507ce126290cc82f1015485e137802501a9485642d881f0bd1484e378870aa423142c903c7070dd547ee01f80749ea71b6419e47a38b9617a236ac6510daa208c2f586d10db21c347a9833c8dab1e8c430833d0daa1c3289cc1ed22e544d6377870aa11307540e9804501593af62fd804f226925862ea829f0d1d256e3838558929b121c25b48fb8d36172c89c867a91f31a642e6867a91ef029c16b48f187da0ffc01740af809202ba470c089010e4222464c3090d9922c646480cb004a09b448288b5240203340448083010e23c433490790d760b5c16c8309047222c447c88af12b2258412d88c59c5e38f433b8e469163032c012826d118a256c47d88b112c6096c34c8e46918b47ec38688610f0e0e2446288e11d7a225a478c8c901960094136920111e223e445790bb12b123c646488b5240202240418087240e23c447b90790d26228c16b82d90d22171c18482390d2e1b3490885ea91ef229406680cb11521aec34c8e9891e347ec46488b5240203340658089010e23c47338e8b0e1a216c40f88f70d76255c33b8e9891ef0224041808720f21a4c4a682d90b8e08e42f548f19192032c012826d116a480406690bb11ee23c435d48f78196009413690bb11ee3a62478c8f70112020c043907911e20b5c16c830904721b348a192119042211a47bc089010e1a5c34c869111ed481e46480cb004a09b4900895b11f622c485dc25b1c8923a632f8645114923264829207120a23a432f8389112d22de85d8062916b22d446488b6a41f399c6cf82bf1cd9483627486caa413022404285a0916b0e2c45a4daf8106008c00d80850286075a6d3cdaf1b4e06ec6b45201a402241490488b5871222d2905c0830036021c012824f05b148261e39204a40f0e2447352058106021c16b5203810602140eb5201871623261c788c8a3ff20543a951fd87323b628fdc6f50de223ca8fcc5cb0bd547de32f870ca3eb11ec33d51f388f616328f8c089010a47c2380c701068d23a6474890ea3e314342d151ef8106021c16c51ed803647ae0128248a3d300cc02f51e78c1e1baa448c38d112143be26190eea3cb006c8f1c025049d478632c8651115d477637a91dc8e531ca443951df8e5e0d1a8eec3470e1e1cbe3978864a39713f425b4883a396220c1c6838910fd476e04480850f65474e01980611fa621028e5c083010a476481681d691d30e244744883a396220c8e9902d23b3020c8ebc08503a947563968522a3a7008c064815d2396220c8e8c083010a084c0e851cf906a21ca8e6c0cb01820c928e5c3911191361e0de8d86a39337346f581bd1b39471e17d822d04dd471617a91bca387012405651c1846608d437551bf80fe0b7c3a951bd844a09ba8ddc5c3018613ea583c4c307a2107c5838482a3730f6c28584110cca102a857c3d7215d46de26383d10c12107a8dac609083946ce8a0849ea3630204262881aa35f0a2472251ad85da079c7cf51ab81e20b3405651a983e60dec0d651a78dee1c5a8d2c0fb234707b406a51a181f6467e0f780d4a33b0bcc165919b844e0aba826c0f52099466632b865118e5465e322864b0c7e31aa436c86d10b1465632891938be24646770870c8bdf172c2f7518fa21219f28c6c6cd23171cac4305189a1be105a8c3cfbf0b1d461607e80ef1ae143ae25e843d21d610728c1c6770f15460601984a3012145fe21e841ca2fb162c23e5179857e45e28bdc04b028545e60478a451f9d45de7f784eca2eb3f4c0475173810e0bf406a5171860209b28b7c1191ebd45b6027916b8bf2093a8b4c04f005d459e10f82c11f9d45962ee91638e0a1baa8b0c0c7018a1af204fc323013e0b5a8afc2df043e0aec14a515d899617fc20c515b81a6031c137801f00e54566363831ca2af07c40898164a277135c89d515586f63cca8a9c67d072e0a441bf5151901a21dc405882f0d3619ec8a7c6d10e29453607880aca2970ea4196837e9eaf0e647ab5149814e0762546d149151a2a5432a8bcc951b197c3288a8ca2932f6c54986591795451e17b83b696772e141c78b3aa28b2de41c78b30a28717242f551418a26167a0a3c10d035905060a3801d028144fe34d8716a27b20bc33f513b87be10ba89cc5e9224320844194413a24212aa204c4090042104a89bc049096644d61ec840aa267143429751318fde207c2f486d70a4144be28187ef0a4144b60d381d6a2571b942fd804f07b6102a894c50b0a5d449e15283848cff1a6c33f51258baa1a32891c48d0b39448641387d6a23f069c2cf511d87b200ba88dc5d9005d446642d870ea22f17642eb802ea22b14342ce5113810201fc33f5111854a1a3a887c5d50bf54436152837e8fbb1f74405510b844e0ac2882c08100fe4412884c85d1065441e42e870ea20b172c340437586560e641ba51038a0a164a7ddc2fd06f6) (q (ReplayFast.packedGroup 6 0x484e3229212a6bf159c631535d8dca1b7c2ac535b8cba1c2a9acc1f1022606ba36dc6db0a454d5e07e84fca6ab1944366535389b61af29a8c397032a0e029a7c195072e20d41938380a69b2114365534b8dee1a7438a4dd1a2861b3413b860c9b9737443638dcaa6931a6c3518c72a68f1a6c3518cf4a68b049c0928978a1771a6c3518bd2a05300bc19a88538a2e1baa41ec85310793cfe28291031e7e14825ecc5a919992f4632c902896df33cc5fc8cfd21762ba2548ca9117a22dbc85d8bd8a687008412753419eb2149a36ac23f0da94cfe19182daa6674ccc341533d90da1c3a341c5cd0d461a0a5bfca2f16fd31c66388c78a6771a6c7b153398b96214299bc82f10ea1c5a99ac85d1f814cce41a8832a6631a748d3532f83d20352996c39114814cae3018ed4a6531bbc771532790b61c2a992d1090cfd4c8e11682fb056d4c865c0838d14314c7e113824ea6374c6c98ec391071228a298dcb7926330e345084a2f872228ba98bc2ff0d792dee37786f516e5284e5bd838d14254c5689a8ec716e52dfe5bf838d142d4c4e504838d16e941460729050a2f30b8c8bc4f578df63d5a865c04f219543260fc90c89eff078c7bf507781ca41da791c0e51e451d1e0298746a5a3039496852bd89b64af290ac63f24291de60738778a5031bdc940525381ca494a918c07b246142ee32690baa62303ac8ac51ad80a646b2819c0e1206546ee26991baa61f12fc2d950eb81ca43aa869c4cb21a53c8613f8f20a0e30b7c838472581ca1c92784c0831e114a36082928ca51300ec944471f80a61c7a915c1e5245546d626591b4a33318fc8cc51a585ee4692986c1ef0b854c2e07f8324a1cf00e4873429385d20a4a435c0e910d521a6073886890cf131c433485f8986217a2dac1e70b69215e175885690ab00cc42a52df845e4b7a967c04f259d1dee0fa877aa61307d4950528f80724a3a910c1eb2441450e31e9142a60f03dc80d484181b22102917c1f5245d4abe30992ae862700f418950d783ea435a79bc6871e6d3b9e17d8ee6a5eb4bd498180aca60b0f6424c5303803e0084980c2b101a6126297fc6090e394bf60d385a0a5f7069c97cc59f25ef1ba41c252f5818a031c158802d09314bce27092f185fe0352977c4dd0a8243da445c39111154bb6322870ca5d7069c96548bd871e22f2974c32d06c54b9e4ad902ca5cb1f7c42652e39062211436652e185ea09ca8c4c029003a093a3a7c74f000600448c452df869609c296ec22504e14b6e40d8011082d4b663738634a5af1b3c8c58710a5ab038c38e52d382c6421c0c94fc785763f1a876c4db05fe1a2435d471da1da1c7293dc4e103f6170290fc221243d379e7458e990cee399a6c3c39107262c7a6bfcd7f1b0e379a8cbc6fd0de61be468846538ca6465a793c6530c8e19746844c7798e231dc34c8c7a98e31a7434d8c7098db1c142e9862e90a731b44294ea1870a0b2c793483d98da355441e8d5698db49ec7504abda32e31b432f8abca32f198432e8af498eb18f4329865118e931a6636919718d145d60199174a45f046c9174f0981da3c22968c44709dd437607690dca59f0b2c2fc92cd844e0932965c50d0b3d4b260fa8146a58f1bac7ff92c58bbe00ba76ac6ef1daa1c52961c3d720d94b061c283b6a57f185c91f52bd8d1246ca95dc0f908e601c2798c22d1e6145d606c917500bd4ae61a88fba8ef713643bd52b782263ec295ac5e109161a32866c10b069a433235cc22504e91ade35b80d30d714ace15282d4a5631a7438b88730f5220ac1a286d90c194abe36f86e51eba0bd413752ad85c603ac3648efaa557012405452a98ac2159465b5295808611bc03852158de2172490a870ca4e749cc38652458c1249123bcc1c12529090e3a1877904854a9e0e580aa8e631cc438a5275843a49d2952c79b062d4a8e3b88206a54316640d751bf9f9e1e448df50d181b6434294fc51d0dd535fe0e081b91afd4a7625a84f6a53712bc27b5299895e3bac94bd13308154a56162808e9efb1d847be52938e761e7418b52918bf219c2947c1c1251d1c7e03f82210e3d4a3e06d8090a51b00e40de812ca517462c3655289858a024a943c2b90bf20932942c773040d4a0e25980aaa5031a7430547cb8e5a1c42226c7cb089949fe379870ea4fb1cb4290527b888210f42218eb2a4f308841294f8f85ce3e3a7f4c2791fd149de4368fc0a4eb09dc9285249834e4922750cea1088e11247534ea19d42112c75152738e42216269ec5d30bf534d669e8d348f971f2c431477b8b32170231bc07d0ef518ce31b86df0c6549c62208e84a4df16740d7526d8e221cb4797526b8dde1c52934c5c70bd1499e246868ca4cb14c42e1526387a211f2876c017000e43b2930c5c90bd143c68788090a4bf0494293525d84ee09e469d4d3d84ee34f292dc1a703a5347e6e48d1f050236ea92cc27d04f2383a92bc5d30c69495600f826ca4a71ce43e1843d082e002403050e583be4392928c2e104a51c7638e8260a49f1b943748236a49b046408781d2a4970adc924c32d0701491e10e924585de0982828c4eb20a21f92921c03d01da01c2839c04320e54906788842ea47f137c217523d8c3e46f291dc6b30bb618ba91cc0c7018a1b0291bc4b3246b0f6424b5233820a06f40cd523185ca03747cf522f8b2e) (ReplayFast.packedGroup 6 0x2c6c5488b6f17b62e4454a8b1f17ba2f541888e7c96df4fd4a0f931517452c6ea019087034e1014a0b927d010a0fc4a1c914b0bf6512c7b283ab287e0ef41cb83f716de2c6aa1fc7030c6a18c46a6945496df2dbca1f9459a8ae197c3318c62a8af2b9c3228aeaa87f1adc74c9447268e14146714b1ba5ca2c6ca1f87030c6a18c4a2ac42b21154c5698a885b0fde514e7e88bb2a4fb021484383f107ee18ec0d192e50cde1c0c9f5850124fa4fd45cf85210fe6218c3888bc4a4fb49f4a0154518ad2319293ed087010a0fc438181a327d60fdc972927d27e64d7c2b3936118ce2aec59e869b289d49f6280927d27e5513e18893fea89b1c0c2e0854b09c218e2a25cfdb04925126199837ea5631bec9584ba3974a2e8c5d3933b1751511e93e935f0ace511c9b0527da4fa1c42a23cc670d363b62a22c3290dea0d1258dc77b1635505e04285d90bae505aa21c6e70bb24f6aa1fd43f288332e465886a3196550ee1c0943b0666505aa1fccb9196231343258ed8a7eb2f145c58567173d4dae5f5856717c5421e84381a725ca4dac9fa85c3019a121426e84e10b460fc41fb84050dc21b94374851b005e0e1479893670c7219ba9fac0c927e94dae9b592fca87b13642e151cb8106022406080cd239550de04e9137096a502627180d4a10f50248439436a8770214a0d5087880a0fc484391572835421e1d69086a8734d9ca0b5437a4065024972840507e250e41e194370dc60e040d1943aa86f505c014851d234d50d6a09837e854f08dc15380d48abb50dca1a855ca87750240b082132873455c0e9540987ee10141f8832d2736452ca04819f03463cc4a028705282e19bc9b35437994a32dc2b18c4ca86b157c2b38c52a85f10b43195409810a00949ed455d98ca15746694c018dde1bd43788c00a5cb502497283fb08022f14a168f47285e2634a19c56d171550c62e686990cf92f5632e864717a950be5e2941f17322f045e38bc317161a6c89a928b89d24a2aa16cbb317562e645e08bc717864fc623d93f0a85726342b28baaa8532ecc5cc8edd1781509e0f681d2a84b0bcca11c0f10649508632f864d17a5507e5c5865d1785507634d8ed4a8370e041c180872825506604280870705505ea09802f03464f6aa0ad4150aca15b46295415934a158c4db541386660cd401754118bb208daa07c0d3018e0c92a06c2f30561502e37986f517d94b9697294098a1a069c2d192eb09b2100498254078d3649aa8d3c3330bb21baa8a9c5cd0d46454c8d353b9826e4ee2972d3b125ca4ed2a02c3a925d20d940af52e5906a4b94a01c38f16b54b9620083fb071e2d645a08b3d0d3611ec274865d094a4b9436554018b5249aa9ffd18d1f814ff619a86eaa7f71a7432286caa7f318d431893f789be10b29fac0cf03f63cea58dcb1b27e70e3c5a14b1ba5d62c6a9f8c5070b5245442c653ef88e213f29f6c69b0cf61b4438b52f5a5f64dac97a53eb805e0ccc96353a1a2960ea49d047f98a721fe440453e9832a4e6a602c6ef0dea301258dc401142f0f6424e40a9808a02a24ffc9ff1636285a9f3c241047e29e29f2c7050bbe1baa9f1c241047e2a029f0c5a919a54f7e590839314394f76798837ea7af1b9437093d6a7b70e141c082fd05614f661969210a7af09a431c53d581a206ba3d5c85d0f554f4e2d48ccaa7a31b9c1bf53cf8ac6332a6c3cd871435280e1c88a02a79b08f454b53cb9dc21c2a9e4c04d08194f1e38186eaa78b08ec57253c38af614ba9e0c705258d4d46419882b0c193d569a88f549ee31a8c9808f71234d4efe1c78b46a77b46443d153b7a6023dc49db53bb871e2d224ffc38f072227fa9dcc21303b14ebe371826d0c7120d61c78b568d0714142e686a30dee4c04341883310e220d49d78716a757209c9d553ad8b9608fc2f549f9871e27e2341c5cd0a0a201c418885122064eb434153b78d461bdc38a51198652214488c53b5871e2d3a9d9c23d1dc52d961c78b64a7630e3c5ae53af872e0c9c1bf53ad85224eb24cbc123132d4eb60ca832707094eae9808bbe94172c441c98a0aa7530a448a553a7847e2a0a40cc81910b13ee62e486f11f714e9619486ff0e41446e2fd840522354e5632c8ad0a6d74e5424281a725f6167c3748381096610140ea936b22714e8e2cd86eaa6d702740ea936b03ad4e8679892e897bb2f743518bd494070e3c501522787ca489a9cfc55f19954c062e686a30cf54bd6980930325ea069c0ea81d70426050a9cec38f13e94e6e19683a907012c6e1c98b1aa60300a40159300a733011c055539786120b529cac51b0356167a9c9c7030c5d45961969164a7230f7c26b8498a71f1ba41c0538d808611da9c5c55f149949ce2829272a713157c6675387870a4e161bf81f3035d029605282d691030e441c48880a6271c0c31c4a27a6260e44513538381123b1429783d9026600ba7b1d0bb1ec54476044911ca70331742b689ba9e7b3cf42c9537f821a04f29bec02900560adc069849ea6f7084c8a45365819e03449b2537980523d7a9bbc39706894dd6194833ca6e713cc06a53718a2a00ba7adc1251eb54dbe0ca9102a6db082c06a536b8422050a9b4c19f03a949ce2e686f124e54cce2e686f7266520963f98824a6cf08d411385faa6cb0adc016849ea6c719149a59335a66a21ca9b0c56718c1)))) (q (q (ReplayFast.packedGroup 6 0x9dc698420b8342082c0e954bb9a9239b413e8e448a2f1c1c28b83310dd53056762802f026614ba5c8cc1507122e42a5cc5a7266952ce68294b3197152de05384b6a96b1ba41b154b38ace319aa58cca50b5232a2a57c9b90b5226da69cce3324b234e2a56c3371ffd1d3e02a874ea95701340a1536d821e04443754bf18dde2fc2108c21126d95296a528e33050234e2a54c09b03a912a627484a8a94f146c2cf4cd78de2335aa52c27f051234c299ad33524d552767d7876ca5f31754152868f0d26022497c94a5054a1754349868f09b65264a4e8089080a122ca09508f8756423a97cd499034e4be48468382a94b0a94a51c5d50d261a3ca50c4db2469527e0cf8382a93b02241c2837f033e0eac06a549b878223daa4cc09b06460b5aa4bc2f30649525632c8a7ea9271c0c3185491a13a15629c6c477271a01ba604c6ef0dea3022a47c6711d2952360d385a2a9170b148ba5417a82e3b72a44c3d70861521e2e5867a8c83190468754858cae19643288ac0998f14142818cc6a9070e3c54454818a062b5aa3fc7050c614d3634d918d2269461e40f934c97e31be437d8bf08e2b1be42d48507230e1c52653c5050a0e329a41ac83519963d1c1fa9380906b158c41a547993761594665483587ea3172215c8350856516aa31c3ef005d4ec63648fa4a58b17749624835a8f220d42e5946328f24ec43778bd128fb0e3c53c53b1a76251e2a3dc55f19a951e65e08b17178a2f1c37793b3151551de5a1856b131551d628294738b523d52a38c565138951be3289335280d51b638192c6a8d71bbc3878f5590b621644038ed31eaa163a9d9c5cb27654cf6377933ca8d315d48944a83952e0e3c54153b38cb24ecaa33c5150bba4f1aa32cfa309d53b867708710a37f0b7c8df546396b60e3c5e254619686517e1c78b9ea2331bd488c4ee19dc247e2a2ec56b0abe26daa0bd4170bdd516e5a9838f17792d5e5ab9455871e2f029e6c3972799514605f88010b5d4f7619693dd25d151365a4838f17554ed69da8bb2a8970e3c5e353cd8df2141c2d491870e314d1e05181d890134d1c4048d02a74f4e9c1c793cca74f4e9c590514fa29e19f2a23c1950b1d4cde99b94438b9619f2a1fc0f503b150ee2e686ff0d3250e612d860ca86f05d40bd81d2a6e7136c913849e89e313c49b95219a206486433d542d805a1472a14c47b0949505e402881ca8070f8421a48259fa220942f853fd89d212929f9c1d303aa01140a153ed860648b29f5c04f04914fa606385c29daf3b5c38753bf81a213da9d5c11702c14dbe06884faa6671454375531586224b5a97ac69b27fd4b9623c9102a31f11e49b7513da2c6441e02481d696df0d3c1bf480b89d23182404c69919f11a0e112863488572dbc5e28683034e4b942158b6f173e202c40493f50abe2eac28985b70b460fb424c48098d06069c404887310ba2dbc9cd8ec716d52026972868316de2f0c5e0880b10122f1a5b7cb6f28053cee34d86fb0e292dbe97286831016169c1c78b5d16ae2d64377940710e6217489e480d89b21262405c1a725ea1682404c5a7280d1a0e4048bb310121a0c5e247ab8ba6441a341c42b16de20249728b9f0a0a2f045cc847b178e50b45e1869b262a202ca21880d0d060e5c7b887ab177e49ec8834683978223741c18f3b07023cc417f83270dc618c43418bbe8f571bbc5e08f710e2e2efc43987ab231d2036377863b0cca4eac42c870c90172f040ca819f034650a4405880d22a220bc43b85a726024fb433f8bbf072e0a44381842706fe1ba42ac857902b94c565e0939b229606541489429243219fa79fc7031e7d20264049402a5ef3b2c9c9527d884e11da404c80927692f6e113940c901310ac5b7880917b544f68fb8a78a20f109c9c948098a0a20d41c78b4116ba11ec3778f5b131644f459283290d062d542e9866524fa20243d491070abe2d2421387030c6a09541a4527d88f63b742c681950b4e16a45a48579231d1a0e282868305224cca8c7d4430cca109c38186350ab23cc497b513da736452c0ca82912206202c89e8b589e7f109c31a4b45871e2d125b7d18f25ca2dbc9fa8b6b178a2e7c5d986f51e7d463e97293f3071e2d6c5ae8b3d169e1bbc2b38f3f9eb23f425b7d2e516de4fd4215918f17322ecc5e0847b27d23cfa8c7d2e5173d2dbe5b79402a2c7074c0eb80ef01592dbe2158b6f17b52f761798bdca1f3141476e50878d361b2a5eec2b11747007c016840a96df4e6c0ca92e516de0e3c5a08b4f17462d5a5edd2e527e52e8e23d8f3e96df15742b3856b02a626925b2c5d322c52c6ea2889c29523159c3f6c56b134912268c7870c88570fdc548908725ca10ac28985a309121014a1d83c3226e0752215d1cb15224e6c79a9443210e4b942028f290bf60fc4337943b0e060e5c1d583ad0786074c0ea811d16de1404374838527b63cc4153944d085650dc34b8b1b174614943f68ed3178a2d945fe8bd58df61c5a5d1d3bf174d2c6e54894432396101479483f10bf619bc843870316de1404a1d83970c76511c5489443080a3ca41f885fb0cde2c6c8434b6fa7fa4faa58dc40528760f0c1d683ab072e1c0c8e5944325ca43e4a09842b070a3cc476d8cb89523069c202927d010a421ca0b83f12872452c1fb85fb25ca512c7b2839707560ef41e0943f0d6e) (q (ReplayFast.packedGroup 6 0x3a7637094b49ca308941ae91709c9f132c97f4e4b81b2018a707c1df01d21d526f1c2ff056d36ce6d98e1d1cda09dc7224db39b660a1413d8e329b67383c13f8e029b5736ac7278e9d0c123ac26d5cdab1c9617fc7284dab8c06180474f4d83804201ca6bdcd731b5606ec6d94d099b0606e46bd4afb837a378a578caf11a122bd4582863d15f557b657a8a9504822a028c5c23b047a2f3257cd18b0d9d2bc6af68af915e619145784af98c7e194457c55ed8c9a196432f8d069a1357b468586491a1157b632186551a1d196e32d8d0a848700ec16282432511573e01b95ceabd70a2403355e9806e0182af3c3050d795796013840cabc700cc04742a98d6a0aa434755e1a3820abaaefc4d90b3248d2aeec1f306f6430aaedc4d924695766116861904dd575e15f82df062d57562fc959eaba70b8c7bd55d18c261baaae7c28300bd573622892c2ab970f442618418ab9300cc03055c7899e4c12adec01d2b7957161c48b36ab8707e40b155c186ba0d4c1e64f6b85ca3dac98855bf9ace35843c48d64ab7b00ac20654ad805a00aca5655bb85be0c72adcc0e9040156de11682fb04d956d64248041018a01baa8cc1132a3156ce01f8142ab63135c1ef8434ab5f440420c95ad8022005c12955ab887213aaad4c3d91019569e26686b0ab4b12342d155a382160582ad0c30304e5408e2cf85a309b20f64847941a8e5b3cb4396927e84a3013c8118250ab3f013c128559d84d20922acdc5dd085218d2accc6e50b3e168c1f3880ca39f473c38c559789b2125aacac5af03361d8c40855938d3a19148fe55918d3649ac79d8bfcab1f30ac1cc8bf4aac313a474750e183ce12fc870512f841e0ec61d883cc90eb20b443a444d889a1c2a7e7c4950b393e4634d88229edb0d9410983cc8c171a6c37785cd1f823b6499a944f10b621840f38831105a1cac33e860b00aa0dacab0422386e2088c7c88fce905f03ac25f8f6c9047172c411882f225e17aaac6c04f223937462af8dd0ab1718243008e84a5ab0b8496a4729903e1fbc2f8833b0a491bee37d87291e9543a687484d10ab15626155829d0855403e075900e9feb01447fa55878c3e42baa9dc035020a06e4070819b2a760182ac2c0f9202b07ec80a5583810e0bec06a558189860f4420b557f88a24312abec10503ba066a11ac2b3055e08d4346557b83c240ca984c113261155e63449316aaef1754347557581c6018aab9c5db222155c688f938f834e4e3aab7c2ed07451426284853aaadb11e4346556b8d1212629e1c137278555a61958344a6571824995556781c207fc7d38060a317462c38651d5a3aa1c2aab2c32d221944bea21823905220b526e8cf51225e216a415c5c910e221cc43a881f10561cac6e85563a2220a949e855618d3a1bc447c85cd0cfa4fec9ff84c50c1a0884ab0544f8cbe513aab0c0eb237d1de601c8778a4a712f4929531185ca4c42784c1fb1e114a2606e9288a1cf036c8735221821648828dbc46725213e6e30491b71f36098a7cac6091f2a4912aafc7810e72017c0038260aabb0c8c19080d4aab73caca555559807e01c2aabc81f0be1555637985650e15554e026840aaaa303f47da5361a6c232ca436c86d2269553e16d82d906420adaaa6c2cb07720e0a99fc09b267d138e27193130b75552e0218074aa93033c06886bcaa8f1a3c77386389fdb39ac70d8d9d1fda3902aa2d51d0649550e04280890b455356a6594d4aa830534017553f81da02b2a9ed11d0b4545e606e9178923317ec2eb840a90f321e42b68918aa771d8c39a55398c521baaa9bc5050a4954d62ce85a321b607d406a55338e0a18d29b5d36b17f9538e3828ec529c554c628685111ebd54be2ec82450bf554b69b382b6aa5707a47af552983b20754086917aaa4f4f8467054f5a3b653d26a0ce3904f23502999c02f0346506a8cbc7072665335e8cb8cd6aa4b389c6ab82791cad514ea298b9e90a71c0c4295379810a021c1c24e5da6f20aba705cf5f03a936560fd83809b23362472e8d95058238426c4cd8905760b146c84d899b120afc7055523a996481a3d9c7b30b42548626985c2aa3f18cca498f0ca94f0694a5352078a26481aa17d493285d547617982f90d1d546e17982aea77f030c9df551983e2057aa69c5d50bf6013ca69551784524faaa8ac1f102260572a89c1f31ebd43ee01490faaa2330342b38c1caa1f0e3ca5e4fad87163eb2a86c2fd056d542e1c4838b162d542633b8294aa0f0f9424b550586c607dc0af55039a8e39ac13e8e40aa03060c1b154ff860209baa7ed43d0b4553ee18286c0a9f33d7c0e954f7892a4492a7ac02f29e7146c0d294ef29e320342d154ef8b3a167c24c81a51e2153b606a94eb8b7253a60d0859ea9cf182457d51df8dde477c7a854e58e0a538ea6586eaa9c300d40305259820a3dfa69ccd391a4e496470154df973e53761c48c1ca9b7045c37554d9a9960d8aa6bc43b0892350aa6ac70710a5534e2ea86931fb617eaa68cfd1169d532e19794caa07f012481f54cf8a92533629f86eaa97b0e245984d39a97a34e2a65c331005d532626984f6a98f0c0c13747ed8fda313276bc6ef1dad53167348e9b06e637ba187c2ef061d1cc63778730a0ef05bc83b54c39c82386c13c8d4696372c6c65b54c1993e11ec67154bf986a0e245e354bd8506) (ReplayFast.packedGroup 6 0xa1468c8d691ac6358480e8f891abe35ac0ef831b22ba0044956431b9f2a4c441428d61051234646b4901d1abe09fc6b18f891ad6077c36380eb05ca0c6c15c84bd00aa1f147ce88151f3e434c03f86731e6235927cac43b0d8e03ac25e90a10f3d215e0fb871f02c605742a1801d1ae610e4220843f1ae2346495d8d768e3f35a41ddc17f030634642208d7280b301646af9031022635740f183bb1ad501660ed81dd03c2077c6ae8d751ad6455c2a6855500b2580c6b14059a2ae154c95c8d651ada54540bf8d19030635cc220853102ce15342aa808500b235e4182908d076e0de486a86ea80b301648da800921bd01662658609044201fc17780531f2a106413e87bf0f8a3e746b38f7310ae0cfc02c8f9f23ce05ec6af81df077235aa02cc0e100b2357c38f81032061479ea8a8d5d03ba42661e28d5e84f7433c6bb827b1ac242646b44d1fa3a601dc0378463003a35b468f815ca3c30bc4260842d085e14c42a985fd1aea1c4c0f386af261e200441d51d382fe35a2700c87d0d861b146b88d6705ee40626f2c1911ded36ee30a91e69b53115495f4b1b813607620a3c52f1e8a051a548cb1b0fdb1fb4548856d1355369e2b58cae95f72bec6d34d8585120a0c7134d7f8a8a14f43754d7d8a9615447ae4d7ba8ee2d6a4dac91b136927d62ab86ea931326246bd89f5024a27ba6bdc12102462c424c4c98912ce049c4c34d2f86e60a62695c2e31fe9349e25e843909dd3496010842e9a43073c6904d2381b2474a690c0450289347e19f88569a3b01340a24aaf951e0e245574a4385de0a043a54a1d81ca111c2778fef00c1265e7d184ec92e3471c8e282d892b3256470e8e4504f235224acc959050209ec69349599c060a1c6984953870a07cc1bf494992e2290c0928a1492675294a5d491ba68a265c50e48e984f60a0469648e784724aca471c5c12c720352468cd1f11a2348413e8dbe91af04640d648d19b7609fc68e48af9a56234470088af1a5623447008d2491a334ac142828704f634ba457c27f1a45228e07b819100ed227607b889b808601ca44bc0f700ed221e016959e910b142c9e3487d9292228c442888710fa18ec44b8087019a032c044889b113a422c636489d9136161c0138023084e147444e835b16c9227638280870ba603340658089211618c244dc0cb0192008c012826d1136109c0b2489b819a032c0448087211618ca44cc0852a9a480244bc94911d222bc3268958910f0fec442c949110a246c32f889a910b2524331865d115d21f6041802300360214442889710fa07540a2487da3e2221446b887d026e221a44bc8851292008c00d8897028a47c444e4897842621f2442d6391109223e491855f1251221646b888723a221f64a4887d112d21fe46b887f11a2238c23d8884911335fc6bd48858112020c0428d85110a37940e08d7c910b022404180851b0a36a243ec8991292020c011801b010a223c32f88850286074443e48859292223c32e888911ce0e441fd8884910f0e4444348899292223c32888990722476444448e791324762447c89907224764447489d9266197c44e489991ce254c44c8389121922664a4865f1131239e4a4889791ce197c44b4953ac8e03240118085116a4e6c0ae489987122262451d1e11146197c4a951e1a3c22522b23d419077e48126ddc281051236ea43ec39110f918be37186e70c5d59168458690ac870b9c6a54e0185020a241438e00ac830fdc8e552d98dc64b62848c087010a4242b1fc089010e1a4ab1cc089010a58e42d0563d8a5a103ab1dcf9d083158e604480cd019202143db544f8d36513ab02c5d32c0958de32b86f327974f2c3d148fb896e11e447d5635842604dc8a45633ac620a84a1a5631805e06aca0d562f8baa00ac1528335222241e41c284db0356125ab16c087011241e2b15c2a5256658a616c80f101554abe8e392af0d1d589e26d905ea7cf2a2c5de823d162d4f169f393c516a558963de87fcac47069c9cd458f86da163a806d00d2b01588625880f32c3f133c27c561d854a452a940d281269610542d385589eeb3dd42f4561b85c20982b0cc01704c1585e399805eac2b40340325613896a43d29d2c5c9274943c606f9581094643c2b08c0fb05b5583e2b38cae937b15ac4de4a499492049450d560d8ad62702b05c15d005209d2b04d58f19e152bea5789c49ed703ac7b55493a9264c4c2138670ac0f176c3475439854a0ab412646ff8dfe50e2244c5cd0d321914244539785224e5a411c30910455816adb86388a8315047865603860248b2b00c3e50b2a127aaffc36303ee536c908815eabfb0e244c652c98b464b242ce5327a2624c9aafcc6eb0c723d74afc55fb85420e12832c01f20c957e6180835704d953561c7898ca5fb53540174d35891a4bf2397c3990dea193469a872f1f8157de27084d921c536560fa8d94aad3532c9e04e378a26541a69ac25b2ad134ae71b8d351a5538de71b827d04f2384a71bce07050638daaddc0e305121b24add55f580a2038c16f80beabe714fc91655f1ab9e0a0c949553f807a54fa73dc66915e239ea84fd129009a427a8f9c50723e557be34d867caaa34e8c1c254b5809a04f2758c6f523ed342627095e695f73ac457d8d08a54b3ea495252ff821a04442cf5171810e0bfcaa84eb18382342274fc2ed04c5))) (q (ReplayFast.packedGroup 6 0x35e46bb82eb0892206cb3081e12d2217f4399873d1f061facb4b8d630c56187c6bc8d770d864b4487b8d72ad2f087c173827904c14ae607b8d19006e03fc6b880d7018602f425d84bd097e13046b78d6d1aea35e41ef855327ee56c421b92b90c560cfcb3b8d6304be3ddc0314d7d897612f425f8d6f1ada35d46be95b0ad2b059c0ae55f185be0aecaf856938a6205926d8c1e503c235746af8db11a563462b48c5531ae93bee25f8efaad1f10dc06b8d71230a03e422c845b1abe34646b98d7702de57aab46c1fb0d1241a2b35d66b1acd3e266b48f891ac15a2e33982b6ad13133c94d56878bfa1afab42c0f701a959f602b967cad0735d4b4185332cf635cab41cd750e3e1ef474f816701ae105c00880091ad201841a983510e6e358c8d68d6aad03077c171881aa9b301fc1748f9e9d3f5364b3d8e9f2cff05ec6b4567b830635a2a6cc18129b1400e17082e71ace400c6b2567989aa170aa6cc17929b259ec6b854d982fe054c25e84bb098235b46b78d7901120f7cad88f0d2cf21c14315806b29b13a7e0a984b91a32064c1a98355069a358c74f967b050235c46bb84bd098235b46bc861728053a7e68c815302ce0cfc05984b91ae6064c1aa834d06a235acb3d8d71097a111c6b6806728061ccc2fe8e9eacf759ec07c967d86ca064ab3dc153029e059c19f8d7323a634640c9835306aa0d346b1967b1ada0f84228906c9d3f3e0c74f567b816602f425c84410986132c6b78d790112035417f82f91aca359c110827d04be3ddc03356798972022425e84bf098235b46ba8d7907be10b4036908cacef09e4b3acd6906a6358ab01c17d1fc945a67ff91688fa34a543e855d983b607746ae81810a86044c0af47d181d207f41e88055097602048678d672bb2580c3e887e51f3e077c0f081dd1ad635d46ae81132cea349c6b981811fc959d604284bb0d8e35e484691610ce6120c2c381d926b1228e4518d68ace74a143f3567183f2057ab36c6bf1af1580e25d83d11f3a10642fe846f0cdd576616e82df05c20b946b28d632bb235e294ac043087235cc21b960300e9404e13b821d05c212f402a80eb018e138426d8d751ade02048098d5f03c249447cf86031f3a35dcb368439252959b6ac08533252b591c94a5013810212f402a965b20261f147ce8f731f3e097c0f2833f1b623572b05c4190c0635da695d65b00aa359c0758283006e018c39987bd1f0634ac6b182e1043a571c12f8d79067e138426d8d751ade46c4ac081e50a62455c6ae4d2bacb6359c0758283006e018c39e87eb0e761e7439987bd097259b42fe966f1af2138426d8d751ade0204ac085310a6635cc0be960b2a320d746ae8d6b03c634aab37cd67050603ac17286c7238e0c6415d8d64acdb12e40758ff71ade136c7ca8d78acd70ee46b45669845a089416c5667844a3584b32801f08ae01cab32c22d0472031c07b8d6705a6115c1168d65057600b4217861f1aee0a1453c566386d20eda809d5810a6207ac809566181ca018ab2fcd67078a35a20c6c043031a35a2b2ec0eb0d9213bab2dc43d087234640c78d72acb30d4c6b4565790923582b2ac1811dd9580626c9600aca70d3c6b4565187a235b4b27c45711355936029875504a61f5400b8482a4f301fc93c564b83b607846ba84d30a86170ab0bc11323514ab61318d4b1f06000cb0b4f2181f23c8421b87509e433c840738d5f203a35a2790cf051aee1b1417790d32c923c82869c27f04ee09f46bb8d611a3237947828d709bcb182426580eb0d8e0c6c6bb95c71a3235a46f2901d1ae6357c69384390fca3e7420c841d07a2434c2998d6f255a35d2b24c60909963e747d48419002e4912b23cd732c0706446b455c781d60bbc13e843d1c9d567e25795c6ab0b039c0f0800ea97752ec6b28f8f0f0a1ee435586730cee35bc2cc8d4ca97713740fd82fd22e60dec07a922f0aa643648ab835f163657829a2c0b10c0209fc7c787850f7252ec33986771ade4d146a654bb8d8a09fc43e82e120f613042668d711aea52ec00382211aca0bf4ac28d1900c61cec3ce831ca9771b14300827f05c209847d48f218f360c72007c6c50c0209fc170915500fe01f40078d651aba3c84130837b05fa0ae43c282b30f7219cc355515585c2014c12987531f4a086c11088150572359435591551e6619cc1bb93da9487180445b8a42a68b09fc0ed80bb201e139485091851abe07740f094baa143135c362860104fe0b848b98d651f1e1e143dc86ab0ce612bc9c8500f8d8a180405d81db05c235c418d8d6d09ae0f7c9a2954d1ad642848b98d651f1e1e143f587b9201e1aac2508673093155360f381e3297735d42cc8d5ca68b0f7c26b86c51aa6127c250867309da41ec40a87e8a14335c418d8d6d07be135c36286010176076c43e82e1214235740ee81e51abe35d42a985952b624d140af8163003a0cfca7282630bb61e14acc87eb0942403a9a2c17d1ae644cc7648b04a143180405d85991aea07846af8113268a46a46b28f8f21421e129a2c0c510fa084495b8d68916f000c00788b6a623045ca7253098162154ca8c816702f2019c68c52b982ca47fc08a90c0a55b07f40ee92019aba076498451e78786357a86fc0591ad1434e00882e501d612f402a87550fd603ac7cac6c709dd0c6e25e805508763e54988828904fe) (q (ReplayFast.packedGroup 6 0x1846b0803107ae11542fc842d208a151c89441ed9a5e35c485085bf154e358c0ed818d03d207b468c8d5d1ad601f4176874b04fa597a850c0e501d259da2dfc5fd1ede35b48508d1908ae3dbc6b680d10b7d42862fe8f6f1ada03448d690a10b7d46b655396d11ac542862fe8f6f1ada2a9c6b180d12d0e35cc85090af1aee0a048d680032d955a1e7b784531ad93dbe6978d71154e358c06880cf097a07dc0fc81eb1ad635d46af82ed01d23dbc68c843d2d6e5ae42998d732daa35e4b43871d050211ac6bb56d59a5e35c47b78d19087a2a9c6b1805303d6357c07484bd03e2357403e81db03ee35ac1768f9f0e6e3e7421986092da701840048418ad732a9c6b181f71ad60bb46978d7103d6357c0748f6f1a3210f425e96d30c125ae46bc56d38e3a09e41408d61252235dab5cc0d1019e5a1ab5bcaa71ac607dc6b582ed03b607c46ae807d1a5e35c40f58d5f01d2014c7b78d19087a12f47cf8f9d01a2033cb5b4f6fad725b4c0c08f6eada734bc6b881f91aea35cc9df84390a6626940a88c52ad7334bc6b884bd03e2357403e81db154e358c02981eb1abe03a40fb8d6b05da3e7c7ce81f91aea0344067843708da35cc29996b7883a46d4b36c5fd2cd94efeb5b8d729edf030c03b4d2fad725b346978d77154e358c0ed82ed03e207e40f58d5d1aea357c03e80e1277e3dbc5538d6300a6076c8d8881b1ade13342648d791ada116c1ef92bea77f34bc6bb90a108e25b3a9a2cef91af134be69780e1268934be6978aa71ac60a040ed93bf1ada180c22195af2da30bb4b6653bfa77e5b3e06880c309f946b65538d63050207e46ba844b23594efe9df8d6f01022a9c6b1828103f235d4697843708b242848d6c0670e6e46b4b66c1f71ad54efe22893bead9742845538d6300a6076c7c596c980fa07c46ae56c785020bbc52156c5a3820ada928c5db0d1218c2697caa71ac60a040fc8d75098a35bc6978437277d34be9288d79016607e46ba84c91ada34bc39984c51ade019c8508459277f12bc9df4d2f9f061d8405e8aa71ac634bc2fe8f8f04c2359410d801303b6034406781f103f235746ba84c51ade0f7c3449095856e127c1b490949a5f3ebc0fb8d6b215202f45538d6301a2169c2628d6f07be56c40f88d5d23664af43398d65044234bab5fc4492d7d5aa607380e32cef357c0c68d18a0930b9482455f381c6573a553d5f31a32596455355f3819e59dc0b38433214235e46b4835304e65aa431495f2acef5b140f58d5f01c207c46ae81f71ad659dc06180cf00be1ccc39d8faf0f3a596413695b7043608946b28d611f8e0a4c6b382b906495b1606780c9006e3584112826f04da1c141ad815522d15b0e30f826ead7f12fc7fa56bd9aca35846b382d3057629ca553d6772b6e033c136822f0186007c03796671ada35940fb81f103f205440c08d6b1aba0e1c6ba8d7306e614cc55356778186033cb3b965904da007c8e9d1d300dd59de0678d192d7a46f413996771ac15af6b5e8d771a3201440ed80c3019e17f430c861f0c3a35e46b684cb03ee07c40fc81eb1ad635746ba8d5f05e21c4c03e80e10e9a1d4c7d088150d5e5afc13695b70436359414982b906225b061928d66ad7f0324134967706b605548b48d60ad7b346406782872d7735846b4835310915ae67798d18ad6f030c0f58d5f02de3464b0cc1672d4110ce21990a19ae605bc9a24433a68a42846bb8167019e35a42198d6306a609ccb54826d0c3a14fc7ae443381a2059c92890a11aee5acc6b680e103b601440fb8d6b05e207c46ae807d1f3e3ea47ce84332c3214c4b5ac46b0b0558668da841f00ba5862b59c54721ed10ce2fe8609086635b2850d0a1268b07ac6af50a182de35a48508d72a4a31334854c1f91ae94286854863b02ce1a5c06790a11ac60d4c13682732d5208c42a39392a153132c26684c1098e35b46ba8d711ade11642a050a185020bbc0ed81eb1abe03845218437088611246b690a91ae141ee112916ca0931b1418e47b990fa03548b982dd06020bdc6b28d631ace01fc110904904c2038c9288785268a1ee4224907b1ae219dc8508d6eac2b12e42688d710892039427751ff805221f40fb8301046208bc112835d214e3584b56815d097200dc143853102ce58546b691ff13e958562ff84432c2a1072b58c0e51fe95abe26f8434ad5b07dc0b256ab89b235d2b54c26d00520582b53c0fb20495a961ad86eb1ffe045c762851cad47118c6bb4eef87a210626c1c45d1b063bbab50c04300dd5a7e22e8d70ad2f3bcc6b8504990fa180c3008d6d209235e2968c437253547866bc86c701a6109c21491e0861f131c18750ef83be43ae1ae8d6a8f3f01fc3158d6d00aa18646bb80d7018e030c06280c121d6346407c80f52d0a35c46af8d67097a1b2416f82bb050a3e9418c81e10f3e35d43f595d91a4e35ca875c62b1ada18646bb85fd01ae031c01b8443050e018c87787330e7635bc7d790eb0f3a359c16f82bb22be0c6433986c907b235c42578498a1d703fc6b890eb097a13046b6862b1af143ae07d8d5f01fe35c406b80c3006e17f403f92d11ada43ac298969705d20bac6b58d790c4618a4b4d569d8b8635d2b4dc35d02ca5a6608a94daad2f014440d81dd03be35746b5835d22ad4b4607d8d5f01fe35c406b80c7006e014403f862b0c3e) (ReplayFast.packedGroup 6 0x35d43c784bd097635b46b78553218256c23c7c02b022a045c0598739022635740f1807d016a1dac6b1805304ca02fc01181db097203541a18d750f020e5c0148d71202e03e46b38d1904fa1e3c6b684c31ade1afc2fe8f8f1aca1a2495b478fa1825a3c91f4343897e13246b88d6d01fe430491f968f1acd099601181db01ae428406a84d51ae102ce0898d5d03c60e5c3b58d63022a02d4011802903b635e413280d7214203546b884d109a6133c6b68d751ade1824389858b016620ec3e995a710be0d0633992b71ac902ce8508d7109a635d42678d6f0b1602cc40085b084cb35e40898d5d03c61dac6b1805300fa02d461f8f0b0ea602fc7cf8f7310023e743c78531029a42c46b68609236a107c21b801707aa0f4c129826506860d04aa587211a322164220844300ba1c2c4e350b18a62044c6ae81e30056008c0ed85531aea1c4c2da930f0b0e162c6b88d6f216e13c46a9478f8226357403e80b503c61dac6b180531e161d4c40a8f73005642c46ba878f0c1218046b68d7708aa10c23c7c713072e1dac6b18115022602d401481db2b4e19cc95b8d65243e0cfc3c78162a1633c2c01590b11ada35a43b58d630c12014c0898d5d00fa02d40f18f9f0e6e3e7492595c302ce05fc1dd96d31a31492e3b58d630c12014c0898d5d00fa02d40f187531ee60e5c08b8115003a00a419f8355243e09946a586eb1aca0874869924b1ac2359c2ea943923393c2e26684cb098e35d46b68d6f0aa656c261fcd790ed6358c029811303b617f461f87030e0a058c3c78f0b09721334b4e4f0b8ce617f46bc8d5d03c601f405a8753102a1ac43898d752bee076c2e1478f822635740f183970ed6358c0298115016a00a495b8d6504420dcc3c78293053235a415c867702fe35bc68c934524f209e487d8d60987f17f46bc81131aba078c1cb876b1ac6014c03e8117022a02d4081802b003a00a437585db0ba64adc6b2838704420dcc3c7829305320ae433b8d6f268a02fc93c8f87033a09342c38d611e1608f46ba8713187d4d16015802303b612e426684c1099612646ba8d711ada13c42a9906c8f1f01f405a81030f1e3e847c3874d033a132c26385871ada35346b752b787020ada3b5d6590ed518b6312862d0dd5400e24183692d15184e05b8d79099617f403e81db02ce058c38186eb0c2635dc22190df0e4502d616e8029016a09b48018d79016a0cc495b8117016d4ade05a82dd005209ba801c0b505ba00a413682f11ad6594c05a476b805209b205ec43d252a346205bc6232a7102d616e8d6305de35e405a86bd1ac60b9c6b282ed1ad602dc1bd802b0046007405a82ef1af200a40ed8687017a35d43b5855520511daeb46851b0b8902f66b182e71aca0bbc6bc86891ade19cc1768d6b016e0dec6ae836905c2359c0ed802305ba02d4b428d19234a357c05e80b9020600ac2c5922b0eca1dac39b87d5102e120c2d7800907a214c46b690f727ee35cc21b8d2e816f358c1708d6703b6008c16e80b505da35ac06a82e71aca00a41918f32816b358c1738d6505da35ac1778d7905ba00a40ed80b5076e0adc198868706be536a05ac2ef1af2136c6b784df1ada0f442708d75200635c41738d6505c2359c1768d6b017a02dc05a810300560074011836928260dec6ae858b24561d943b58f9d0faa120c3398ea11ac2087400c80371a32433c94a960aa0070bbc6bc81db09aa400a8ffc2dd0b4e076c95b83511f6235740b181030a62151c6b6843d23fe35bcac087bf0ec64af6b31922aa3ff3ec401581db06a2058c95b91ff0772359a8d9c4db0d0a46ca8ffc2e505be35e495e8d64a3cf35cc0b791e69fdf079c02c83511ad535fe89d8d19088e35fc6b38fef08aa35da7f7d0a11fde57a40338d61050247146b14fef89ae12fc850873d0fd613bc36193449aff135c68c8447097e42848578d772bd63fbcb2e422fa3fe08bc1188d7f1ae608b400f95871af2359406384d7084635bc34a86772a1201cc68c5509888e31828ffc02d086a56c4b578431018e13746b78d79010254246b18455045a359417582251ac235d48508d7708ae346414380372d7e079c8ff8d6aaa13020426e8d75086e428410d805305de11546bb86c32a1234640c68d5f1df7078477d55098c020bbc14082610f0a1facb0a53d781fe13f29dfc32f27ae4f92983cd6b03be4262854c27d2ae93ed626f81db05f25a1400d887d260e35da7d2cd63043a35b492287851f523dcc3e38fa51f6a35d429996469f6b10cc6b896472142358c6b6821d248a1e143f58d270d8e1b0c6b390cf1aed3e9626582ef0c12014c0c68d5f083e107400880431f4a35d42198d71214210e43a995d91ae53e960c68d5f03c23e7c06b80729edf0be47da4d2f81c22a9e0b780608b7f0baca84446180fe0aec7d2443381f23c0a0f6c1db05ba0b94b428d6683b707b468c81db086e030c44d41ed83b634bc6b88f6f1ada034422396b31ae5076e6978d7103b612fc85441dbad9a34bc6b890a108663464b6481ed1abe3dbc6b68aa71ac6014c0ed80d101860bb405f8773040e059c9df84610a8e10b4010807088675b246978d71214216fc5538d6303b610cc6bb82812da21d2a219cf6f1ada03442198d79235b185c85744339a5e35c485085bf1ede35b45538d6300a6076c068843305de3e7c3a5873704f2))))) (q (q (q (ReplayFast.packedGroup 6 0x3dcc0078d6b04ca34640c68d5f10d21b143638d771ae23c1423992bb1ac23c5c7d242658682014c0898d5d00fa02d47cf80b301a600ac0ed82651ada1824b248d4b08820cfc6b48d7307764162132c553086a10b42fe84370e95003eb5480d3018a076c17e800f1aca35dc1108d1f248a34641328d6c868302cc06980c50226357408b8115016a00ac01180b1017607940ee81e31aea357c6b5908d031a46941808d791a32359c6b1827d04ca35b472795c7086e13f46b8426583b61ee42a98d771e2a10d2059c1131aba045c08a802b0046076c3b58d6304ca035406b836f068235e42e28d6f0d0a35b441d8d5f01fa5a9c6b380b303ca35d42a98435085a10dc8078f151aed02ce01181db04ca035441d8d5f230a0d046bc96a71ace1b1c260836f01ae02cc6b5876b1ac6044c6ae807d13ea455241dc6851ada0d046bc802303b600ac41d84cd098235d46b8855320da13c48dd483b822635740ee89f50b8a35bc1a08d7906de008c0ed826501aa035c3b58d6300a601f405a8103005600a405f87531f0e205441d92790d623594339909493eb1a146b683411af209943b58d630bfa180442bd0af1aed20ee0898d5d03ba01f405a802303b6099406a80d70ed6358c02987550fd61a146b685c51ade0d046bc802b107617f4300869d2b6210bc6bb8553086e116c6ba886b1ae120ee3b58d6300a6044c6ae807d016a008c0ed826501aa035c3a98815017e3e1c3428d6d0b8a35bc1a08d7906de02cc6b58117022a040c0158d4b24f20cfc6b283b706d206742c3849f0ce61a2c35586eb1c02155c6bb861b08691a162e28d6f068235e41b7802303b6099406a80d7016635ac3b58d6300a6044c6ae807d022e02d4081802b0c12132c3428d5f03ba02fc3a988571a9644041298f87102a35d441d833f002e19cc20f86b10b52598c0ce468581ae06348c2965b1c9e34622e2c3411af2131c01181db04ca035406b80b31ad61dac6b180530226357403e80b502061a146b685c502b2154c1db8d7506d207947c0922a8b8b1a146b683411af2131c23c836f0046076c13280d501ae02cc6b5876b1ac6044c6ae8117016a040c01584350bfa17148348d748d0b0d046bc876b1ac618244fa434184ca1afc0ed8113022a045c0598d6b15ba0d046b785fd218227d46b643418d0a1a241a086ea95bb099435e49f586de008c0ed826501aa035c0598d6b0ed6358c0898d5d016a040c26185c51aea215c0ee8d5f031a4614b2d871d1a31215e03e8d4b2b5e0cfc42b45c580a601f40f28d4b017e0cfc7c392bc86df008c13280b31ad61dac6b18117022a00ac61f8d7706de35b478b84630b890dbe0598d6b0ed6358c1b789f51af10dbe011876b1ac6099461f8d77022e04546dd86be86870d446b4434186be4b02132c0b31ad61dac6b180530226357403e80b5020612e413283411aca0d0c56e8d6d13ea0dba56ec3430ed6358c13283411aca12e406380b31ad6014c0898d5d00fa02d426e84d709be35d46b78d7903ca162c3aa87d510ce59442e2cd1904fa59aa1a1c76b1ac609941a08d65016635ac0898d5d022e17146b684dd09ae137c6ba85a51ade35e40f2858b0cee0d0c56f45c595ba35c43b58d6304ca0d046b284b900a6044c6ae807d016a040c2e2836f9af2138426d8d751ade079405f8f8706de48aa2e2c2210972044c6ae80b5003a4914304878524f21f1c0f285c51aea0f4426c8d6e95bb09941a08d650972031c0598d6b0ed6358c0898d5d016a008c268903709a635b46bc8d750c12079493c4265816635ac3b58d630226045c85082651ae235e426884d3099e35b42d289f515ba346407180e11ace0efc6af4add9aba42846b884cf1ade134c6ba858b09a235e40c68d5f01ce359c56e90cf0c652b766b190a11ae213446b6860915b90d060598d6b068235a4241c35100b10d0625c80b31ad61dac6b180530226357403e80b5003a02fc3a98f9f0eaa3e1c7b98f9d0faa0d046bc848309ae133c6b68d710c12171400b924513eb434cb3545c58972031c20c884b086e10e468c964700e1120e0898d5d00fa02d425c876b1ac6014c05f8f870eaa1f541a08d791f3e3e7406380b31ad6040c00e80291ade0d0c15b8369245635d426e84d31ada35c430483d11fee106468c843710ae052c03843439ade35e425c807d016a014c3aa87d51f3e1cdc7ce8753102a19cc89283430b1635d426e84d31ada35c430483d10d561064274847e868712e4015801d090612041e884a11ada103421b845708aa114c68c8d7723ce0a0403343418972040c01484df09c2136c6b68d751ade162c91583d1200502ce3b58d6300a6044c6ae807d022a02d40818029072e078c059826506863e1c2e284b909be138426d87551ada35d46b787d50b1648ac1e883730682120a2e2c3431f0e02cc13281131aba078c1cb876b1ac601f408b8115016a008c01481db13ea17f48608dbb1ada35dc61f90171aca4adc2e286730d1235d46b784c90b16593280bc1e3016a040c015822106e649e47c7819d09861df42c38d6f1f42127c3398298987f076c13f82811ace5a1468c45c5a56e1a1c34486eb0b4615542e249f58d7e02ca41dc59f093d1f4eb5791b313e91e3e2a996ae868702cc13281131aba078c3b58d6300a601f408b8115016a00ac01181db0e7202fc25c80d50686) (q (ReplayFast.packedGroup 6 0x346229bc00f03b607846af818d0b6a3464ac087c50f8e3dcc39e80670efe02ca29ac2e10612136c6b784e11aea02f404090a10972034c0ed90131a3200dc6958ff508c307846af4371861235e426d8d6f09c235d405e83d10102086c02a90a10972003c0ed8255044a08b46b08d6505be0aec56e84610ea63e7c8df86c90f223e748af8417083219e4b4985370a6a40241b890ea95bb034c0ed899f1b6127d66b386c92d52137c26b8d791ade09bc112822d1ac235941429182933f079c875422f845e5b0a21ac4dd07ae154c21a497bacb24b82358d0c91ae90d3e06291bd1ac21cec3ce800f069e35ac1a988370d62077c6af46b181ae031435882751d8635f46b291851f8e357a1a7c0c5237a358406b834f1d8657c46b2485f806e035c69780631abe0a0c07d8d668fa709f417096a9001e076c39b8fa900ce02d43bfc167067e05723b5c3d72d5259742778d770d8e36a46bc460f888235b426890ae8beb1dfc07c8d190bea359c6bb84d51ad225ec6b1827d05c25aa400781db133e17f430786150ed635cc23886710bf2358410e82611f061cccae781672d2a0d34a66815e8ed735dc30b8d6d0bfa1dfc07c8d190bea359c26a87d312f6358c13e82e11abe5aa40b7876b00ce557c96a873b0ee602ec3ce885e933f1dfc26a80c50d7d25ee06286190d7d1dfe3bf8d7690bf0c5c1c981fe90af135427e483b81fa13549f747d381fa1dfe26a846709f91dae22091ad1ad91ae61eb8da88b6b003c0ed85310a66057c0be8d72874f003c0ed815f02ba14c42a9833f1aea1c4c7f985b5074e0da42c387688d63014476186b91aca358403f82e9006e3e2a27fcfaf0d2e076c18086b11aca19dc27f8d6d0c3e48f46b0915f1ace09bc012822f203235c2358c35d2b6d13fe7d7867709fe457c7c444ff898e1eec1e8867708fe217c1cb87cd0f7a18ec6b3876b0bfa1ac420c841f0d5616a437c84e90d9e13fc38c476b86ba4b823b4cf5f1ab91d2e221915c8d0b07848d8462d81fe3dba309cd670beb0f1c6b445c5801e009400d8027011221f46b78d77098635b430b845b248111ce3448de2868318248698265a20256b420f419d8602594c13640b38166018a05ac27d215202ce003825e80b70a0445b8d4a801f02d4081802b0226045408b8d5d00fa02cc1a0800f1af20be418282ff0606359c6b58d651ac65aa41b9805300b606746b6878f1aea1f4c6b7922b098a3e020cec01d016603140078d7905f2359c1818d6308e65aa41a08d690b8a34640ce8167077605ec0338ffd1abd0676059800f1af20c0c6b1826505fe359400e80c505f2359c2399005067e076c0b180b3001e35e41818d6304ca0bfc6b28221016a007406282f91ace11cc13086031aee014c0898d5d060a35ac1b996a9022a0e1c1a0807d022e040c01496bd0c2606743b48f870f2202fc14984c9057235d412685550be9184e059800f1af20c0c6b182f91ace02d402996a90682044c6ae807d0b0e184c3a684c3097a35bc7758d708c2702cc0078d7905f20c1408a811305fe0e1c6ae8d6b1aca0dcc00e80c51ace0c0c6b184732d7a099411080b504c2180c6bb80291f424a1c14945c582fe01ba239c27d23a63462132c0b3001e35e41818d6300a6044c6ae83051ad60bfc6b2837304420be46b396a90682034c03e80b5020600ac3be8fa91f421d8c7cf8299033a130c339826480b702cc0078d790606358c17f8d6504420be46b396a9060a35ac06981131aba045c08a80b50bfa43046dd8d6d1aee09fc80b877f04c1003e1a080b30226357403e8117022a02d40078d6705e60bd46b28d6308e61df402d85fd1f1e09ec68c8d69050235dc2e28f151ad917166b1805309961d34070909880b711cc3be80b3001e359c17a8d6300a6044c6ae82f71ad60bcc6b28373044204541c3834100fa02d4785874d0b8a35b4304924504f635a468c80e100b6357c0bd899e8b8b02cc0078d6705ea358c02983410226357403e80b508e63c2c3a690a11ae20bdc6b582f31aca0dcc08a838701a600ac21a842f0aa6116c6ba8d770e261804621447382263574059800f1ace0bdc6b582f31aca0dcc17a8d6304420d0406980b5020600ac7d0876305320674339867704cb161c24f8d6e801f02cc0698117022a00ac014800f1ac609946b6862d086a05641384265801e358cb5482651a32132c0148115022e11cc6b481131aba02cc1808d6b05f635941b98115070e0d0403e8117016a00a41a982710bfa184c39183bb12f511ce1448d771ad20d4c138861d2ba1099605980c5003a474a007c0b3018a0074007827d21a609fc68c8d6d203635da007d6a9068202cc06981131aba01f405a802b001e35d426682651a3211cc6b685c50bfa1804b51842e8b8b11cc6b6818d1abe014cb5487530f3a031493a92791ac2359417e8d6b10d21b14b51875088e75aa430492751ac237947908d7084cb0d0402981131aba01f405a8f9f1f3a1d4c7b981db04ca35b430492451a96005c003833f083e3e2c298816702c509961a080530226357403e80b51f3e1cdc05980d3022e045401581db04ca0dbc21b8f17210635dc2a3844b1ae50dbe3a596c70bfa215a132c02b02ce053403384370859003e00784c1099635c4abf8d6c801f095402996a9068202cc06981131aba01f408b8115016a00ac00e87530f3a) (ReplayFast.packedGroup 6 0x184cb5480bd1a32076c43e80d509aa35e42ff82e510de0c7e7f78d68845f184c18480bd1a32076c1178d7710fa0a2406a831f13ea35b418d83712cb209d218fc0bd1a3235dc22486130d920a2418f8d6d084a2b0218fc5fd017a346430986c905125aa418d8d7909b61acc6b78ff70f8a1e74add831f1aca0ae4798422f8c2602f468c822f1ada1e042fe86191af20b9436387d1049a0c6614196ba849b5aa405e8d1908ea00c40048037109635843e285f9044a1e7412682b906311f4636384bd017a346421e96a921451e061178d6d0c260c2405e8d1903b646f46b08037050611d439d879d2cde09bc1b89216845f187c117861f03b6137c90b477f88ce4a6a33cd4d91f52487a29ad5b71f860b6223ac43d2cc1117622390a32cc109ee17c9046833b5964b49418d88861c7205ec45d0bfa063405e85351acd02f6b4b818d08ba17f413d8d6d033a35e423a8d7710fa076c25e843b0d921dfc18180d509b602f46b787e507a258ea0c6c45d033a35e423a8d7710fa003c06280f71ace19e46b18629031a0a146b08d69109208941a59168831b11740ce8d790cf2358c314862308ea35dc07b8d6701f235c4364827b1ada10ec25e85fd031a357c0ed965d0fca1fa47ce879d083a21a4298969b1ad51abe3cb831c8cf309ec6b684751aee03e46b880f71ace031c062887d187e19e222ec27b1ada11d46bb887d08ba358c35780c5018e03dc07c8c3f1ace19e46b846af84f635b423a8d7708ba358c301819d1af221f40c68d5f03b61abc3bf8d670c5a0be429b8d7101aa35bc25e843b09c20f446ba84191dfa21aa3bfcd6304f606746bc84751aee21f40ed827f0efe035426a80b31ae11dfe23a8d7704fe09ec6b68603033a35e40c68d5f05fe0c146b28d6b1f1e3c7c43446af84f635b423a8d7708ba358c30185351ace1b24b4b453584f635b40ce8d7908ea35dc43e818d1abe076c31682f90a6e35c406a8d6f214212f421d84e107a235d420c81e10f861dccb0c820688bb06746bc84751aee21f40c68d5f03b60c0cad091c7298e46f48778d65003e358422e80d500de01cc26a8167086e35c4b3485350d925b0229ac18d1abe06746bc84d51ae2428425c967309dd117603f827b1ada015423a8d7701ae03dc07c8d671ae20b7c15d8285097a4ec213dc19d1af209ec22e86af1ac214d46b19665298d14d623a8d77033a35e47da8d6704f603e46b886c90a691abe22e84751aee06746bc8fb51ace09ec07c8d710d9203148de8d630a6b09fc29a87e90f3a1dfa29ac45d08ea35dc0ce8d791f6a359c13d80f91ae21b2426f818d1abe0f5c21796af086e21acb48445d88ea35dc0ce8d791f6a359c43e800f0bfa18ac6b182e104fe11743cd8fa904c2086c10e8d6100820e9a22ec19d1af23ed46b384751aee18ac6b1827f04f603e46b886c90efd10ce0208fda84f706746bc8fb51ace137c23a8d7710fa06346af81db01aa0b7418182ff060a358c6b28d6b04fe088413d85fd04c23ea43cd8fc710d23584364969f0ea109ee0c68d5f033a35e41828d6b03be0bfc6b2807f1f6a359c23a8d770606358c13f805305ba5aa413d8d710d9221a43cb881b097612fc6b78d7507be1e3a0cec4751aee21f4007819d0c0217fc6b18d6d086611d46bb819d0bfe35b43008d630bfa1174062966504dd117623a8d77033a17f42ff8d6d0c02358c22b807322b6349213dc0f91b0506760ce969683db0b947cf419d833a35b423a8d770636359c0f68d73114607b42368d7283db09ec49e819d1ada11d46bb843b0d864284265805510fa063469387e50fd63e7420c841d07a214cc6b78d750a6a13640f6875484f706746b684751aee0c6c6b380f708761b0c85084cb0d2e21f40ed8633200209ec2368d731a4e1f947ce8419083a0f4429996ab1add09ee23a8d77063622746b3419d833a031c13d819d08ea35dc2688d710d8633d213dc4251135067623a8d7710fa003c0ce827b1ace09fc1428d63086735840208225074f0f5c017427b833a11d46bb887d03b603dc800827b1ac5067623a8d7710fa076c1d38d63033a359c07b9000833b0e9c6b19667031a357c3578d75033a35ac0ef84331ae213043c0443388ba10ca3c0c4751aee1b146b888ad11563daa357c4751aee1b1443e81ed031a357c357819d1ad51abe266871310d21abc3e68796874f11d46bb887d03da06346af87d11aea078456e8d6b074e359cb5486c50f0221a256ec4cd08ea35dc43e818d1abe076cac28d6705ee5a123e8c4751aee21f40f6818d1abe076c3e880bb03be07746b58d5d1c0252ea3e8c4751aee21f40f683a71ace5aa4362877f0f03014c23a8d7710fa003c3cd87971f5243fc13092471ade086c6b083df008200ba1d3c4751aee21f40ed80f70f825a146b282f71f1e35ac3c087b5100235a40bf83a68eff06346af800f10d235ac6b4817f1f6119e617084bd0876180cb2e87e51f3a3ea484045b582ce552a29bc4db05f25a1229acd5f03c207749008d7488eb010c2378d6902fe01d205ec18d1abe12f426d8d6f0fa24a54b2e8d76816735b40638d630166358429a8d792b8e0c6c68c8d7708de3e9403b40b385c2015485084b9018e003c0ed8de51af2136c2708d6f1aea02041e880bd0a6e56bc3a9881b1f3e180c7b987331f3a35dc20b96930a660cfc6b980b308ea))) (q (ReplayFast.packedGroup 6 0x9f41a081e703c6077c11784371aea35746af90051eee4c22003c0b31ada001c0c6c5fd1de9001e0c68d6f1af202cc6b684d103b60c64003834122e6359433b819d1ac608840bd861305c202f468c827d001e3e3c3be8fa10f9e0a641b484f9094212042c381970ed1001e0c68d6f0102001c309819d1ac60b84b54818d1ade020405e8d1900a205ec3aa87d51af243fc3cb80b31ada134413e83190bfa10bc1e7831c800f05ec309819d1ac60b8405e8d1904fa5aa4028800f03b6094c6a58007067e5a547c543419ad6079c0ef8d752072357a18ccd79016635b4309819d1ac602f468c827d2d5210dc22d87d31aee1e6c824418d9af205ec0598d6d0c2606746b182e1017a346413e96a9031a35ac18c95b1227610dc22d8d771486154c0f38d74863306740ed80b31ada3e4c30983091af206341838d6b09a205ec6b182e1017a346413e96a9001e17f418c8437084e116c45b816506de1c14aa692511a990c660ce81db016635b47c98613061235e40c683071ad60f7c04484d102f6358c17080bd1a3209f4b54800f1e1a3c642a785470aa647046b98d75005e079c01883191aee112c5214319831a35ac0598d6d1e1a05ec30996a9033a358c17085531aea1c4c0f3854f07be134405e8d1904fa014478b824d11663e2a126c00f03b6059c0ae834d1ad106360598d6d09a205ec05e8d190c2606746b1827d03b61ee43bf8d7682f702cc6b680bd1a32184c0ce8d6304fa003c0ed817b02ba057c19f854f0a8e154c6b98d75097e13342628d711af235bc2fa85c507be3e4c22582ff1aca40147c18733215200c4a6593c11de905ee05d80b31ada02f468c8613033a358cb54800f03b6059c74f81650a8e154c6b98d75097e13346b88d790bea112c3e987711ad205ec1038d5e8167003c0ed80b301760934298815f1d3e0592059c19d1ac602cc6b882fb0c260b8405e8d1904fa5aa400781db0e3a11046b98319031a0cfc0b2815d0a8605f42308d74831b02cc6b880bd1a32184cb54819d1ac60b8413e82fb031a17d46bc8d7706820dc47cd8d6f099e1dfa1b8c167001e076c298815e868306746b180b31ae20bec05e8d190c2609f417082631f061ccc3c287c706325aa438e84411ae6003c0ed805f0012592c20f8d5f0a620c6e0be815e863306746b180b31ae20bec30982e1017a346413e96a9001e076c126853102ca057c19f816725590bee30482fa849b0c6426184c91ade09346ba4319816635c4309819d1ac60b8405e8d1904fa5aa4132834105f7180c2fa8d78849b02cc6b884d303b63e4c96880b31ae2184c0ce8d6305c202f468c827d2d52393c6bc85f505fe180c6b28f8f0f0a3e0c3e387330836002485440b3882a184c0ce8d63017a346413e81db2b8e02cc6bc824d1aca021c978424d833a358c110807f097a02f468c843d0c260b8413e96a900a2003c0ed824d1036418c399853100ce059c0af424d897a02f468c843d0c2606746b182e104fa5aa400781db045e097c3c28f830e6642a4033800902ce057c29890bc845f184cb54833f21bd067630996a9017a34640ce82dd06060bec6bc8d65045e35c41268d6d087a0c6c1f183191aed09360ce80d32b0e09340ce83031af2184c1178d710d8e02f468c8d7705121124560424d833a0c0c6bc8613045e35c417d8d6500fe0c046b582dd01965aa405e8d19001e076c21b83e31ac208941b8824d1ada11546bb83a71aea10d4213826b02c90e9e05e8d19001e079cb5f8031074d093612685fd2cb24b72126c31b1aee1b1c3e8824c86e302f468c861305120dc46bb422f833a184c05e8d19045e13fc144861e89ff0c0c6bc84ff0d8a187e2338d7689ff0b741818d7905f635941808d6b09fe034cb54861f0d5e01fcb5480bd1a3201440ed8faf0f761f3440d86ad03ce078c1ce8d751aba170414c877b0b0e005c4338d6e8c3f0c0c6bc84cb08a235b21f1c03705060aec9498062845f067417d8d65060635e430996a9017a34641178d7705121b141f18d610f1613fe33986772b3e35ba1f1c22f1aee003c112958d044a184c05e8d190512067417d8d65060635e4065800f1ade19dc027802f07ae0f746b6869508862afa117c19d05f635941818d790c2613fc6b6861f201642dc89d83e31ade1a5433b822f25ba465c96f8d68845f359418480bd1a3235841698283045d13fe0ce82fb1aca01fc1808d6b060635e416e86132d5202f468c8051099613fc6b7959f07b212bc77586732aee1034aa6804f0ea635843c8915e89ff067417d8d65060635e433b86132d520c241b8907b2b7d0dc605e8d1905060c6683d8d60845f0aec53e419d8c2602f468c81db045e35c47c98d6f06e235b418c819c86e308bc6b881db09a20354013887d1aee187c22d90b6833b08bc6b881db08f206746ba84d32b0603546b2887d0bea35e433b887d0bea1a44454419d845e35c430980bd1a32003c0ed8371086e110c22085f51ae635e40ce899f03c2357c0be815c833b0b941e884c301025aa405e8d1900a2003c0ed8f9f1f3a13fc0ce841e89ff0b94b548081017a346402887550faa43fc3cb831d85ca0c7434c84f5094211fa1b8c4c3010208bc6b886132d5202f468c83711aee17d46bc82e509fe1c8c7fa85fd006e46f46b044ff817a346400781db133e079c6b584ff02ba1ccc0b3806686e3) (q (ReplayFast.packedGroup 6 0x470a02cc0c504d9003e1129168800f001c06b80bd1a32014400781db00b614c405980ff01f635c46af80b50f7a067402c969502de59646b48d731ac60d442a38d6b1ada077c176843d25b501660bd8d6300b2067405a8007016603ec6af80d7017a3464028819704f235846b483511ad6077c176881b00fe35940c6919c833b001c05980ff1ae2016c25e84bf2d2235b20cbc17b1ac602d47c18059067e40146b2805b0e0e001c05980fb1abe03fc6b880c5017a3464191818d2a36578410d853f04be35cc05c8f22831b05ec6b18059067e02d43d88007016603ec6af8369075235ac0ef956e82f7596402cc0b300b601646b1897b0e0605ea02cc007016603ec6af805b00b235b42a98d7503c203fc6b884bf0a8e35cc05e8d19088e02d406b8051031a06742138abb17c6245c0cb419d95ce2fdc49e819784ae206a0c6c007016603ec6af80ff1ae2016c02c8d6d0a8e35cc2a98d75016a035c05e8d1900a217f46bf8d6f0d0a096412e8a9c80b302d43de8007016603ec6af80ff1ae2016c29880d7017a3464007843d097a46d4ac0841d1af235bc2fe90ed1aca0b9c3a781e100b21ac20bdc0b50f7a001c05980ff1ae2016c29880c5017a34644bd8fc30bfa35849168fc50a9e086c6b692b922fd02d6059805b016a358c4bd870302f635cc29f8f5d1f8a02d4b3a417b80b6001c05e8d19016602d46b1897b0e061ccc07f8d710182003c223885f1ac23f0c112835b22d102d63fe8733000e02cc07d8d5f01fe35c402d853101ae02f468c80b5050209e46bb8d611ad205ec6b9844702de34bc2b780310a3e4b3c2fc8d65208a0b9c6b684bd0e9e120c983417b80b614fc2a48f0f22d902d600380b301f6357c07f8d7100b614c406b80bd1a3202d46b985470a8635b46ba843d097a0784033818d02ce0bb46b491ff1ad502d6223816f00cd02ce02d80b31ada151c6b98d6702f6358c17080bd1a3209f400380d7032e111c2258d71230a35dc05a8d5f0c1e1dcc0b785fd2abd065e02d80b31ada154c6ba80bd1a32359c0bd8d630fa61dc43f280b51ae212fc3b540b580b602cc6b685531aea151c6b980bd1a32001c06b80fd1abe05bc0f082068167359c0bd8d6305c202f468c827d00b614c405a87330f7a3e0c059819705f6098400b841a832f016c29880b50e661ef40598d6702f6358c17080bd1a32001c13e8f83001e35c408084bd082e005c12f833f206235a2059c0b50e66359c0bd8d6305c2016c29880bd1a3210f42208d711ae60bec2a180b31ae902d605e8d191ace05ec6b1827d000e035c00781db016a05740b3871f00cd02d605e8d191ace05ec6b1827d00b614c400380d70182003c19f8707016a35d42a685431ae6110442f80671ac209347879168816b0b8405e8d1904fa001c264818d03c2357c8c2965b08ea02d400490bd0f09063600380d7017a3464028826505f635c421e818c82f7003c0ed817b2cb205720c6d063000611d20bdc05b000e03140a9817b1ada153c2ab922c82f7016c0a981671ace001c06b80c5017a34640bd87332b9e595a0bdc05b02a6059c6b38531000e035c06280bd1a32003c3de8d69106e0eec42481012b0235846b782832b9e0d3c2fe841d099635e4acf879f0d123592059c4c90f7a001c06b80bd1a32014420e841f087a00448c284611035016e00781db02ca59d402d8d67016635b400781db02ca057c0b3800701ae031c05e8d1904fa05ec17d8d71087a019c39985c32d0505ee02d8d6705c202f468c827d016635b400781db02ca057c74f800701ae1c7c38e405b801e076c0b2805b068635aa02dc007016635b400781db02ca057c74f8167067e031c062817b1ac6016c304966c80b7001c06b80bd1a320bb47f48d6101f6357c0ef80ff1ae210f4028805b1aee4b3c33c8d6482f7003c0ed965902c902ce00781db02be59ec00781db02ca057c74f8167067e001c06b80c7017a34640598d71230a03fc6af81931ace0d4c1a88355069a358c6b5940304fa0b840ef85fd255902ce0bd80b31acd05ee05e8d19001e076c0af8165000e03ecb3e40b3817a139400781db02be001c184967f0201001e30996a9016635b40c6800709ba0c7c6ba4007800e02cc6b68613033a358c17080bd1a3209f400781db02ca057c19f816702f61ccc7c182630bfa415a0bdc007016635b405e8d190c2606746b1827d2d52019c21b83d70859001e0038d7102f602cc6b6819d1ac6184c05e8d190a8e35cc22387d30fca1daa0c6c1971aca021c0038d7102f602cc6b68613033a358c17080bd1a3209f4b54805103b60f5c0c68f9f010235bc26b917301aa35ac17f8d79045e17f48f088b7086e3c32117c0b31ada02046b784d7033a358c857893d0c0235da0c6c1971aca021c0038d71016635b430981db031a08bc217917301aa10b46b582ff23c108be05e8d1900a2184cb54819d1ac60b840598d6d09ae35bc13e84dd1aea46c43cb80071ae2137c8ac8d78832f001c6b8817b016635b4309819d1ac60b8405e8d1904fa5aa4028807f24f23e7c2fe83d7031a48fc7b58d78831b02f468c8613033a358c21b87d2800f05ec0598d6d0c2606746b182e1017a346413e96a903b6134400385f510fa035417f8d65032e063493c4197800e02cc6b684d103b617d443e80d5060a35ac17f8d65017a3464309819d1ac6) (ReplayFast.packedGroup 6 0x51aa1a3c70317561c0c37086e3063a098c662834104c21bb420d885b10b220c41a3839706fe4eec14882a5199e334434d94431dca332c2008c8a88371c3c386834307f6332c3288cd0868f0c741308ed30dda1c5c34b8703071e2d24ab98ccf227e334218ec703063a107c61043438ab63d14a0a431d86821c0c38286e1063a0d0c4ce8ed110b6207c1a38c2b089e106c2f8444f863a1b84382870306820d0c1a38c2b155608fc5bc441b8cb22aaa1a3c3fb0b06568c2974343863a0d0413086e127863d1409b8c0d0ab63d44430872b06860d1c2d394a70b3a53a420d8c2f2c6e30ac2008c31182e1a6c32e920c88371b841a093c307b204dc48282650926106c2068049009e2de41c78b3103b20b6c16c82f30421106e60b847904c21b841a08f450ab63d44430872b0f92216c3ec93c3181a241436f8407186213d488e865d09d20aa4367844f094e0354108830900ae022c080434784c20d0418e81370dc23d142ad83431ea22164769885b0fb24f0c60686df0e621a5c10981d9011601241a38c2f04ca305c20d9125186211e4254441b881a0f8e24a868c868f501c61843439ea2216c4038c250a0e16a4109944703a50c761a0831d04c21b841cc8343068e57f47a2855b267a16a41c48bb2868f0c74130839906821c0c370834707c64cf21a3c3410e061b841a383e38ab63d141c4942a868f0d042d386e10b3a098418e834706860e6419586ed1ea23b5c42c86970f4e0e241a2825507c64f0c4c643e38dbe19c4a8f434786860e6419586e123ba156c2b18f4507f626921a0c7030dc61b841a0826329be09846e883e286830f8c1a082610e061c143718347195e33649cf85a91ea24cf420d958e868f0d1c1f1831d04c21c0c36f86e308c254bc2fd8dd1124652c46548b9f0a0e120c2ae856511e226ac097821329ba13e60d18385059e0742241cf511eae3d5460e446187c60c7413086e308c23d44a30850309062d3c2d48f571eaa2cc2241c261063a1184a3083e3071e140c7a8885b100e2ecc2d4858d0e623d5c23c869716f24494215446187c6157ca30434784c20f8c1a084f908c21c0c37186e1068e120c131853b0cca13fa29dcc2b07162d4a27fc6e10dc61c0c13083e3068213e4230848304c60d1c31d8fc12a16216c3f78c0d1e5e307227cc7030aba157c3328cae88c318ec7e088590fea1bb423044a588d615f2241d3b5068f098431d8fc110b21fd437186e11b760f8c1a087030e0a1bb41a382632ae6106c332855d08c2337466f84832675118628385a90a75106e657947519b10d1e130863b1f8221643d3831d0dda106c1958399068d106e130863b1f82216c3f783e30682307461586651e5e30321f1c70308c2308438286e308360f8c241c39722ae0e02240d52f11e1106e381846118420d04665826119a21a6c66792f928990f8e381831d04c21bb438b88730f522eac194834686831c0c376834110b61c3432c8ad90dda1c3c2af8ad086830c74130870306820f8c6e8841b08c31c0c20fc3891755106e3818261063a0d041f188070fde207c20d841f1692308466285050a4a118466785ef06762eaa230c6df0dc60a9412e918f070910d608e8524883f1fbc20d82610dc6157c2818f51083e2d3ca398b30883f140c2af87ef063a0984371841f074e10d42d48cdd0b9644645d944358abe3d4442c87f50a061bb429d441f9fa2309220dc7030dc61b8418c826318410f8e5a183e32962107c60e86e308360e5c1bf82a5196651bc65a441f8732106e9ca927687c71b8c370826329bd0eee1c48b9e86870e64195856523bd0d063f78703071e0c7e5d58319173d0c7638283410e0a098418e8fc110b61fbc3818bed063e0c645f5431f8e0a1c0c5f686e106864f0c4cc8565063e2fd4130831d0dda1b8c9de8bf916d60e245f083a7aae60a9434b837f072e3b5a1b7d60705aa1a5c46443438e0a2fec38187051d7e0c7c5fa8261063a3f04430836f06862fe21b7d34d06123e421a1c70517c61c0c75f8261063a3f04430872b17da0e9c34b87310d9616a42748bf304ca2fa218fc261063a3f04430872b0e0a0c7c5f18bfb06860dbc2008be909d21b2c34d8bf90d2e0e9e38286df22220dc65f0838916d50dbe18f870517c61c0c130831d1f82216c3f78bed1e5e2faa1a7c12f22910d0e3828341964a0e3c5b5431f84c20c747e0885b0fde1c143818bed06320fec5f5431d8e0a2fec32f8a9c8633140c2af852084cb1c0c37095a52246068413242fb87162de2130cbc70dc21b8c3818261071230d4131d11f04c65232132d5f70b85098e6ca943c84c3338c3818cd50a0e1bb413088590e0a2ffc5e383290e421b84132885b0fde207c13188470fb63f4465c8d03063233c432882fb0be10c661fd840118ce327c32e84e90d96129434b84790cea449467f42fb847e2bba14cc6570be109962af85630aca32e463393c31389098e42e82618e0633543828bff0dc20984763855b0abe3d1465c42619da2271212fc1fb0b850976152869284b300bc2f182ad04af123434942538dce1b7c1b1424d897e079c40d422f860a468a0f6c4b3142d076e07381ec833b00fc8594197832e397c1608e12832f0b1415f8e0c831b03a4855417b98d2466463a8c7c817b012488e40b58d6e1afc26d86928147020c05193328167121c871405b8966)))) (q (q (ReplayFast.packedGroup 6 0x4845d44cc98d6a438a662c04f0bf24112645c07d0b161314a284a499e5634724d9c0d923d11c9e25184bb0e4d26564ca8a49024604845d34995936625dc093899494630cc447842ed85da0ba471742759d8609d4181957690ef150c86c91408ff71b8c37496c48ff34c841c4839114611fde08a96ac8df31b9c37186e923824c8c6f186308ceb0e647a5444d8aee15ec78693f70dce1a342264539967a0e3c5c5444d998a15dc2bd855b064e105437c87f919161bcc283844d18ce33242d484010a72317499c87f6889b33142bd85770df2322c28386f30ab61fe419384150cea113467885cb0cae3dd2226c4150802327c2268d028ceb141c37985a90a721fdc3fd880710a221dc93586751d81322e2ad87f9082a335462986ef1ade332c2008c8b19a2113632e84e908991fe666784150de6141c6308cff0b5214e43fd886326b633ea37cccfd1e1a10b426e91150ab60c9c20a8cd30a0e192c68286f90ff214e464e87f708024ce467747f98a0e1fe2664cc6518a6319c6308c4b0dde141c2d487f98ff247ca662c5770af610b478684dd222a315466285770af610b478684dd222a10c49fb855b19c63384871911519ba337c32e941c998b15dc2bd842d1e1a137488a843127ee10546628c5519ce33243318ada9993339c6648c5519be35c42264cc98de61bbc664444d8ab611326b9c65d0899339ea938ce69ae313a46464139826204e40174cc5a22a15dc2bd855b0802438c6628c549adf195c9e54cc599b2192c662963719b935b60a5956898d3077463443a583ce0e923e4c1dd0f9135ae0fd96789a4f03a46934d6981ba575a6b3c07f2be9359607195ea9a1f00a46874d6383c645e26b0c27d235d357e26192629673112459c4d5d859a50926a7c2cf1e9906760c4819c8a6f022429b431b83d60c6a154c5df0551352e06c95c89a6f00cc7254d2b8e06566a692c4db2af1347e0dc957c9a330d94897471f839e1c7a0f4c1c903d106d60f881b49a2b03ccb0942a786660a9a689c5132a69344619894da85df0bbc7cd4d0f803a53ca187c053061d335e3778cd69a1b0cbc9f24d0b9e1a4b0c25b4d0781de43d2658c45120d532a62858f4724dd329607792a6889f16642274c7580963d3a634c0db2159310e1689422987f083c1e64bf3857e578a1a0c087044e042c025802f05fa3ccc0fb910b06ee3de41a0815e97d350bc2174be380920f64259840c874b0bc41d24b39806e0a1cb304ae786f6030c06295131cba043458d4add85fe1a248854aad827604cc9624301860209ca523c66914870fdc33740a586fa0294a0949f5a72216724dec50d278520ae13482368e031a74415934a86570cac38049b9a6b20e024d6d18d0e1926ae21686711079267ea9482da931f109c381850b0ab125ee2b38fd09293172437f49178dd20cb419781ad2a7923a64748d0f0d46344a474c69b0d3a3432464cd111a2e1a6468a48b784ee0b1406e92a4915b3fac0ae486d83c2077c43648abaa6a124ca7648a9822a0cda451c69b230e1e8a44ec6930d1a21d617f86be90e70134b1e486f818e031405b86be90d3174c9e348678216524242fc69d266221d4306485d8c9250ea423c2ad046d0f762859129009a103401583dd07ae15640fc817502ba4334908483787122ce23fec2530c611fd60c187db8a8654623e8c30503f607543e883b7034e49ea3e8c4e10fa2097a3eac38915651f4e1c48aac8fa307540ec810d0752544c3e880850e0e1f4c83f90d5240e0d5cacd804d2a451f4e0ea83a9245e41fc1ac8dba88e311c427a45038a061bcc8ea47d1a3ae42323e6c16b2b711f260b4953a8f8b0cc419788f08f7315242f28f3924491ea630c95a087c30f84216479f805200b45d1911b081d1e6e4a4879b0246049c4c7479b935a04845d047918d36510a3c5c04f1fb510ce16584328f0b132429984172c4a15ba3c0c4c522f91dfe0ea804503a51df6025804703ad1dae08893708ed30a94b1792f9270d1d5680f94fb06fd1c8e08681ae83d304340f481ae8e3f03bc38ec04501551b4e34982d90d63136c91b464baa4e34120bdc17b1e4e190432b864b1a0d190679386411a151abe27492d68c83179c79386408d5b00b415782b505fe4ad233cc5e304ad187e3288ed880eb010403a4613854a0b622f5c81f0f423d4c2f5460f8c1e396c71682791ab5183e4748d37050e38222fac11327350a3632f91f71f960a32291c6d30a45171621392568a9300ac010813c89ff13fc0918125143113fe52381211749118695484610ad63292253c4cf0962126a241c9bd19610aee04484d9233d065e0cb8d971b160aec6c94461a552334a20dc41b1385113e0fa8f98883751744d543a7a98e1a3a1a3d3010b9a4d421a1c2e51a9d0d062f09196863b11ec8a8859084c31b84371870304c20d0418e834706860e9c15c826327690e9e20d855b0aca3d14a6a4343868e1b843718703063a098c1a0826106862d3c1d3855b0aca3d144c543a78dc6106a1a1c3470dc21b8c381831d04c60d0413083431ea2107c13086e10dc61c0c1a0831d04c60d1c1a18f5110b23b4c42d8831074e337466f86e10dc61c0c13193790dda44fc34d839706fe0a44150944319b2101c1f99332883f141ca394343a6f2156c2b283431e8a0fac1fe89b9182a0a841c2837f032a4f3220dc5a90a0e) (q (ReplayFast.packedGroup 6 0x103231ecb69158a317484c88610c7a2f9c377882317822afc851c23f232918f662e909918be216c40f863ca1430d9c74a4be791c22f9a821c6cb05c603ac8704c6fa11e50d25f3c2a52ae652645f34c0faae62f9e35986b5211e527c06a4ac598de2e4c5f386f5158a465463f4ac5847e2b125c8cc550b52314a5bac0a703a92da65c88b6907122e2a5b4cb69181e2dd437a8c1320864652411c69b104542663868fc10dea2f9a84ac6b30d6a0352840c6b32476135c8715047a08e438a83dc2d71e1e3c2a5efd1c105692da65b4838917bd41b651e8391171d41ae28393a4a0d33b142975063a5fe52d282cc1eb02c5415e0cf955c948b29140eb5049a8261baa803cd9f0066036480343e18dca1ba41f04b8d858a29d2587c1f3284d28261c88a3693e727cc1c88393161d27ce504838f13e520a6418882894732e341c88a38a08f3c3431c5045a1861682821c23f154140c636b85e8a043176caa3501f819e030c1928d1896572cac1c58389161d2cae595838f16e9406e05382d890471cac41186cca03300a4a16425987de100c12c5017854a4f4412e5013a71e5232805d00b06f65692807c4e10f6d402e24682570d22176c83f5003a24634d43729002a0131c0c2c15003891a095caee85a0a00319bc2fd4fcf816e3f3c0174259881a56940d582589ff33f7c3754ff3866a04f27f7c73329c136c60d18db09fd34bec88f82a1016d2916a9581d883630dec0d8429380760b0410f808f148a0a4a7e5c26928fd3f1e9ad865d25153f0e085815e9f6b5a640af4fb192b23e961e388ae84130d9c1e6420384b6192495840b1841202c41014f9b8ac23cb27ccc4bd082d3e3e3228f8e9f2b161c0cd4f918cd222ba7c7c6f10d3226b27c4c0a705b51cb62af872c9f0307841004f778a5a52aa7bac2831a6518f62e4863d0bd13dce10a94a89edf1ba405b8f6b855a0e127aec04d220d3d5e86c811322ae07c4a024a0194020e4458e4f558dd60df4af0462f8dce1b8c374863527da18ba7a9c6710c693d36346869305fe5782793c2fd0ff53c068d390289dfb4db42958c749ddf176411285fa9d3f2d242af8b429cf3128c4204e73807e01ca738d3c527cd39be5298a4d0b52297a728c6c30d9239e263ec085265d31ae7068bb2965f134427e4af39b3e07046fc4abd87122cba329c653290a2af4635865b8cc62bca329c65318fa196c58246538ca62af432a8ac29afb135c71b8f0c8c4b34049af8cb48c4707442158f5e886744a402ccd3d081d003e0208225001e01cc02c80c1018a031c8de84330c4a0f5ca658461085910ce0208225001e016403980c1018a46f421986231e02093c73787051afa39c472890b89ce30104112800f00b201cc06080c5237a10cc3118f0101f2093c382824906260fc4a658ad9096e4dcc34482d69cdf0fcca714e5186960d5c1e644338082003c0398225018a46f402c916b086537d62ca84d92a0d3686265841c9b0312ec25184eb1f46024a230d19725f9106e230841a95b31bac05bc51b0a3200ba007c0b7008201bc06291bd08de003a314c55f15b110ce1128c6d049d02de23780b710fa08940208fb71ca23c9c7aa8fc30799003e05b887d008256d4382822506b6003c08b8f4c816f02dc7798f271d1d02de0208225049e3bf41818849044a531c311862900820fb405b8087146223c428b8e9f2d4902de1fd83ed1dfa10cc739843708ae3d4c7ab8041018201bc011830310920894a6385fd1f6e3944793815306b602dc28e85871cce36846fa8e711cde03a41748d809b4303ac16f8e8b1b03020c03c8085097a015477787bf1f3a1f3c7cf8d5f094636840f18d809eaf0fb477e830310920894a63862300823ce698888f09dfb01041128efd1e7209bc06580c500de3d56127814b11e13bf6219822525ba3c9c23684570082093c2fb83fb272639b474c8e950d8e3bf2739c225008239cc7aa95b704da034c1278f4b87b23d2a7aac3d9044a010479c91c704de034c1278f4b87ee55dc24c4e7387b20104112911d01120c0c42494cb1ce60fdc7a544339f86471479c8fc300820894792824f07da10cc17a814b2b1a3c448454f539e4e3a127a8c4bb017d3d3e2608f949e9b2d941274f399e723d2e02090209e73115c6364f2782fe0d4cada4f238baa3c86664889c8a471fbc29144898de2122278fc25d09b64442785c047049d239e18488e694370e341c48a1a9dfb3b246804ed784420b9c14a4ed18bc60a8c3474ec1854a0b5a4fac6e513ea4d7275ac80919f53a7e017826f04da146c5b24e7389b6531c91a851b016d397e26d956a9cbb021c9794e4f80fa3fe2342c4bb01d21a148214e4b83e60de446b4e0d978e16a45d54e09a7a633c2700d213221250c26f2c5671679016602c807293e30e441c789f0964308f411f8b209b6304bc0e84da9808610424c9c17b0cce3a52093c4ff12ea049c4c949f7872227da362ceb50d8a39ca34ac0cd092616842d1908d0dca1a526cbc0cf01860c9202fc03501c205a402f48e980fe0b7c7cf48c991d223226c9c2a52aed362e37186e70c61360e95584b687c30f8431c4d7f8546178c11b4a439486443a6bec0f50ea135e6a65802f0bc648426bbc01b2bc935d6378864d0e1935c63328d3c9adf28f432f89da99cf037c3934a4b8b9a1bfa4dac4db092d246e48d89b51496) (ReplayFast.packedGroup 6 0x27ce7c482db014224624c2c9fd1429196e4c28ab913e6196c569885710fa18ec31e85d32a5e101c2fd83f3266630540179413078614b427c4ad38cb6507c1c48c0c9573196ca0f83911add2ace07782d693e727cc32d842b16552a16542913293e7196c4f94a3d953e0e3cae2465b8cba198c4c2887d0c76196c2e98a3d2a5e101c2fd83f3283e00bc1c8838913d22acc099933328260f0c27c4a3d947a10ac32e8a00947b19743318a3c953f2c741c58b80947b29fc1c58ab28cb7197432b865a9433535c6a284431d05269e285859d0b4642f42dc88d6930b194c2e9941f130a2ae432985d30c76507c4c28857134e197c55d49a78ba617ec11c8be50dea468c4d38391147a084c9af86f51d8e1b6c1c4885b023a304c3f7925b14312616331865d231e2b4c31d85fb0472215c54f839113d21bd48d1898504260e444f486f526821c3c1c4811d10b62acc92d87ef1fa22b8255ccc510cbe2ae262cc1a7227928667e88c58940328048d78393143144be8978a36a38b0e341c589d2a37f042cb3851bb87e630528aac5f722a909be8e3826e8a3b43ec7b082490a3a3c3a8dac047009607628d9c02f222e465a547d421151d46c624186451f3546be1c78a00a35b481c2ec94f4a34704942b586daa33f02dc2ce4b19865a454a50acb1907160e4c5be842b142927f61c7838907222ccc21589fc9f37583465a4ad7871e0e24500842b166d25fe7e8897f1f362b5a36dc70f10b61fbc3d086db0679044608894aaa31f19742b38ad2951f2a3c3228a9290af215c1aa50b7805a463a1aad0b728ad05561aa81551f692f4e534839117a51f563ea8a92a31f00ac8c2517d818a43d2137d17d04dd42de32f864d19e937ae5498a31872227a2468c0c501a613ea42bca3b14620fec5188705147618ec1ff8deb10ae01bc22b915b018a031c636910f0d79215e51d85d310ae28c48cf887d07fe0fb46f5863b216e1c14318918f29ca234408b848091a328ec2e987051cca15fc43e83ff07da532c53a863b221e11dc21294e507ee534c87d84970b3652ac1e3815f03d6030c84491c31112278432f88d109fe25d28c7c7052a923ed285bca3b14620ffc43e85d307da53941348117005d37ae51d8a31233e39942e987050c7637ac8ad85fa9ccb3b2432f86298c522b426f5ca3b0c7637aca97918e9bd728ec2e9863b0e0a468c31891ad10ae28c41ff887d07da532c85b9257218210941fb94d31fb6125c2ca859b06ca28ec2e9863b0e0a468c31891ad0d6a215c51883ff10fa0fb4a6592572182114c21285fd067e3a7485380d71a8e3a346f58e931c82399403e81e5097e0a04b2151ad947628c41ff887d07da532c8d1863b0e0a495c2e98631084a579c1b28362a16f18ec38292570ba618c48608425233e21f488793172bce493c56c90b6a34709a48c7ca3b14620ffc1f6918ea33f1c1443e863b084e495c134919982b223c2437c3f310dd28c651d863b0e0a28c41eb8fff06b6495a518c63b147628c42e985fb048e54bc43e9311005d463e43e814b005d28c68c78a3b0ba61c1431d8a311ec246649fc518f946228ec382863b231e495c8ccc26927d5463e5188a3b2a2e153c5b24a319476174c31d85fa90df174c20394e290af28ec382887d0c76463c42b952f23320fdc2408451146213ec6369257022e21ba8ccc63b0ba617ec123952f0e0a21f4b6784f507e2532c017814b08c23ed242bc8571475463e26884d518d9215e42b87050c7634f422883ff2b3a495a42bc63b09ea34f42e9804f095e0924a698fcb22c2215a8c6c1590279461e2ea8516874f471c1d3518590fa23c28c1c5d922ff09bc129517d85ea0b528bcc26f298e25828adc457001e495a8acd38b1481455629486eaa2a339ac13f8e4093cb0e444f25143a7320b5a6fbc6e7228537366a38dcd02d237da88dc3f12235450ea8b85faa25f0e445c551198af62f9c899510987d63052883d4b5226544068e082d49c13382466c50ff82a61572877c57508464e32875c5750a1651a477a92e6a11308340d09088a1c3144ca754235846a1a42542c50d259129ce5428389071e29ca542ca85071629c286fc389152d4356215906ca1a7030c9f450cd80920762861c39314e542f628686eaa16f1c14a808477084243040a5851c876b011416d43b387660ed406a50b38b76170c0fa85a2813312dc2ce8099016d3c2e16a8f0b05ad42c601790af809a14ba855c6e50a9e54ca84cd47119a9422e1c48c2aa0db4d649cd4a3b947631e632c865115d531ce668856513812f9e1f581388ffb1c1417b82f90ff92f2e1968b8faa320e02560c2692a6529865308391179529d66889504947733b432f8ae493c7298432f89e28c7b194c31e45158a2a51b24edc42b13e518f631e853891cf29d41c989da8c7b18f48368ac518ba4264430863d11ce208c51cca3b07222f02473cc5d0c7a2b1484c88610e562da44738ac114720a9404f957311c21a5c35986b521164d54847848b06120dfc052838295832da41528c5d0c7a2b1484c88610e562b04ab988e106de1a5c9aa8ed9266a0c241cb85a71d820dfc1c19399008e0ccc19a80c31f9e06ba560cb69158a317484c863d1472239e430872b10b6207c34e914311ce4d5231ecac518ba1bbc5b4863d15824ef463c4ac18dde2f9c6398b8f0b922f4456050a98142))) (q (ReplayFast.packedGroup 6 0x4a962c28a911d351a1e7ef8687010e38128b1d209016e167a4e8d163254a29124e3c9c70d3a2742952c0ad01863d7a94dc1a70a3212542d146ad8bc21ab49275295818a031c35f46878d6e3f7c34380cb24a14a4e0078a18a5173174b078ceea50f202467f527fac520b5217fc69305fe1a3275dcebb18c948fe88e8f4c846b10bc91f913b01a608d293cd51520960e0293ac0d1113949c615791e6a4df0c1405a526382de37e292ed221079949462f08e051e221afa927c48b0d2527162b589c49c6353f42cf42bd857a38c286dc49321b5366e8708d9b1a25492e1e581d49d57300438642ef9d6e394c75582ef1d45491e7ef91e6a48b33cc574825b17f148be3388653245d4906245907890a72384429523da3963f7a91dc667143148be2c28a911d2948ae35b89771d31489627a8a18885310a431752178e064b1431c4e0b896a5b3c70546779d5a19dc734521395c62c02900d0671079214e2ed851590a6145401751ffa46a22728f9c5db11092b1e57584e9158d47a634d8acea0e3088483849a9938213a44d44e87ab6e1ea4abb4d9b891e035263bd1e91a6131c650c8b6892ef31dc6384975ad623fd406c8d9a92db25b430086031d0d25b671d85ff1c8d25ae88e90788d5f25ac4ba89770d5e25b28f4ce3b087a38fa8f3c0b50d1d3dd678686172249384607d954485ff0bfc1574e058d1e1a440448fde9a53381492e8d2904fa3842702ce351eea3812207c04d081d0b067018d8d058238ba33bc6771d712d2e7968b4aa3c30314067821897b70b2c5ed4b919722319a63fc0350066001a63bcc7718fd477e0708206a3b749c46a446838dca1b843414cd1aaba0b4a50cca1919a11b163628eb91cee1b1c7594cd19a923a3c21e8e8495c72b3423d8ae298ff4d2463f45a999a2340c2d48cde8f33034c3cc51d783f6097c06983b6a3ab03f427d51d385f21aea8e2ce871c8e180c74c4c7198e231ea8d7d117299648428d1c8190e1935be2868d6f07b2168a8c7c6f10dde33e28a8cf8920360bccb62514d9f1223dca5b8227010e013c1ec958d2666529c9be445d897e117211bd52f048a0a8430e8236a063207c3f785e90dae1492394d0310e51450e2af9326a2330c4c69849ef8cca27ba351c5cd0d461bfa874c03321a1430e18990cf05b54226337952e946328c45cf4fe9826e4de47f48138a0471a6c9064fe986660a841c289530e453f2e1cc933a9adf1434a7892ca84ab3b143748d6f054209549bb837e9f5b0a844eb4f8b8ba6221265ec6651979017602e8d469eb319bc74a4f4f9a1e069c9f94f278b0a3a524d8d11d296d13fe08e9340824f049c27f89b09adf3b14150924e8ffb034c6b742f585ea1ff2763d2091fd13a860758f4e8e031bdc3804bf381b22fca3cfc0250f3d16ce25f85b2962303a45884ad781d22b5a3d5c6650f55171633285c4822314ac0884e65a3e244620f9c5df1f9506c60f981b09a1f00ac6874e5186ee3c9a3fbc3590fed22de17088b68da71b4c3474deb80a23e2a6f2d5432045245e1988916868f1a8c1a3445d81ca11726b7c0cd21d1331e0f29594854f009415348ab8a2622aa380c6550e0113e619a84f88f3f007c3cf4bef81ce5a020c6c1e1031916ce0f085b2828f54c40a34b77a83258c2588c4bd2b552b5e0f0820484470ba4111460b8c9a182a4e9c9d316b528eea0c963293af5064a1a49d39bca2d0a411cfc110462182431c6971f8d1fce3758fff0a56554a32dd1db0a2651b21aac3551476218c31d952f0cb6215c43e83f707f632f469e848113a60ffc1f68d0f1cca275c0d1833526660e147508f65059e2a641b3857f22a21fca54cc2131b61275e31d88570cb6218c51d8cbd07f621f424089d31cca0fdc1f68d0f13ae2fbc56b8a3d974a0e2460f49d78cbe25fe545838915551fce3f98a9916223b1a431c9d3085629cc32f8a3c8fe725fc3f9886313ad27668e290c313b12c4642d87ef12fe2b4256bcf59198d1b1672886c4957b2af4588838b16ed2af61c78abc953f10ac56b8a9e957310ac29d4a9b873244fa503c0c3211127be2e28ecb0f55279604584ac92bf257c882895093c70b448a6498f8aea263a4ebd27f1d8e2a6a4e9c65b13a60fec4eb49df9572281c4f749d7951a274c32d83fb1bd5274e4e98d6f0cbe2a2a4e9c9e5072235bc328865f0cb6215c31d89d713c6274c65e8e6493af18ec42b865b1ade197c1c8838f13ae1bd4387885b0fde37ac4fd89dd197a3cb44ef4deb872235bc3288a549adf35bc6f583fb0cb537ae7668ba51ade196c42b863b1402279465e8dea9d9b0e4452d4deb8e5a2eba6d3cba10abe2eb25e9cb1707262842503c38b140d2a3e1c8939c9463157c5d549e5951e28c4322865f13c928c65e9864d146135be53086591bd5331e663852097df1bcc37a8bee997b109ca9785d325ee1712628c10b03252f9e2bd8be70a5d304ea3d8cb897cb06a45f285a10dd236525f2c1a90b452f669cf8cae933326642b58bea97032f6466d49c9997a15ac4e449d387220e3c4e94a7194e2274c1c789d494e30e441c98a7096cf369c4dd4b3b9f5a2cea591cb2307160e245854b2396460e3c5b34b0d8e06109c2ba850b10ce51a2570c04b005d2b4e2b58a408d071a0c7664ab987260e3458645c58e06171250ac1a326660f0c0e9465b8cb651624fed14305a9) (q (ReplayFast.packedGroup 6 0x96c1a44b899f3618945c48ec89743385c37a870b13ca1cb44b492f9072a2e6e1c4885b0fde30947e88c1c93cb25a439683950dea385c3868861105a2e6c5d089e5176a0e24a888d7125cd2ed670b86251a0635c4620872f19e927964b4872d17362e841ca89e50712305a5d4c5d9222e0284aa749e5872a385c39689690dea1c345cd8ba1174a0e2442d87ef0fb2279460e84e91e5a30849738cbd18192e961c48c3097434cfc8f781a714d22e8c7ae80b71bc92e6e4b4872d072a2e6c97c91ef172e2e761c492b8972f43845cb4b9b8e5a25a497c910f1d0e1bd41ca933f1dfe2e1c5cd81d3023a0e249a08c1c973747bc0d09157172f4cfc86d88ab2aba0a7c16a4b8787960f2469c4969872a543c396842b12d2543c1ca49698e5a17548878e872c5a0e5470b91ad172e25a45c34b97871e2e5674f89d31af62e261ff83ed2a812e1e37a870b071e216c3f794d1168528fe33791ff08d611bca078d2892d34a6c0d3913d1eba506caa983bd078211bc69c48cd871e3f221cacb990dea0e545c38bc307f6385c386885b0fb24dc21cac6f5147e2e1c70b870d10b6218442c87d90fde1cac769839517322f045c48ba32a9e022c5d08bc2872b0ae43968bc1036e0da41ca88cd17124fd2466cbc11c2e25a446688cf17362e749a6869b280e4cec18a830d049a1b2a4b4c72d267e2f0470b8969171335c49bb4a699a1e58e40d383ff07da23c47638a3b28260a840fd83ab258125a64b4852114d214040d38f5d1bc92e1e51f872d08562f0454f8b3b289e2c5a4b4cb8712d22e92534cb9714d23f4423d8b8727fa2e92534cb89176e408c5dd4a3fac5a443c3968a3f173e0fec1f984070cde29a42ad9339182a44a42858f470e06470443392bf2aed29a670b86f5147e2e7c386885b0fb20fec5e18b9917162c545d48b8a947f1cb470b851f147e4fd45e18d71177e29a45e34a6f85f62c5a534c6f52b261a745bc89cd25f22c5a51fc72d1c2e1bd4385885b0fde149c08e8fd11e5a29a499f92f92c5a2f1c5d98bab147e2de2534cb1717660e2c62c8b78947f22ac8fe869712c128262b385208e5b1cb45048391178528263968a5a90bb29a43518a6e8e5b2174396839116d5217650f872d8e5a0e4451f936f0e5a385c37a870d072221844168bb5071e296442e8a571ae227ec70b870d10b61f6458a8a368e5b28445da86f5172a4dbc504872d17822f4c9bb8cbd1755282670b870d14124fd442d87ef0fb2149c0e38b99174339ac2564b9594122ed45e08e170dea1c3442d87d9150e2e544c392df174235c458a8b8698a311bc235819318a234725dad37d176a2f4c9bed33d26352e5e5ca8fd1172d2c5627489e4941f2c541c98a0e94130fec504537797864b7c5df53738722279a766c0f705b528269b98a090722287a504d37326ee4d7c9b98e170dea1c3442d87d91d9a27942748a08a6ef0e4451f537396d64d7c70b86f50e1a216c3ec8b991c2e2f0c9b8ce6b13cb2be418489e505b54dbe545931587222782735c4e917152ed61c7839113f52ea65e18b17173213a498a4a8f9c36351c1418e6a945f2e947a18bb6945b2f04244879b17423d0c5da4a0b87120e4451784891459259e4b3856b130f2a3c5054969a0462ea24b3c96907220e3c4b34969930e0e4c4b4535fa6be27ec1c78a10a6bf0e4c1c88b16a6bb319c2748c9ea6a3138489246af95f61aba8e4c8d71c6116a62dd84f51d263a348e48b91258a16a2822c48d24ce097444e84e101a241129a4c2a50da54d161518ed120f21acc24b533dac56012430953399756158c5c5532f8baa58b4a0991ad15b140a63819028a35b0ccc8d65327832607ac0b24d83891a499c44e929509aa360a8bec6171aa64492661c09b0142330684a83e2939f202466e49cbaa9e45f415b49c9939215ac66049c99392272c24489ce99832724660848919854b56887884725a946b68878e87108d312690385d7235931066208c490d463112990d2df16513dd62b589ca8b03443c2c08f751a5218648104b6fa38e2dba988d1c723cd36162c0855d1aae361473b4ac9a2a62b22987c56b264d385e31d910f06a935066a08e169c6b55dc89282af01a648d2140c2811c691d1e6d28d571bba39a472b8e77007209f43a3530981864dba983c2a30da542fe7ff90be9853445c56c4c1b983611ec6145301804a009c2f252f7a07a4bda97dcd2913b14bde79282d6a08f176c82352f3890e0352164c311059142fe78790bea5e333dc3248d00a5cf30b496f8c2e93c7011c4f14ad38ad626724b7cad312dd20a623d882891f356dcb03482991f220a442e52df9d62206442e52db8a0a520296ac8f10cdd4b469c48cb2a59f09c47438eee9317443c1fd866e8acb262c2b28b48a0b7395c713952504ee416c73b52cb8c522bb24e6c311135926fe6678565137d271e4e389cca59349c406991fea58b13a451f52c38bc2103295ed0651ffe179294fd6b5226539267e88c86935326a44d24475806e11d2174c2e905ce392291fcfff253d1dae02685d52c5a2e8c795876b247d0f8e70280871fbe0f8c01752b7a3e24ada95dc4e111394ae660e855f18414ade7ef90bc92a7033c15889528f271e4c246889ca5630fc401751b18e1e46c438652adaa2a074a955d13b209e1a32954d0950d191a1e2f18686a54f176c664919b0d25) (ReplayFast.packedGroup 6 0x53dc8108153092610b2396c3cd03263ccc021896a8c3b1c1419683a927364ba437586190b361a322c0cf2b2c5a443c1058e1706ca1614aa594ab0b0219bc382872d267e0f1c1e482db0e22074c0509137217244941a590951a52068430e472d8416443c2c0866f0e0a0d94aa585851c2e0f1c16d871121ea012406190b9122e0d2c694861c8b033cac105836529562e8c2ea85250e0a160489e83c903b2470c02480c5081625ac1ed8f548b030f1c887852504160d94aa585850baa385c396834713b21c142ea8d290b020d2c903472d8e0a0cb437585010e22216c3f78521130d1496337910e86e30d944b343478baa19bc5d18e350d661ad491a82af0d25098e99c8f471319082e396820b04c60d1c4f28370868f082c4b4872d04c6082c1b8962d25f20d1c292426384160dc4105826314d2385c5fd88ed26d62ffc6b886ef17ee1a744d6830905aa2fe4148848891db082c131872d14d2273c5fd83691c2e1c4442d886110b220c43958ed317f22ffc97a940726761a6c18482e303ce444c36582d5074603ac25f82910f6a19fc05f88ed08f623ba534c263041625a639686d788562c8a131c20b0e5a098c97c837084c7082c1318b228d470ffc27fc3ed2665098e1058bff1c2e3f0442c8ed30416098c39684ff0baa58b488791ad0d4635c41ff83ed26660e5c9988bf68d473a1c27f86ef1f824dac33786a322fa0e3c36b44ff96e20e3c59342638e5a082c131962d16462e5c5ff8beb1ba22fb2131d62d25f2069c94d913d2aa60d1c08588f08417082c4b4826309fd12b65e084ad0712306227fc7d51c2e1bd438688610e5629bc6b88a6884c71cb413184ff13cb47bc1f98407142a0a8416a880b8782275a27fcaa10e5a082c131896913ca13fa256c80b095913fe37a8e170e1a216476988610e56216c41887d909fe022c04180a115322b1c55d83ed1ae2504c5518acb15922b3a551c4ab15d211ec56d4a998d9612b48f48aca89ff385c38688610e560b6416d808705420c2436789ad158e2aec47883ff07da35c40d18a99266651044c083bf0ad613fc0e84aa184162baa54dc625176a12ac67d847b19bd285660a802f0a5a28524f2c2630e5a25a410586f51c2e1c34430872b139e27941fd87d514df29bc1c48a8a94df2ac455b8aa320462a824f2c2630e5a25a468791ef139e2ea42fd820b13ca19943ea8a69955e2aacac990de93cb1cb468791ef139e2ea42fd8ba32a9e0cdc0508c2904c219ba4e7d33f034e29a47ae8d6f08160f6c6f249698e5a098c97c820b12fd098e39682630856082c5394863aa1e29ba351d3f50729187642d87ef15a23f4456d4263841629cc1318e170dea1cb438685d52c5a082c8d6852509c62e541c78a8a8a4b101c1f98c15005e14b40d1913c89c751f41cac85b0fde514a131c72d041629cc2ea962d034e4a6c7ae94131ede098c88f85550dd50d2620391ba868f17548d642559e5a308a105c6f50e5a385c1ca8329068e082c2928349142e1c3442c87a707f6095427186f50e1a2164769861d193e305c54d8c988c3b1c3442d87d907122c5460644e39c2e0d2437a870d10b21e9c430882d0d4509568f7933f07f60fcc20384f52826095443185f30cde1bac78a8dbb046e1874271908f2665218e8f785fb2a5e445c0998a148d4747bc19486f51c2e33ec68186a3071233d461885d304c2101c12a83f320911496105872d068e1434292855b1e8a54546b74525868e47c439684070416343c88b850d072a385c1a485fb07f60fcc6b7866f005e069c5d286f504c2470416a83090a4a327c60b8fcb1931149696b89ad26ba13a434d8c6086930e3c21594bc84170d1c1ca86f50e5a443cb168e870baa0fec1f984070cde0d241c7820b22fa149436b855b182a46b4a8746d78baa098459e8b4110c618e2105c72d068e443c1fd866f1d0e58b436b90c3267e2e5c5c3820b026e568a36bc395068e0fec396910f0cde101c1f98261265e543a292d10f07f619bc2ea840707e658b486193451d8a00bc5c3924d04c21baa1a4c72d072a0e3c5ac92f91749082e94f81d903a6082c0d28cc3212a3b421a3c349171227944b486f5068e47dc42d87d91c2e2eec37a91f710b620c4a2089ad061232cc16a92df052232147728caa86931b5c2b389e50e5a2e2437a834723ee216c41888070fb206dc70b83491ae24d84a598c55189611ec34d8ed927fe12ac87c8d630cfd0d265c4839513ca285c37a834723ee21643d3885b0fde0ca44e786b70a0a14941a4825b248a325c23d88090676388a1a3cb8913ca1b5c1ca83290dea385c64d86251ae22e8465f8cad197611ec12d83471a052e8667d8cdf24e633d24e7ccdd25be336a36bcba113ca2e244b483951c2e1bd436b8d3d2a5e1adc13889cf288226b471682771cb5273e37a870b10b61fbc2938fd10676381c12d8cda8daf385c385885b0fb21cb499f8eff0dae273c5ddcd7119062c5462649cf8cde1adca20846b135a35641418e288daf385c385885b10621fbc2908fd10dae273c6478c93269a4e5caf749cf9c2e1c2c42d87ef1fa2149c3ec833b139e35c458a8c54939f19bc35b846b139e38a25d0c9e517412ed67248c909743385c37a870b10b61fbc65a8fd119bd2e264f289690e5a0e545d085d5260e4be4b168b8907121bd48fb88590f4e0ca4a888d71185a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54649cd40af82aa082c15880af05aa06ce337952f139502be70b820b02aa0ac4383866f225629240578bdf02a6065c2c281b2894b082c1b281410b0a055470b866f0f3e39dc6ee80af056a36244c442b18e0e0ac416d8347a2960a842fa909107520cb44dc804918510ac6383939b22960ea419693dd1e620d942c293590a26481c8d385d7056203140698077085e13dc69485f3107a239a0d9c9891bb90556105910f2c5a17540aa83fb07e6101ca6592110366156ca0a83650b02433c1a384a50e0a538c3f993451c22064a1a3c14f068d1606105815507f617541f9962d080e532c90881b3282a156c68c8347094a1c14a7187f300524d14134884713a24d7a271c56319a90d1e908850d09c6051c71841b382aa0fccb16820b080e532c1fd85d5068e129438294e30fe600a4415934504d20ab44e881b3072b0f041e3836283671294105815507f617541f9962d080e532c90894e329ca14a441582ad068e4d1401487050fe602bc0d985a9094a082c0aa83fb0baa0fccb1684072996538c1a3882b055a53942948269268a0d94aa58394894b262c0aa43959a5229ca1a3c15507e658b41058407299614345b2898a82ab1754b16820b1c2e05541ca83472a3a1cb46b883ff07da1604a6584a50d5e106c0a591ff23ce23c4151940e8d5f11840a993070d5d129639683ff2c5a0fb4a6585810baa21dc90392b907163a7a1a3c39502aa1754b16820b1c2e0d1c6b883ff07da532c25286d3260e23c4230814b08351b4e2c085d50da61dac20d901920fa3db23b5c1530d5f120c3788f9b1af629cc59d869d139912961058155072a0d1c1ff962d07da532c887846f0baa481c314841b04260d94ae08d38868f156c8878a9117463cac33783651eda1abc1d48789068d0e560aa85d52c5a443c10583952a3a1cb46b883ff07da532c1e383c10796314420d870726220d8a1cac1550baa443c1058395094a0b6c87a80c723fe199439644a5872a082c0aa910f094a35c41ff83ed20da099cb1685d5299641b405785170366347438391ff01a6479c773837106c6054c1e18afb12dd12965488f2b068e34640d7939a872b05542ea962d221e082c1ca82db1a0e0124252872da1fe2a42252c3ed2a46106c1b28c50872b082c0aa855b221e0e543328a9117463cac52483650e590e562ea962d0cde0ffc1f6952309c6099e8ac838d257105563b581550baa12946b8826710ee0ffcb16820b07da532c983846125f2385c66b870b17360e5243bc5d52a3a58b48f382a3059a23c40d2924a8ed7055413392f9094a443c2378d7108d60b548e38d2912fd099e0aa84a507fe443c2378d7108d64cf493f91c712fe34a41e394c282ab099c88784a5281e082c0aa858108de35c423583c71df229cc95794c284cf082c25281550b0235c413385d5221e47fc06991e7238e28fc53946d38b0217549644581ac5a0ea48a582ad0d45099e0aa84a507da0ffc887846f1ae211ac2ea962d0416281ca9184e30a4a099c539452587fe23c405b81a51c61055625283ff04160fb48878d710baa0554292951d1c22503c1928c51018647fcb1685d52a46138c938802902bd14960aa84a5221e11bc2358877094a0ffc10583ed221e11bc6b8846b0baa138c2928029074e4bea292c20b094a0ffc1f684e32c5a443c2378d7108d6160447844e38752452c1568b7682ab0f1c0aa84a51ae2443c2ea8e170a4a00a41d38711147e138a0aac4a504160d940aa85248b0317542c0820a82ab58b42ea83ed04160ffca9181548a4b443c252846f1ae211ac2ea962d041623c4292858193b2099e6948ee704ce479a292c3ff2c5a0fb4a658d710baa2dbc96a44a58baa58b4887820b17463cac2c08525218619bc25292f90d5e1dac36982cd036a492a3b5d33f172e0f2c2be876b29564fcc0ec81a119851dae0c98135029e3302357d33f2c5a0b6c89b9125212a14fe10683b0894b082c88785250cde1c1486185811e561754b168e1714924cf429f8309064643d43b581b3079612940c986ae8ed70c8c87a8a490ed6129625281530b091daea8e83090cde1dac4448f1b2049222686c86af9b9a1aba3b5d51d0326083cb53909509261a3229fc20b05b6341c02483cd06b242e2292c5811e562e8c2ea910f0416149433787050a7e5474708940f064a1dac1a3923507524ba430c91248ed703c430e81d92a36488c349453f8416443c33787050b023cac2ea876b068e0cb437590b9247e010c29f88779c2e2a3c27187108ed7082c88785250cde1c142c08f2b1746175430e8889094a16143b5821310ed2226292820b221e17542c0866f0c3a281c0db8f2b174658b43c494ab227a21dc10a81cb212a55dc7738fec90ef07641e680491e6625aa3c4d10f0baa18747b6872d1e6604d44b545258b023cac5d185d5221e082c70b8a49015e149438284f511ae18743c4951d1c220c941e090cf2a36030cabb81ad0d2e186474e83632392167c0a988770b4e222476a8dcd12f1235e7958347273607c40d747898e0a1754b16910f0c3a1e242528585240e144c68c88d7122e3d342cf80430a8223b4810821721291e2688785d50c3a19cc396954b11da478415795771b2218644c495031b8e375c6db8dc101d61e22476d62d07620f340808f33212a55da396d10f0baa1874382962d1a321cb410b90950d1a) (ReplayFast.packedGroup 6 0x1daa0d9c0af07f602bc6b881b284cf510434e86991ee906ce0d98267090625bc0aa820b1f360dc443b838d07222dfc555860b17090dc60aa820b06e20f1c271d18f2362216c4188f9b09060b5414894311055099e10580af036605542ad84e30da6054c13344e384160d940d983cd02a6085c8ac858107263a7a0d9c0af1ae2138c10581b3078e4c6c43bc32d2296471c3c4d2e90e0e2e3a0d9ce1704160554271878905b606cc1e680ef07b707ac10c41b39c2e082c0aa84e30f120b5414887111056216c41887ef015e0f6c2bf83950dca171c37385430d0211e42ce89b903661fe2415cbc1072229623c4c71110b620c43a3914b140227fc148943113090f6e3c482db05aa43748e383da8f13385c388885b106202bc0aa820b0e8e0cb48a58b6f052229c4694872d0b8e28044ff94312bde33e2396c46f0bf5138e0578d7109c6082c1b280af0e5a1e243a3832123060e523c4c3652296471c12983948e5b0d940be83cc89c702bc6b8820b015e0554271931b0da70d94848914b029e052c36982a111e11b4e179940f281a5a14b53801f028a064a271c20b06ca0f3410b84e30e8e160687a82da89c7082c1b283cd2296471c0bc83db9a524dba1cac46b0bf506ce5058a2c815f02bc2ad8155041606cc1ca83db0e5a279420383f30f12020c1668c15005220aa1edc0af0ab60e5410583db0e590e560d980af02aa082c9af832321ea0b64043872d072a1e244b8866f075217ec256825306ca5052256c159056f101c1f991ae836702bc2ad820b056e06cc25682d505b6279404380a107e6305427194150a161c1c8e044e39a3204dc109814703a512b6057855b04160f6e1ed8879282a44a420383f3026646ba1edc365026e084c9dc953f032506ce15b815504164d7c16a82db0366021c2e9840707e6222487a43b189c6319a15bc0af0e5a082a057c2b7015e055410583db0762279420383f3095a16043c48083059a20ac01486d290572ea401785fb0b5219ba3c4c32105b20e54337952c8b03084c0da8f48895b0fcc20389e51a1e47c42868ba929ca40021f0c01d027629121edc2b7015e0c240aa820b1c2e0ec4191832111362e8c79585812a9e022c04180a1226e102c1ed878907c212b46cd96710b390f861b2821307c11e2604581cd0b4612b625694be8e4f0e2461a44ada26a216c3ec87ef15364d342564581856e082c0aa80af07620c2470b832d0752452c9cd96231aba065450b858116ca1404388885b0fde201c290872725ae32cc62684e9269a3222393ccbf190e3b74656458189ea2e8c191889b05721adc137866f0bf62464129803106ca0f142c292a51aae369475c8dff1d5a3acc178805101ca077c39343b1856e055405783091c2e10ac54f8b3b269a0d1e4668bc0856f02bc0aa820b07620d1c19190f5056e0e5616c80870ba61c1420383f310ee532c9918394856f0d1c1d885d3015e0c8c87a82d911360c84105815514922e8c15b832d07524e6c2c08bcb240e4d622c0c36507960f821a3c3b10ba605541a3820a894b4db468e43b1815e055410583b1094a0c8c190866f21ea101c2fd952f05b20adc04385f5222d12960aa84a50762082c2c0931b065a0ea49ee82b10dbe48422c0c1550762160410544a58416055405783b10e8e452c9cd8153281a00a4016814f035e503c2e1849922290ec6057815504160ec419084a50cde0b644b885fb2a5a1b7c1d483c725d10f860c981530af90ec63a380af02aa082c5ee914a815f055410580af0ba61c143c483b105aa0b6c90280a107c227941f99323299642f441588d7079257fa46bc705217a1c143f981b503a520ae68c81370426052ca7c43e18e0a2e8c20583db07ae45949918de30c710ec60aa8789041602bc1d8842b116a174c43783e10b510ec605781550f12082c2e9842b10560ec410a8213113616145478a7287631c141d883cd11ce076446b955a91cf470c024916108160f6c1eb95f891af3cac5d1870503b2075409a87f32aa602147af911d016e0d5c1eb859d1a1218e2415c1550f12082c0578f2b0ba60d94a55882b07920762415c705238601248b0840b21720f5c1a586388f13082c05785d302aa1e2416a82db240a43d4024882b07e62226a65887726461c1406391610c72221421648778542538a415cba30816272c1ed91648f13082c0aa80af0ba60d1e1a3874793e2277a2d4c32f10550f863828f31056a0acc7748bdf01a64efc2a783e0868f1c14196914b273641b479892071ead02be0aa820b015e0d1c2d482d513ca0b6c05087470cde1dae99185fb2a5e54341294747810e0fcc4f283650cde17eca978ba90da730540ac85828b530554357834782aa082c2d481b385aa06cc1a382da8b530554369820b0b524c6a369c20b02aa02bc2c0d31b06ca42448a5939b26b206ac2c08583220d16069ec8581222e4c0c7f291148b03142c89490af231902be05785810cde27ca357c42b10c516060aa820b015e160427a866f0d5e054c35b857d0d8a2a7a357ce171e4d16060aa80af0856082c70b83650b0a13d42c0866f1cee389c252954b291236946c2883d171916060db87070cde0cfc252912b2a96556c5ef83530e8d02be05782db094b19bc0248918868f16041a340af894a02bc2be8e171eb116a61d493dd0b031b7c80044a5815e082c1b284a50563)) (q (ReplayFast.packedGroup 6 0x283c1c889f9141d273e152910d1e3e027c847464399b6190c56d49cb8a1a499c8918697297119662f3865891df3b8c476c6f517fd196632c8391151a19641c888ed178d19664e588ef0cb227b2477c3190472272c4778a24939723b4328865913d123b618c823911d9272619988469373176ca7245658aca0e3ca15496994aa0e445de496792ce4f7a1c9cb13072628324a4c9691425190e3218948908f178c42345a98bbe16a24cdc5e1249d262606390ee8133030404c497f83ca322a4bcc0e91df5246654f8a00919b11bc8ad4827931e43aa3fcd2091f9d1f5680590028fa7034c7914695818e1a520d8cae70361029604280a48e53418c899468185223b9218cc8cd0d020d5418c86510cb21ca430987d48e531a0418c8651015e23341aa87290ff10c6605788cd0d020d5418c88270c261f4c32f8fd6904f02bc18c88cd0d020d544b4872990fa4acc152962b0646008457885db2ae63c7c4b890950e4f423c0d483828d0325e448c8729063225fc3938aef047e33fc2e591f91dc6207437a882717fe588c8a5829129821a024bfc729015e33c24bcc72912ee0c6248cc31907121ca446689190c2630d248cc7290632246499e88cc92ef0e4452f491987220e2451a472986321ca448c8fc110b60e244b5c81f11122aaa48cc729063202bc845472992320c6446680af0c261ca44b586ef277a3f0442d881f11122ba24b5cc951f82216476988610e5633ac676940720462b942d38c5d0c164bac674898f1c111ca646689190c260c644bb8fc110b6207c394896a92ef02bc64a80af0c2633ac6768977272e4bd24bbcfc110b23b4c42d88310dde33ac676913f0d3619fc1cb8ee508f2404c66c4613a566184c99f8083014212448478f1f0dce3f7c0d1912692d732cc9d68ad092330c644b5891926dd25c612e8f1f092d25ae057839114a91ca640f872892d30e241c88a2a86330c645e3445f9b2a170a18cc0af151a25a47e0885b103e25ac5cc88cd12d225c47e088610e5602bc18c91ef08be0c2419083c7078212444bb89790d2e1b345e14979878212441e583c706423b444bc82cd0d1e581c8bf497983aa0764086813b07c606d24bbc6ef178625fc57c86970d3a2a2c5bc8b6b1cd63b445df839904da176c1308edb1d02118c6a04491854a405c1c1956309b6415a22fd1ef267e3f04430872b25660b5416d829f0546028476289771786117c34b8d25241a4cd45c58a8b0b4e25e42ce898f18d5117e7628a8b12f217f42ed94e30e0a438c22f86eb09220d2c1ab80d5041a0f324bcd1c70cd225e46d98365207925e68e38f9092ef56dc5e1897f0d2e1a7422fcbbf04c2176c31c94930c62438c786845f27050c667e0885b0fde1bbc057836f12f225dc5cf831902a62eaa4bccfc110b6207c93087ef12fe1a5c76889891f8a25e24c4c2d52b6e25e24bfced916f20e645b54979973e2efc18c85db29262eaa4bbcb9f261e26324b8cfc110b64df440f896b8f462f021b7d2b306120a947e088610e561bbc5e189ad06de1a745df4969815e2ef24b3c38f07222812476c8ed1f8124667e088d710b5245e34e920c919b02bc4668917071e2a3248bc9170ca2525248bca7b0cbe2d7a477c6f5232523b6aab885a91cf08fc58e48d7847e555a466c8cd28962d72466c0af28b602bc7e0885b103e1daa444c23f0be121de386838f16f51dae73885f08da70f1c4ac462994ca0e445e74581871e2d4a293c56724d914962e9840707e6138c9a2886e89c747c428694e486e34fd41c789d286c344748cf429b81be3602133c1352199082e90693fd0d2e55b20d9d62d230e0ada0aac39114ad053ea20856712ed02be0578d71015e0fec0d983c102aa0dc410581b307520ebc1cb814f015e385c16d82d5207a0a448e3952d08d60a6c2418f9b04ce3b644e4429b9c2e34a4555838917823d8c54b41b382aa0a6c184814f1c2e14940aa829b06c20c240a78e170e22216c43087ef0e560f1c0d9857f0b02149c7968e171c360cec3698bae836702bc105829b1c2e05540d9814f06c20c24271871110c21cac42d87ef0c521b4c2c0838924be3f444cd44e3ac72138a369cbc11f1e4bd45eb462998620e561c48bc286c30a6c0a7820b078e21da14dc0af03660dc416a920505b602841ca8155238e0a440a7903d0416385c35b829b19ae15fc20d870b1a520d8214dc395267e1c1c31485fb07da138c50b845508ce532c0ad84610dd60a6c2a694088c5305645d44525a31e120c7cd82671359138e1ff83ed299631220a7c14f0782082c0a783a9075e0dc41b280af02aa0b5414893232a5a054c237846b19ae138c69c862889c7385c385950306c3216c78e8831155e50c43ea414f86e2082c0d980af02aa054c8f784e3029e3b2460992b90c520e245e0860b1b4d053e105837103663db405791ef09c6054c66b8e170e16216c43087ef0e56385c0aa8309041606cc05791ef04260ffc1f694cb0b02149c290811d0a0207640e982cd036a052c0a78525175250441b086ea8b0351043668a3c89c7452c1cac2a10d450dc60d981550d5d06ce0578d71015e0fec0d983c102aa0e541b884e312cd0e5610581b3015e05541d48e170e22216c418874705b60b5486e82912a1a4c8c2ec83951a521fe45bf9431155d0dc6105836503660ea405781550e8e0b6c16a8d0718a2) (q (ReplayFast.packedGroup 6 0x8d450c4265a07212d4b4493572246291406984d500520abc34841478b065054a4740d1a05a02761b786d10316051c8ec809d1e8e202c06883ef06e225da068c6d103160dbc405849110b6207c04e83f50bce18f42858f470bd2171c06887031e9a12cc0d8d51503a9034635683f51e8e08d43338793255a051c099852d1c1620f403880c31ebe3cd204ec36f0da2062c0a391d9013a034421583ef12ed051e09d934681a3062c1b786d10bce1dac356814703b203442ed83f517c6438c34993f71dce06c43708f528363176c1308f4c81a30dbc368814703a607640c5876b0922216c40f85e70e120fd45f192691e9a22740689530828f1b443b586ad03160dbc8ec85e7026e04cc09d8fdf028e0fd4295852d16d206c424682651e9906c67ef8e0b0362030c0688071135506c67af81d51e6a2f8c95441478da21dac356818b06de476409d8133005e3f7c2958709092221647a691c1091a381459d8697266a31ac1c789e8813b062c1b791d90da2179c1cb809d028e0cac2158259075a176c5388f3503621a3c34b8ed913ca42645e3832923b90cae0a3809d072e062c1b791d90da21e647b391d7068e2ab41958a2b167649dca878c6a868f074c587953107ea160c297432ba81602742b28346828f062c1b791d90da21c240a3842b07560cac9a381d31f76068c923432b826604ec7ef91e7055a0ddc7628ff8828f0e5c04e940b0aca1c2c90a832a813b502c0c5836f23b21b4409b83f5277204d40e98b0f013a14d40a3842b034648f4538414786de1b440c58137161e074c9dc83b7028e156c2598cc9068d14d61b786d1031604dc0e98fbb026a0fd429a842b03460eac91e91e68a6b0dbc368818b026e074c7dd8b0f2772502c1db8147060a156c2598691068f4f2c1a3432b90b21e9c29a8b6d175a0cac5be4535871e0e245994371a0964ab20c5c36f0da2062c10983710bce0d9c91783cb1b5e179c47b8f892312284c11383f9005d12467e088ed0e19062e368837106de029c0ea88ef0a6a1b7c372836f0da20dc48a480a703aa043404285e7145e0f341848321092221dc80d91510542067c0c594ab0c4a04d427889b090ef284c63a44918bce0dbc36883712292029c51783cd03aa021424888768a6b0dbc3688371014e075429a88ef9f76526a29ac36f0da20dc48a480a703aa043404285e70a6a067c0c589f3295604d447783cd06120c8431284f107d23eb44d849f389223b020c5c0a722920754086818b295514d61b786d106e2029c8a481d5021a021415c84a1036e179c43b89f302ce062c52b88ef079a0c8429a8a65292619a46fc8d9f1d02077c06d904101292996aa4862d26a652da312c62529664bd49b048ef945e45220c5c1672292029c15c81b7031619c4237843708d623bc517c3c711ee3e2411390f293e754a40a1801f2a9d21de1b786d106e2029c0ea80850bce27cc52b8877079a0c8c19088ab036921de43b914893e7029c8a482b9036e211c0b3818b0ce211bc21b887708d623be6a388551b3921de1e388f71f120a8c879418b82ce062c74a8df91d02367c0c481df21a200cc6a4418b82ce061c0c58dff1d3636946ab81df21d1211e8a480a711dd0dc61b8880b86de10ac3b5c3470ed6216c7e0887716b91dae2f3881f1ce247e21b8c36f10c60dc4321c213041a0f0c4f9437190c6179c12586d106de0dc42ed8a49077a19a45344371ac7e0dbc368886314de04d4423864306e21dac538809d09e601b46d884b7020229cc1f4868910151dae2f38c0123221daa423c19f286e2992321c36f0da229bc09a8863146a179c125864314e2027479a81d91b6204745398697145e0c240ba83cd072e06c41bc8ed913362a0c0178b21108e1ea470e4a73a56a29cc34746438bce092c3348a6906de1b444318a6f026a190c062809d252a479c6d892b514e70ab401746438bce19a4388885906de1b44537813510c628d451e86972b42190c539940f1df129ce2f3824b14e622bc0c88e271cae09dc73b4a738bce092c541933515a22a7453985791ce2389a539cb8118d64b6c9d246438bce19a4125863d00e63e94430882d10b61fbc5688a9d12f6190a537c8630da20dbc2f38367245e2994537866914e2027479a83f903b2068c0a14a71a12a28f2537c24b14d339c470e4a659b2e0eb41e64135826a4d1a52bcb9d1461292637393790bc617840518edf266528fe246948c945f1c4442d88610fde1cac9aa8a2f071e2d624c6c98d0ad62e7a51ec68f0d1a56249794a35891a499c69a81a717ca403a17dc38f05f528b6246926704ae0bfc84a8e5d22e2007c44e85a124522532515c48d24ce28ac84a889c945712340d085a091df075408694aa8da30c6411c88ef0da2464a477d32911dd28964b88a45059e1a4c34784db2a0d284e0169342941f52648474a0b95a63072502c239172d27e62858575215e0fac4bbc9772665016ea55805b03b127cea8a815d066a0e024f2c9e516e527b6125831884b347c41fa825892ef0ab44eb42598a1a09621b7cc7913da0dbc4bb49f1872228924f6c36f178d27a65aa8b25169241ac5a749e5871e2ca21b7c36f11131bbc9de436f86de2f041c88a5906df4d7c44483911f82216c40f931b06de277e11c85f093b31a5cab948899f82216c40f8a11111227823eac48d04ba405c37287d493a3) (ReplayFast.packedGroup 6 0x452c04b805b21da0ab453882531c22503c04c9623036247fa04cd61d1405025e1d4914b055a0cb402d8a7106ca094c74e961d068e22742ce940f1eda41b202dd14b065a4e6c1d487050bb6026402d815320da068c7b68d5d277248fa02dd61d0bb6025c02d809922960ab41d4861921c61acc5e5870504960c6419686eb26f24e6c8a585150c7a122c83681f12b060854312463d84960c641e493590c4b04449a34619ac3a1c142ed914b055a0cb49bc939b07524494a69861909162f2c9ac83c90a2a164e8da81a9880a0c6204bc5db0e0a0cb437581112c3a280c9cd832d0bb61c14375811b00b6438c8a582ad26f2067c84a821503b2025c7ff802e80b711e404c85db0e0a4e6c0ca832d2c3a1bac280805b1406215c0d4885b100e164c4e841a99f821c4484c8885028d016e9cd832d0bb61c14375811b22960ab49bc9227005e0aacb0e81a91a4a02640cf8a3d01aa3e4c840805b0c7a04ec1e490cc80b718ec02d85f90495016e18c861d07fe1ab4548858500b60f24746461d8fda2bb430e8625071e2d845a3882516a118965d38bb9104a2f3230ecaf523164f8c58f41a9a29602642ed8705055a0cb49bc939b0752030c06386eb244e541c76780a312ee085476f40998bb61c14196939b274618941d48365065a176c9bc914b055a2c949cd81a92c46435cb0e90e30c3a4254a69821704960f34316809916451896382939b03522c942898624964b1c1419685db0dd52c8e18c8a028fdb1fb45e24b2186aa3b6257acaf523162d82501ca031b0d2c7618c9212962b0fc40574429804e10a428a4b13aaee44946a9960484c7098c9fa49cf8baa101415292412826273a587c5d525f20a949a48257267918fe1b28bca8c3f08e418c439d8c7e4d8c34e86cb0c3e0e749ff486f8e0a21bc19690b8939b197c4e64afb87864cca57cd6072b6e411a573c35525e92b6e12280ae959710f45654ad3848e28ea24bcf6121f64f5424b4acf848e09140174acb98fe0182564d15914b9051e0a38d0482bf057ca91815c870f504c1c34ab792c23f6a454c22911512ace02791c3273209140c54ab18dd63c3c08c958c955f03840334aad9c32351471f8e831d2209e4a734aa381ce0b1418b48b782163ffc63a421d843a22dc13b961a954307640ea810d2b6505860b181610186426a54fc04f0092553a43bd1e510ed0ace21582b29333152c78b4973a08a360a4b7d1270dce09722c8c4790b21219628583f3080e3c023d2c7a513191fb61c78d7a8f4b1e944cc814710ca1fb45b3896f0712282a4b7c55b0f4a266442b81471f8221647698861105a1c1c289832d240e2d942e3848325023e6a3f6c8571f82216c40f823f07120e3c8fc85eb141651dcb11961d12e51e964c687a50fd921964c0856b15a11e9637a833f013a2d9c11c8a9f0f4a21941c8838f07121c344b7947714164be41aa4a9f86520cf41c4811d14160e4492d896e8fdb0cfc04e8b670fda2a6e1fb8318953315342aa8f0e952f15442a58f0e81bb03744744a93aa2a15e48ab4a8fa0323c3a546c29f05b109fe13f8d3a92a7254c0d793da950740f4a1f807694ff014402a8d4294fb372c6e24a7b821604f253ac4d50d7d29ce20080ae906f1b8441b44c99c761324721496390ae3b6236fc0871bce258a2d4c2a10b510d3e1f8834f14d1052e337952f0dbe0fcc60a802f0296160a538d1c729fe0dfa537c3f1080a17cc97e45d78bae28fa36fc66f2a5e091c88785fb04de012436f848b2a9d29a6a97802f048e446a51fc159005d08b6122822c946b101c7624a33956627f2348c3f51cca143400f8f0f0d21217e37b885e945f05046ee8ea71cae246c995879a945b1234a694a2b8baa0e9c8874a258856259a368c5130da1286e2ea91e68da3175436849e98baa499a1d3c225074d27962d394a718d527161f88405299523be57886691c25239e0f895308a6b0fd429a4241978208fc477423d847a239c53f423d847a090454949ab8dd20cbc19890af0a5e442409e48ef9782090453e48eda44e1272405c575101522d6a8c8e30873b0e6c1ce882e906f1b943748a748ad315a492f480ba15e44223c9ca1b17060e44519438b8f262c7c1c58b828f270e3c41b476b842604d2368c48d1e991ab675d8d008d23470493f4643a24612341a34263a866098a31ec32d0752452c9cd842b033e068c7f591c70e0a47cc312c5db1f6917b684a868e8bd342ec5e045658542512229ac137137a4f0c1fe83eb0dca14447628a25260d124605083e0845b16a4197822d1afd122e1d492e8875b3b145f34371a12a02ca1b7c1a307090d1e95d868c8657122c017426588ca119c74a4235947e1b9451a41b1826a0344539418ba94e1fe20a3c9c51971027663c809c81a3068c09781d2813b0dbc368818b013a029c248885b103e051c106821507ea0fbc20191cb01a20f2c47b8f89053e08e406a85ed129a121c2e384d50d19034640f87a306de1b440c5809d014e2f0460280d103ae0f2c47b8f890472089c1c49195005e068c62240d1823a04cc068802e828f1b441b7818b013a029cb1a81b081a32f042f5823f071208e480d82a1156102761b7809d0c860dbc04e8215042608340c586d10bce22d41fa83ef080601c431e80d10ed60f240a3850b2252099411a85db201247cc5168f4d22de12cc0eb42358cce)))) (q (q (ReplayFast.packedGroup 6 0x3e40798d8d01fa37cc07f8e3301ae116422d88fa93fb06dc0dd8de9021a4a8247dc7350e821cdc69880512b3e3bac3448e2f11d22fcc26481bb0b3237a23cec4a109e91cee56e8e2e88b7132c72380f901fe0f7c22d92bf09e724cc55d445b87be1cec3ce84cb1c8e03e40798d8d01fe38cc22d84f31266397c6b48e2e88b338f447d8e3b08a238f447d84591c7523ee2278e410e661ef42658e4701f234c402880f31b1a01ec07e8df301fe38cc26195812b962fbc29985fd1c7241fc72144598996391c07c8d3101fe38cc55d86b91ac1113e07f8e3301e6363407e8df30996391c4ee89f91b7a113c22c88fa93f31cd43a082c721cd27760f081df1c8638e42a18d6a889f38ec39c877313a2132c72380f91a62014407e8df301e6363407f8e3301ae030c4ee84c3099238f42a1844e8ef71dec6f4444f889e42b46f449dd8e661ef439b80dd1c5e277429881771f85277620b9581079e38f42578e5e93a303e469880fd1be6266e0b789959c82059c0b48dbd129b042c7bb48fb818e030c2a381772105221e1bd8e2e8f2f024c04882bf036e46a471744cda6da31d2265c0ff1c660b9407c8d3100a203cc6c6803300f603f46f980d7099a38ec26587971c82110469787330e761ef45f7881b0f3a38e40f081dd1c8637a42cb8e03058a34e418b4597822603e407e80c10b2e064c86495190e0e0d6454c91688b2f044c06085970a6215542a68417079e31d22cbc11301f203f406180c125a61fdc1af91691ffe08ac7878efd0b2e40623cbc4cd1c76132c07f8e3305ca03e4698805101e63634019807b01fa37cc06b80c308ca23ec4a692310e9a1cdc3a08797110e37ac02f816712fb3f0c6de4887809e00cc6b085f910e6221c15c809321ce12846de852d07b91e5e03d8d3100a2206c3cb8e331a722a8c701494d81fa37cc0f090d31c8523ee07e8df311f607842a18e4291f7133471d84cb01fe38cc172869701f234c402880f31b1a00cc03d80fd1be6035c06192310e9a1cdc3a088fb1bd6017c0b388a31b7a05647bb48fb88ca03e469880f31b1a03f46f980ff1c6603046b08d390bf2013c439802b242e19aa439c40d10e61284477d28f1b791336ae685472b9a114486280f91a6203f46f98e4102de14c407f8e3305ca01440798d8d00f6035c72184cd03c24184a2881b70376161c9ac8de8914737cc69881691ef236f2423ceef1d952096010802b005a4ad4b03868d07c62be4adb8d5326251fd63b680e3040d1fb605388fb09ca228a32dc235085518d61228247185112de318863509be4c5a243c0a105b504864ee8a87024225f21a7c127132a1e6c24489908343532c7cb401d803a17e400e87ed06e2029c80d8f8908020bcc53283cb22922dd408688470ed60fdc1f890c3005e0f1c15082330cde06847af8e0b26ca12da0d0c1a10cb6342c2be93bf25a500763f68371014e54bc1f88a69069e121c00e84012a9e4ccc1e188468fdb022406080cd0fd9121e1f88a69090e45240868b74890f121c1e588f6890f083410a80a707e229a4123952f06e2121c06987ed093e02dc0d28e3103ae056481647eda96e0fdc27e448795f654b21b8c0a70baa58b43f684010bf60d3c1b895290796085410688f7053e0354243894d14ea44923f6c4052c5a1fb48a48b75021a17e480d82a325611fb61e585f91f110dc61fb962d0baa029c1f884010bf60d3ca9483cb042a083447b849706e2560ca17434f84260d3a3c4d51d13f91dd628683ef215e28ea352c09b2c222c6a052d10d054a558c80b899b0706136c77c80a48d170a94ab1901709b6192e94a8ef913f913c627883f9136118fe88682a50dce479a31ecd0f090118961528a1a8c3b19a45788e988c330384830459387ee4c1224bc8e121290c0e35b83031d86479a1eec5f908110d1e2cc959685df01fc84b42598d4a11fa0d8c6c309d902662c385ba812f10ac02dc09722960ab402d961d013217540d886e104b2190c9f5831885570d1c2ce42598132016c12c8a4322960ab4b0e93ea84b3452c156805b012e02642ea81b10e0e58749cd831921f609640d7849724e909661d4832d05de084c5c741b1865a29c49bc939b075217d4245863f0dd60f240f891b3240e164c7674099812e215c8a582ad065a016c538961d27360ea41b4833f0cd2092c18c80991c3a387c1b283c7079223bc6f880e721ca1e0c3ba8bcb03624d64289912304b2169c3fa85530f4a28ba0d8ce1f1be2077c0db8204813358747384097a2960ab4196805b14e24de4b0e83a9012e02640d883c70792280cb1185bb0c960aac177910f0d4619ba177d1b504910aae5788669049639ec72c8e2b04ee57b20d8d39b22960ab4196805b14e21c1c0d89359012e02649bc83c905561a2c17742aba2960ab4196805b14e2025c04c83c9078e4e6c38381b126b24de415582ef8dd61184024811103b10aae9cd83a922960ab4196805b14e21c1c9ac85f50a6202649bc961d067e17545248fdf1e6e2bc4334824b0c3a27e41ee813b15061ab427a8547115e0bba0d8d14b055a0cb402d8a710bea025c04c93792c3a4e6cb1192070a2617547ef868b15e219a4125859d0fea42bca5a89951ce236e204cc3a9065a1e2204bd14b05560cb49bc961d07520d9480f809701323db41e6906d042e124c06a4099865a4de41d483652c3a) (q (ReplayFast.packedGroup 6 0x38fc062806302c20b3c88592cd087717e4a6941619a6234e423a8e0280c7016471f87330f7a03cc7fb401181de37cc0f080f11c66015402c8e3f097e00ec06b80110e661cf439b87bd0fd623a40b084eb1d4238bc1e784a11cbe391a008c0ef1be607840788e3300aa016471f84bf0076035c03184eb2cba3a842508e451c8e0d0471782df11d200447ce81608683397c8768615244d00460778df301e238cc0768d3100aa00ec06b80c7002200243a68d2f1f423904024846b01f9058601d80591c7e03c47198ea11c8e03b4698884b01e717f494a406381de37cc0768d3100aa016471f84bf0076035c3f287e11f3a018c0c680f31c9e00440b38de9082e14c4a8c406381e238cc0768d3100b238fc06382e505be391c71786890966126401683cf08e6212c2fe875480bf390c0b0805f1c7a0f7c0318d8d01e238cc17282df1c8e38bc2598e5e80c7390c02c8e3f097e00ec21d87430e921cdc3f580631c6603ec07b8df31a62352c1a081691b7910ee721816100be38f41ef80c1087634c407b80f51c6637cc17282df1c8e38bc72f868909423534944928f1c0636f497f822715c110ee02f8e3d0172016471f84bf0076035c2228e3301f637cc21d8dbd02d207047ec8d4a888b0f7c01d82e505be018c7238e2f0fca397c39b84a11a6e0c2c420443b80be38f405c80591c7e12fc01d80d7018e37cc1a087330e721cf440787730fd613ac27784a11aa6161c2d785b10a621a84ad890f71c8e4304720859b2af610be0dd8de8868337cc019803b01860d046a5405f80b238fc25f803b018610ec3f287e30e6e1d0402f8e3301e203ec07b8d8d1be634c4251928f0066352c6de83419a5e059c72085471f85017e01d80591c7e0b8c17282df1c72391c717805f1b1a128c9448e03044e1ae402780bb1a6203d41a088ef1be50d0606380c107ae115c017842f1e3218849b640bb9ac234da02fce2f061200ec02c8e3f01da03bc6988df3017639144998d651672017c0b38e031b7a0b3c1a0443b8076016471f80d709d6128c6c680f11c660b9421d416180b238fc72184bf0002363407680f101de38cc0318d3100a237cc02c8e3f097e00ec06b87e101e6393c0b3816f1bd239042a3951881e701443f287e10e6e0634001806080c700ec02c8e3f1d4259747238e450c2e4a52000c0591c7e390c25f803b01ae031c06280c1000237cc07a96a71a6238cc0288033001a38f41ef80f31c9e37a40b080630e7a1fac750843bacba391c35c8e4482c334c4719803b00b238fc0608d611a7205846a5873d0fd63a8405d41618226059ca8a95190e0e151c2a78e4118ea05b46de40f3806600ec02c8e3f01ae1ccc3f080631d42358405dc6b91c8d0036698803300a238cc03d80591c7e12fc01d80d7018a128c14d84eb20a20ae415f87e11a7238bc727824d233637a41bd8e38800301ec02c8e3f1c8612fc01d80c5017614c407987bb031a0144000800d1a6203dc71981611c7a128c14d847f05720b1415f86731c06442c717416180a234c4786846300da05847228857128903ce01d80591c7e035c06387330fc213ac2518e3d21ee3c3472084571a6200cc55340bb9c86078403d80591c7e12fc01d80d70176206ca2887e10b0e13ac25084a301e502ee01d80511a62115c48a403b80b238fc06384370076390421c84451c7639141eb842d0176153c78b43dd9c8210e471d843721890ede6de818993fa38f205dc0591c7e00ec72084471a62010c21c8e3b07ae03d407b80bb079903ce6a98e3c807700ec06396b28177030c06280c12826532c1db403b886e016471f80d718ee38ec07b80ed01ea015425e843b1c6636346f98e4500f603cc39f87410076391c172874d031a07747218de903021f6a01dc0f71c66015402c8e3f097a03d46f980ed1b1a01ec079873f17de38e43dd8faf0086062405d8e43007638f46af858724f500ee07b8e3301ea37cc0768d8d00f62fbc71c83d907ba38bc01d8e0303023bda05dc0f51be6078405d43dd8d123944b008dbb247100ee01d8faf00f6016471f80c705be457c31b818d0ce637a47218599093d062602c8e3f018e12842518e3d01fb0f6472f8499081a38bc33985f922be380a079c04301fa12842518e3d07b203cc205852d1b7903f6944928f1c0636f40c48ef68177010c0768d8d01ea37cc07b8e3301ae02ec71e83d92a96059c0c48dbd03824104079c8730ef217e470140bb8b6a03b46c680591c7e128c07a8df301ee38cc06b92911c064a24942874480b303fc07980f91c66363469889d100b257cc4d98e03236e358202cc4cb1c8e03e469880fd1be603cc6c680ff1c66035c06087330e6a1cdc3a080bb086e116422d8e4113f236f42cb83dd0a5a3bd41eb95cd0d720134313862100b214f426643dd886e34c4028803300f638ec26484430a5a01345f780dd1c8a38e471783dd1c064a2481584a1036e06ec79591a91bd10f761ee85f909424b3415c80928b2f34c422d8e410066165c71d8443009a391423884a12512024c70182b9057e17e43e8d2cd1c5d165e22d92ef1c81116e22584411c8a1ae471d445983c227747218e41089f110422d40bb8e661ef47d784cb1c8e03cc6c680fd1be6113c22c80b9017607840ef81dd1c8638e46f487d121b2585c1b48e2f22ce380c2cb845baafe38ea22cc4cb1c8e) (ReplayFast.packedGroup 6 0x37cc1e68205822a07843fb83590a6205742d78167102e1ddc10041c589460f6471e41bf83be1fdc71c416f8f9237a2001c00321a5018e00886e70dc61ba406282b9057e018a001c0591c7e000c25e85531c75018e7aa8e2e8007000c2a18e408007000c00881bf1a62018c0b7816d1be60d648168dbc837f156c07a8df301da3634021853100221b8c374803b00b238fc0608359022a154ca488e3b02e636f40e0803921e238f41ec94131ecd018e0018531002200ec02c8e3f1a62018c6f98359022a154c8648e3b009a494c3b987af0ade147c0df81dd1bd20de47b341bfa0ba56e2031c01106b2045410b909c800714c400886e70dc61ba401d80591c7e031c06280c11c72000c6c680631be603d48d08d311c660b8c2a18e4101ba078c6f485531c7606fc6a587330f7a3e64ac083cf1c7a0d1c55884a102c106fe0b3816d2a2a36f419690c681bb34c40198e3300f6004401d80d71fea358469c822922d9018e71c81fd00c634c407b83cc80c7077c0018d8d0076035c019854300be3902001c03b01ae03b407880ef1a6238cc6f981df0a86390402f800301f9017e0b78ffd1a5d004601d80591c7e035c00881c51c820374698805f1b1a03bc6f9816f00c60c2c0df82051a5e38e439c81df25090c2e26084bd0976391c71d8e3d0a961544259921c840b018c02f8d8d0092071472080dd1a6203bc6f9816f00b238fc0788e33002200ec06b81bf1a5e287439e86c70d921fac7238e4509d641fc25091b91b7506fe03180dd1a6200440608035006e36f470185550a9a22da07ec16f00a2077c5f787f480bf06fc06080c70022031407e8df3234238cc06e8d31038a390401d80591c7e08146a58d230e7a0ae416282bf0fd6380c7178ff1009e4b348858e470bf21a2402f82c7897638f2102c1bf0182031c00880c501fa37cc8d080dd1a62071472080591c7e030c0b3816d1b7a3f0c08585550aa615347ff8c7502c238ea0dfc0c1018e004406280fd1be6468471980dd1a6200ec02c8e3f0942128c71e83d92b52576c1a38de9040a0b1c0df8854840b037469881c51c8203040b3816d1b7a0134102810b1fbd081606180c1009a042c0af418d86e606261e18e3881fb03746988033038a3904008803b00b238fc697816f0e6a1ce439e87410ee61fac6348de901fa1284251818c81fb00ec02c8e3f01ae030c947809109d636f425d818881bb03f471d80f71c66004401d80591c7e031c1eb8457085a266406e8e4481fb03b46c680f51be6004402c8e3f01ae030402180fd0942128c71e83d91bea56a4aed83470b0e37a40dd81dd040a347c0cd8dbd02063fe42aa81732ce108163b0876d040903f602c8e3f097a03d46f980ed1b1a071472080110076030c58887e50fc63e743e78741251e36f407e8009082e14c40b98fc281fb03b46c680f51be64a3c6de80d70186024407e81b70376161c12cc7231bd10716008854321a505867198e0302c23f4c94441b19bd20636aef8e3c81fb035c061928f0122357c1db40dd8d92318a04ac4c10361018e869801080bf00ec02c8e3f01ae391405d86c922ed004602c8e3f1c8612fc01d805f1c7600446c680951be603d407d8d311c6600cc00b8e3d0946003414d830b20a1005e07a8d31006603ec719806300b238fc25f803b01ae005c27590510fc634e43a0884105720afc39d401781f638cc07a8d3100f6015402c8e3f097e00ec06b80c70186030425082c3243638bc1ec923505be126433980170f1a3e8439b874d1a9605840f28167009e37a4089815e802f0afc16f83d900aa0a548af821b002e380cac6851b01fa03740f281131bd103f67ce8737082e02ec298922121950256031807b00aa016471f84bf0076035c06381e1012a25e40c68f9f0e9a1f840798fa109d634c425084a301ee38f471980430d92391423780fc812b018c02c8e3f097e071469880f71c660b8c16f8e391c5e09643f187cf0e82025471e83d109461e0423e8de90b0e0dec0da409581ae031434482c32512380c113910b08e60ae41bd842f01290b0e25083d91cbd096601d80591c7e035c275965d0942128c72283411c79071603180591c7e12fc01d80d7006603cc3a187e509d612842518e3d07b2397c71782c3038a023a079c03300761cdc6a58d2f1329018e02a80591c7e12fc01d80d71c8e018c71980fb01ee37cc69880f31c7a0f4425184eb0d0a1f943f184590f9e0962079ce4700c638cc07b8d3101f637cc02a803b00b238fc06180f308c621ac3f287e10e6e11644078d4b0d4e11142d9446380c638cc07d8df303c203dc69880591c7e12fc01d80d7018e1a7c35084590fca204c27585b10942161c91a44598076030c7ce87371b42352c222c53102ce05a44be40f39a6200cc6f98e4700f6016471f84bf0076035c4bc818d0d861ccc3f08e451a9634bc27581691c8212846de804d0a5a0f647f0406380f6015402c8e3f097e00ec06b80c701860c2417286c71d4225e43f287e30fc237cc39b8741049a393c07a81611c7237a4698800d0066352c71e81130f2e059c250815d2a320d7c71b8f0f2b19004602f8e3b00aa390c01d80591c7e03c40778e331be6004471e808100c6391c17286c712f1018e7218e3d01de37cc0f080f11c6603b469880591c7e018c71782df01e61c92031c0491c7a03c40768d3100b2))) (q (ReplayFast.packedGroup 6 0xcc06c8001036e03c427e84f501a612e426884cf09aa128471d8e3d1c8e02441e887430e7e3e743dd874b08fe391433988c50566007433840f1807e119471f40b9807e38fc25a803f1c7e13d401f8e3f002237cc05c81cf1b7a03bc698816d08ca3902077c03f1c7e059c77640b9807e345471f403f802237cc000816707b602e471d84bd00aa00fc27280111be606dc0e781cb1b7a37a408280ef1a6231dc0b680351c8203ec07840f383d603ca07dc0111be6059c0f581e51c8603ceb018543022e22d42dd40f19a62039403e83c3079638e47198f7f05c638bcb5889331a7217e46a740ef9f1a00fa05dce3b2b02107471e86b112d902e601f8167207a34c401f80111be6059c00080b91b7a05b472081eb0a8e003422992ef02c6546441b8f0d2912390c6f485a51c7a3c542c58e4510ae112462d40b982ce073c1ed409380025a8202cc2f909b6409201fc03f1b1a00446f98167000238ccb508d31006602e40db80591c82111c0b68dbd244240b407780bb1c8a24cc364885701262b0a077c53107b20f5c71e90f11c7502ee0088df3017200040b396a11a620164720816d1b7a488481687070a6201340858447036e363401980df0176115471d90f11c7a0224a658111011238ec026855918ea3fe40b084a12b5102ee02681b71b1a34c401980ef081e103429584a101221d0c39b8d3710ee34e202cc00102ce5a8469884e5002237cc0f58059086e112463b8e4507ae00342a3843102c620dc78a4059817206dc6c6800102ce5a8469880331c6601647018d3920563f4cb304059817206dc6c6800102ce5a8469880331c66037c02780591c7a0f6407980bb0e6a1d045f980f1011d03ce027846b0bf2092c206931f11ed01660088df303d602e40db8d8d0002059cb508d31006638cc06f84a30976460403180590e861b1c4998f9d1c8e11ac2fc86b90cd638ec2fe8ff681e338bc15c8fda81df38cc6c685f91c0634e416d8b8c81bb0ae414d40b98002059c00883db1be5024e69884e5002237cc720847702da11746de8e430aa64882031c0df132e024202cc0332cc21cd43a080df012206dc10c403f802200ee1e58df28023266c6988167002236f40b58017a0e63902008c99b1a6200048084003894613aa000c0171be600046c680ed1a6200fc0db800302ce05a46de804514f5000e0008d8d01da34c40788e330006390c00b8df303c2016471f803b01ae018c7178011059e34e47fe8aae80c7078425f92851acd00460008d8d01da34c402880f11c66000c72180171be6078402c8e3f097e004437386e30dd2035c0628233055e3d541bb8de91c7201f4ae9403f800236340788e3301da34c40018e43002e37cc0f080591c7e12fc01d80d7007e1dc43bb87730e6e1fac6b3965d1c5e391403195e900c2380c01885f9059e4b32031c011000236340768d3101e238cc02c8e3f0006390c25f80171be6078401f87731ace38bc1198115018603140b38169114636f41968045055e026c09e403f8006390c00b8df300b22b5c71f40018006390c00b8df300b238fc25f803b01ae00fc27587e70ee62b5c0318dbd002e37cc00080c3036e06ec12c406380b238fc0018e43002e37cc25f803b01ae00e40e0803f00af5194048403f8002016471f80c70942128c91a8e3c802f000c7218011018e030c06290fd01f63634719803f1b7a005c3b2805705720afc0318e2f1bd2079411982af037a041482a4057802e1d0c06180c5018e43f46c680f51a6200cc00080591c7e035c73c80931c7a128491a4017807e36f406180c5018e43f46c680f51a62000c721801100763e7439b8d4b02da390408a831b001a14c471d9581002d00fe07a80fb0002000c721801103d237a40f2804d007e08a402b916b1265015e008803f0452030c06280c721fa363403d80f51a6200cc07d8e3300b238fc0018e43097e00ec69b89750e6a0b8c17282df0e8238e47238e2f1ca20ddc1578689057239e471e403f8186031406390fd1b1a01ec07a8d31006603ec71980591c7e000c72184bf0076035c69c8e031a6e25d4162873505ca0b7c3a08e471c5e39e404982c31c79000600180110dd2161c2cf8001036e016471f80031c8612fc00880c30232392c0d68e3906fa0cb40f38e2f007e363407680f101de34c47198df31ace1dcc8ef8167114500fe0088001036e392c71c8119018606b41be8e2f0006390c0f380591c7e12fc06b803f1c6603ec07b8df31a62014407994d8807f004400081b70232030c0d6837d1c5e01fc7258e3905da000c72181e701ae0c2415f80571a6203d46f983590382081c6de8167007e3fca02bc0591c7e000c72184bf00221b9c37186e90076015c02880332d62339c69c8ab11c79003608a8547063500061028df301f603d41858d8d0006390c06e80b90002003471d8017802e38f206ec0d700b238fc01d80031c8612fc1858d8d040a37cc07a8d3101f638cc18880110b5e14c43fb8e3905c60372188c0331026204440087370e821f9c69b808f062213ba102c0591c7e000c72184bf0022035c0618379040a38e21bcc0031c86016471f830b1b1a2b5c1acc0031c86078402c8e3f00f612fc01d80d70eda1ddc40787eb0b6213ac38984a31c8e458471e868905da000440d834180aa38ea185c0591c7e000c72184bf0022035c06180f101de) (q (ReplayFast.packedGroup 6 0x114471d84691a6211947208437002237a40048d151b1a03bc0dd8531159100260008093012a000c2338e4510fa042c6f98de903ba114471d8e3d098611a469880e108ca390421b8011036e001472184d303f2035416e92650e9d001629980b92af5000e049810b0002404471f8df301d2017c721816d1c82025421b80111a6200140048d8d1a9604fc39e81f90fd627f471e84bb0005002607480110002020c054871d094212cc71e8081097613ac3f287e30e6e1f3c69795e90012380c23f89af059e2314719908d01fa38e2002cd311c7e37cc074805f1c86025421b8011036e04fc6c681cd1bd20774adc87730e7257a40028e02827f03a400880331a961cd439c87410ee602448c08c69094206c2002c1b71a62017c721816d1c8238fc04a8437012600440e68de903ba56e43b8876f0eee1dcc39b87630fd634bc002819b0b0e3c4c2de8e3b08ee494c58885f90a6212846a7824b151e278c785405f82da390471f8095086e004400084bf00be06dc8088d3101ca050c6f981e12af641dc09f87710eee14cc39b87eb1c76352caf484eb08aa363470184a113c624ca0a1c0930217042c0268171028504fe21b801103c255ec83b87710eee1dcc3ff87eb24a615c44358e3b0cbe05da02fc04d0126017c09f8df282ef1154722405f83c238fc07484bf02da390404a843700024044698817709d6128487a8d8d0066017a0bbc1e100221f9c3b991de82db05dc4a6416b8002076c1718e47211a38e20b0ce45082a34c40088f9d0e6e352c03080671b1a00244998959109625b417c8c42829f310c4ac4095829e024c04a855d1c81053e04a80930af9025604a81770126042ca554145935238fa04ac5310216025471d8093002239040b08d3108820514250814f1c7e12f40b580e51be605b43e3873d1a9634846c6416d8942025471d804d01260044ac084171c7a002489b80611b1a1cd43a08091036e04fa0b5c4bd08822c443f28f9d0e6e105c0048d2e829f004425a84af1b1a03c471e4145812a38ec220809300220004aa983d91c7a03c4ac08d8d0f861c7c87a81cd0ee637cc0db8de92af6077472195b9299238fa05ccf852b01025604980950216347204ac093009a0f5c20590272c82024c026902707ae102c00e809521f6000409795590052024c026902707ae102c00e8011017217cc2ea85d312b210ac15a913b209e23144c140b9809a409c1eb936d0bf6186c35c84312556391c2a28e41029e232204ac093009a409c1eb840b012a37a4000802f222e050c0bb8073003a02e43cf86b91c8e390410d85e7028a380c7208001064a033c06982f305ee0a9c7178e3906e6274c9fa951104762ad20a2cd311c0612840088e331a7257cc121873d1b1a1fac25a8ff11c7d02e672083d700023314722889b1a62112c279832501a60be45f44095812601341eb840b00220004042810d005e02546f980b91c824bbc0ce8e431a6207840a281b7039a363468580330a7a15148e08c750582434205cc093021a3474049804d204e0f5c2058085021a00bc0e6801d1a16153c2ab91c118ea0b044e94095821a072468e4093802202e471f852d1c82024c04a89a5026e44ba0b0c0011ce5025600084471ce634c2049c16b012610dc2968e41017238fc28f801100020fd429583eb08de11546988e3b012a363438e93c302c102560088d4b0e721cf43b987eb012a14cc72192211be631a45888de909460d1c71e40958022352c04a873882d702e4296809308aa38ec29884371c8238fc28f801108de34c492980958f5e15ba049c4370a5a390405c851f002200040498137012a0fd438e8d8d02d605b43d787391a96115c698416d8a6200442b74095812614b405c809502d705cc23b409587f6024c09b8e45086e14b405c8e3f002200041fa852b07d643d422b8d8d1a62037c6a5873d0fd605acad896af1c7a391c251809482d710dc69880111a961ce43d7887d17ce390428f8d0d0ae619644b440939c8a14b4720801107f6024c4dd89c30ca231ca0b0c9b70a6646fc72140938a5a02e41fd809324fa2bc472240fb8002044201fc0110b7600fa05cc0b9000203ec088c4cf09f503ee07d8437017200046588e3b0a5a390428f8e3d0222390c26984fa82230f44008878481f702e427a40f1888203be8068d4a817314b472080ef094212d41fa84af1c7a05cc6c68011000234c45978e3b08820f442618d4b0e661ef43dd84171abe14c42998587017103be28f80010a5a390477683f5095e34c471e80ef165e38ea077c011000211041e887851e06390a05cc5bb1c8500fea578e428023059c0088df3007e38fc0778d3101e239040b68dbd244240b438380b91522142c3fe9356817300040b380111be600fc71f80b91b1a03bc69880f103d639040b68dbd01f638cc910902d0e0e042c10c81b7039237a40888e391d3a358c3fe8e2f23aa45c41fa8e4722f6380c69c8342822300446f980ef1a6203c4720816d1b7a00040b381eb04320724910902d021600fc71f83af1f261ecc7788827295503ee0088df301de34c40788e4102da36f4910902d0e0e042c0f580b91b1a036401f8e3f02ce000410c83bf036e072471c8e9d1bd21ff43e091d51c5e0fd4149917b1c0503c601f8e3f08ca00446f9800102ce00fc71f80f12d9e0862078c03f1c7e02e46c680ef1a62) (ReplayFast.packedGroup 6 0x503c216400b80c634c4021804f000636f402b81051bd2021400581031c7e037c01c80110002017c6a584a109461cdc71e83d9223a0d1c1138e431c5e12fc0548df300b20efc7238e3903ce0bba031c043009e000c6de8057020a37a40f88e3f0072000481d8e4500e610dc03186c30d92391c719853705f238f406e832480c738fc0008043009e000c6de807308ae38ec25e846d1c823edc6f984370072064c0e280628087022c0008e0300860ae416082c5292e38ca021ce3f01be000c6de8039011e1d0c7ce81b91c8a05140218057020a37a40428015002200040398fb7086e115c6f98e3b21a212f420c81df03c225b471c908d1c8506e60a280011dfd05160a2812b9a62000c6de8057020a37a40818e3f0116004442a843718ee111c04983d71c8210c48ab831b0e0a07647ab40579c7e000c6de8039002204ac72081b907b2079402b8d3100be352c42a84a10e6a0ae43ac812d0a3e07fc0a2804f04a2102c2fc847683ff000c6de8039002238fc0958e410372079402b8d311a961cd43ac812d0a3e215415c805f09424e440a2804f04a217dc0ff8e33040b0afc7ed8e2e83ff0004aa241458572022c0008145292e0b020f6c4a102a21024786804f0a6202bc2b840578002593c02b415187b24a5c6a940579c7e04ac72081b903ca000c6de8039002238ec02b84a102a204b43ab875f0ec2200c0f68e430a6615ba0f6c3d9000636f41a395db1bd2161c68f92331be6078c0c4415180ae128471f8e3b008604ac72081b907b20224000851f081636a42378e4502a214cc72184d9101a07e42ea80d52a3a38cc36481931f6e37ca0a8ce3f03720f6402b84a10086147c205846f1c8a36a4001808b03da1b0c3648e471c66136c29b8499221e3c940a8820f03b229320f6ce3f1c7612f40958e410372079406f80031b7a00e400884ef0fca41bc3f140579c7e38ec25e812b1c8206e40f280df000636f401c805683d31fac27541e58872066c71d41b98256390471f80031b7a00e400880011c7a128c0dc8d3103ca10dc44d41e5800636f401c8e3f1c7a128c06f80910e921fac25d84ea8373111c02f412b9c7e037c0018dbd007200440dc8d31025638f4251918100be1d0c21b8c770eb604b428f85470af904ae0dc8d311c7e037c0018dbd0072022c0088181031a38ec63b8acb025621520edc089000636f401c80111a96017c2508d53068e161c04a8de8832712f40018dbd007210e403184a31c7a128406f80111a4e1f9c3b9820118d207846f483471c8506362298f0c82bf0f5c2be85830a52113437541459a62380c0088e331a72522a05dc089000212cc87a8049028a02ec229913b0a82354c9c8818b055222aa0a2c0032252000400181e9009212cc1ec84110b8a390404490f5238600440a2815f03da528472395771da23f7405e80af029a271a0afc0030a264384a53859f159e445c0e5872d0326057a0a2c0010966470c02483d9082243d4044800300220d1caed880d1bd2074c45592f9053e38bc0c6821314162682088c4b3022102ee2598011017644dc2bb9621028902ee71d80490966000487a91c307b214c40018dbd002210dc236846508d615d46988e3f1c8a104401a80e5097a54bc03080bd0e661ef405d8543294d060629880890022000403d8181086e114c236846508d638ec6988a7f1c7e39140728d4b097a1ccc3de841d12da136c2a18e43015237cc10290248303151c0c08e3f01f712bc07d418183b634c40c0857720e5076e06f81db1c7612f40018dbd007214c4008925300c21d747c387330e6a1ef43a08417002a150c72180a91be607fc6f481e5037a4a34919809110aa066428f858709420ae41b48a1717461024a508e348153000c6de81c1015107fe71d81db01be00440018dbd0072018439981f10a86390c02a807b011200040ff84db01aa081611782dd049a38e20ffce3b0022000c6de803901be0184399805500f6391c0ff8e3905e209320ffc011000636f401c80df00c21cf43f583bf1d4238ca0f4d129226d060689b8d8d07b238ec0018dbd0002010c038840b0942060472081791be64a3c7d18b1083b7139471d843918ee39040dcc18120e5066e21b83d91e1a00040cd81b92d1238fa0dcc4e5086e000c2a380932252010c205419b886e3c3400084af1136024a04ac0031b7a06f408287330e6a1d843a0819b000636f40de800103ca078c7218e3909b244e48d2809482571cd43ac812a8363000c6de81b91c8206c40dd8d3083934a3c6c640e780220be40738e3283770f640218469253106c60018dbd03ba1f3471f957b1c8655fc7758e3b0b0e11043e4419d8b0e3baa073c0e703fd05c6299816d830239020a1c4a10946102c0248d8c827f21f400084ef2cba1b0c719827b1c8d042e2598e3d0976004421b845708aa34c472280e501de1f943f087371036019c16e814f294903f67798d3081df128425980b9858e13aa054c0d90022352c09f87391c861dcc7c040959c5e2fcc71940939c7e34c42238c770a8e390202fcd4b01b24292004ca311789001616e80d48007000c0008005095e0442002c093012a000c0858df308a238ec2348d3108ca390421b80111c7a00240f8805f036e07340028d8d1c8603bc269926480bf07c40088d151b1a03bc29885332a42390a004ce3d01260254001810b1be6))))) (q (q (q (ReplayFast.packedGroup 6 0x25407e8e43012a00ec720844f01c2000c6de80351c8607ec000809509a645cc717803b1c8234bc39a8741002636340e0808f17e60ae471982f72615004e39a87590e663ebc0018dbd006a07ec00084d322e638bc00a8e3d0022020c81f8d15211a405415c81b71c8e231416e85bf052e004c7d540958076390472180151c7a000c6de8011000238fc04980e91b1a020c8468e47012a34c401a84471a5e2874399873d0d8e01247d787eb1c6603bc05691ab13c60ae47178e03043e16fa04ac03b1c8238fc0008e4301263634041908d1c8e0f740558e3b002a38f41e880bb1c8a11bc04a40bb8d8602ec8ae40958126025205dcf9d0fca349a055c0010106423472381fb09ba02ec06a82dd05ee38cc75086c70fd2205435583d708ae421202fd0c51c7500ee72192ef00be00ec0558093012a31da05dc01500023c240fd9173118902ae721805f00023c0a04ac3131b1900ee721805f000636f40088001012a34c401a80e100c21cd43a0803b09a613dc25084b5039100ee72180931b1a01240418e3f00be150c62992ef1c76005471e84c307a200440018dbd012a34c401a80e100c21ccc3de84190dfa1cf43f5873700aa156c040800103f200ec0ee81bf03be37a471c811322ae42341af8e471ffe1814017821b0e36041c08486dd0a1100ee04180151c7a130c1e887bd08320154040800110360b740b580d51c66138472382ef0d3e38bc01d84ec812b017c000889a8127000c6de81c10015017e21b80151c7a4bbc71d83d1098601540018dbd00220004232846d08d638fc6988e4501d200d4030887d02c21ccc3de841912da423471c81df29b238bc01ec1f91cb900ee25091aa802b00ec0018dbd002a36340c080fb001607040de8df31bd2044c18d401587b200ec0018dbd0022000405d84b3009202ac0db803d1a6200d400a843708ca38fc07280610e6a1d6402f84110a3e15ec09681052a3237a202fc03b002a11ac00084b3238654bc05e805f00760054235843708ca38fc01e80bb031a38ec69880e502c220e425e8e450092000425980ab09b2136c72194a71c8e25b43198a170d862e0433986a880bf00ec00a846b000212cc8e1952f017a00440018dbd007a34c401a843708ca38fc07280610e66012405583d9246e1264a5381a501b9005600084b3002a587c71f4015800212cc8e1804901560f642058be30a3e000c6de803d1a6200d40db803b0176063471d8089002210f407280610e661cd43de8759025a040c00a8105109637a42fe81f10296059201ec049000200ec23680728077000c04a8d8d00be00f401d84b308ae054201dc0951b1a017c01e80012506024c7218e411c7614cc264805f000636f401d8de9020a02546c681b7017612cc0dd8e3f03ca314c663846f0b0e3914a50896d0c66333202fc0931c8602546c684790002017c0888e3e812702546c684b30125037633981b71bd2000c00081d305760a7c71790930311024e26c803b012a36340018001017643d498681d2807702546c6803b1c8613642cc9236807700ec71f80951b1a390423c801100be04ac06e81cb1be607841ec80e904021dc43b687770ffe1fac0f881130966079443580e709ae0d0404940e78112000406a80e70931037604a8d8d08f200ec71f80dd00bd04ae04a8d8d08f200ec71f805f036e037625990dc81530f2c719405f9a62039402f403b812a363423c8001096202a472180dd036e4374698805f01c6038401d8e3281bb03742cd8001012a3634054812b29d23452095c001012a36347c98d1501ba000404a8d8d0152390c25884cf011211e40e594a71be607841ec849901ce34c4070805e81cf19cc16e803d2a7e00bc15c829f04363b447178295293a039a06ec0951b1a133c91b40a9896216640fa8347094e00ac01085e11ebe02b47d99110812b02546f980dd1c861dec04a8df3000636f40e0800b020a07740d8876f1dd61d8c7ca40959c8202240018dbd0022051469881771c7611046a580a91bd206f404a819d001502a60a284790152390c2cc8eeb025505de23c81450152390c698877b07be000c6de81bd0336076a0b7c0012c9d051600181bb025501de000817900ed04ae0018dbd038e002a06ec4790152000c6de81c10376002a054cd3101b2017e7208e3d000636f4698803500a2004407d8e3f088e12fc0308a1d0e661ce43d7805f0127203c3de84bf1c7a004426b84db1c76391c29986c31b42181c34e8f990ae21a7c38685ad07a6393c79e405f9c8203ec71f8d31088e12fc00880031b7a00d4030873d0fd613ac25087330e721ebc0448051000248d42c3913300be035416e8e4f1bd2044c0318409174607b4ac68e3b015e14cc2b840639a62390471f8447000636f4008803500c21ccc02f873d0fd6203c3de84bf143a018c71d84770a6618ec7cc841d0b5e16b41ea81e710bd018e09f817680bf000c6de81eb03e205bc6f94059800636f401a8011099e134471e8e3b088214cc02bd00d00c1010e15c8e03058a38cc04582c105e60004192400b8022010c02780631a62002c7198057126645d415c820480af002c71980631a62010c02780031b7a015c0828de9002217e402c885505720afc3e840599a62013c0428e3f086e31dc223809307ae331472084312a32455c2948d6c8017018c09582b9001610dc63b809307ae) (q (ReplayFast.packedGroup 6 0xffcb5080c1222d000e699827f1aad000600080031c850006005800108a238fc00a8e3d002e128c6c68049094200146f98ca51bd2004c69880e5001a162c0314003800a37cc005800108a238fc00a8e3d0022004c6988437000636f401a80e500c21cf43f584551c8a12ec0f7813e802f00440098d31000210dc0018dbd006a002c2288e3f01ca018439e87eb002a02e2006c00108a6002a000c0131a62002c0028df300220f5c00085312b9a10b471f84b9001a3904223803d04262692006c00b07ae0004298842d09ba390cae68e3f2912004c69880051be6005471e8011001a05f4a8c9059106e37a478a85a50b16391422489a28003002c01c8547007600e40008e3f002a38f400580170d72391c26383d7002634c40088e41088e312c4d2803d1e8e050a01dc039002634c40008e3f01ca005471e800b002e1ae472384c7000636f401a8011094200ec720844700c207a439e403b8a8e002a01cc0011c7e002c00b80131a625224629861b0c22111c0af8e4080030004597800a802f005c71f800b1dea1344722887d07ae000c6de80131a6200d40028df3002a38f40408011000207ac86280ad204a390c16e84c5007238e40f3803b0c5a38cc49980e31bd500ee71c8e431c8e50bc38985d304a62b14640403980161344722887d002600146f98015000240dc89c91a5285e231449985db157d005e72280031b7a004c6988035001600146f980151c7a004425d80e50892018439e87eb03d604fa009c16f001700146f9800b002605e477640138016005c0db80051be638ec0018dbd1a6200d400984370882110c7208e4502fa20ec72380390076363401f84a1012203cc0eb83c30e7e390ca8a8e390f620cfc1d2403f801634c40098e3b0882390422184711c8900ee25a84708073036402f4013800636f400980151c7a38ec0028df3002256043e3873d29c2038c054400b801600146f9843700ee31da005c017000a37cc0db800b1b1a38fc01d80e5007100ee00a8e3d002638ecac087c70e7a005c0028df3036e002c6c680031b7a0044a708039a06a34c200bc0131c7600146f980151c7a000c6de8011002e38fc7838d3118ee00d40728056802f004c0028df303d6005471e8e3b0022000478382191a6205f472080f10071004e0028df303d638ec298803b1c8214cc72180131c7600ec72080051be6005c7838d310882005471e84c3007b00146f980151c7a000c6de8011006a0394030873d0fd613ac25084a31a0e363201dc017000a37cc0f5800102fa086200bc531000a37cc0f5821302c6546441b8e31007d004ea908e3e800b00140498d8d0076004c02891188027004c0028e3f01d2005471e84c503c202040018dbd0022005c0e19060802f00140498d8d009200ec041800300020b74021801700b2391c172803d1c65005e01d80050126363471f8e3b002e31dc21c816d2485005e00a8e3d07a21cdc7ce80051c7e03a40018dbd00223e6400b94e11a6101661eb904f0d72137c9fb87030c4203542a3854f0dd6056c0ab8433282608a419b4043800a004c71f80e903c20044951403d85e20f0471c403b808638ec21b8005012636340098e3f03c2005471e8081000636f4000845308ae39046988051007a042c01d4043886e00140498d8d002638fc07481e1002a38f4008800107a2016472085331f321f0c7ce87730085016621b8005012636340098e3f01d20784008800108da11ac0b0877100871f9404a8200807706dc87a4017802614cc0b88016800b00ec00a8e3d002613140f0808100223bcc6988051011e37a404281f1000a39040218587036a1864042800105ba035426a8e4705e20bac4438e38800b038402880151c7a004c26281e1010200440008059000a1862021c0ab1c763bcc0478de903fa02ec00a8e3d00863bcc69880e100a210dc00984c503c202043a687cf0f3a357a05dc11303e20214001800105ba035426a8e4705ca0bc41758e331c7238bc8d48d5d03b102b622584431c8238ec055c5472b99023e69880e1000636f401d80151c7a004c0f080110b163df468f40438076010c720808f2caa34c2047c01303c2000c6de8011006a559a02fcd8d096a13d2021c03b002607840018dbd01fa00f601a8d2f1f4e40ca01dc0031b7a06dc0e080399a2a3632009c0151c7a390c00984c3097638ecabf8e3e802700ec721801300720f7471f40398072391c01d8e410026116c07e40138072391c0098e3903be00ec7208e43002a38f404080031b7a00040218d31006a038401e805e808700e472380131c72390c00080ab011e010c01ec03d05d9023e7218055011e38ea055c0e91de638fa021c0131c72077c00a8e3d010200447bd4039802638e40ef803b1c82005471e8081000636f417880ab1b1a00e406d8093008603f402fc0510159010e01d8e411c8610dc0218d310882017a021c0ab1b1a024c0018dbd01b6004c71c82f103be00ec7208e43002a38f4040957f1c76015421f874d1c8a1d04782804321cd02ae01d8e43000202ac21b83dd1c7e134c94e40ab802638e417881df0076390400a8e3d0102000c6de80ab1a62014401a80e1015b3da469740ab802638e41788e430002023c71d8055015638fc26984b508d213da055c1df002a38f40408011000203a470790610fd602560db80ef21e9023e22b90c48027) (ReplayFast.packedGroup 6 0x51a41fd811d0daa30aa056c0a91556024c056899d10ae2de4610955510b602d446b8c2a816b0fec04940ada78604dc055c21311ce074a054cc3116f2007c0548125133a30d40a98dd1184102a642b80ab015202b40a98a0a815b02ac00f8b79120a0e443888a2910b6218c3f785231e861b6c5028c248157007c61092b90a0502a642b833f1202240c6178c3515ce3f0434d8861266a3b643959042812702ac00f80a9181a30cca888c310cba1c4442d87ef015a2f845bc83911452218c00e80af0ad226741b28092815b2de419f8c33186202a4008c011155502ae8a2931b0152007460b8c33181a2aac33180ab015a30b4378870b10c21cac61a8917186102b66198c0d1556198c0558711263621843958c33015202b46068aab0cc62414431801d1862305c61a90230a4a30ba056cc33155602a45bc8011186102ae6198c0d0ada158c4ce8c211e8e4c6a054cc331856303432b8b79186a3f044b5885a802300446168be11d62216c3f7838f166202a460685d310c21cac3ec865f263a007460b8c350416408c61740a987f632f400f8c2125723cb2049c093182d02562fc8e8e8127303427a85f92ac10046619809d185630c40088c330c9a2f8412d85fd0dea24044818eb1071e4b9c02b885b10c2216459882390f421e1c39587a7051a4dd41459445263a038c186801d182e30d4049891727f609347f7401197c2096c2fe816718660d9c97392cf0021024e61a8c2d18664d8c61840918d3a19149ff408fa95a4f22045c05b013901de2e98d3d00ca1472035c50d2255019602785fa80c7306c623406181960334360405f87de42c202cc29d09e1015e52180ae80a3175412e8245048e58bc24a802e80970a741d58382808b1c1c7a3850b0aea51a41fe89ab02661e8c7fc8bc080872f041aa93bc807b011408681cd027900ee37891a30c19002e0058afe8063028416b401f803e32bc65b80170139007e65b8ad1003e197c65a401fa8be2d0c65b801f015e0914641801717d62e7c65c86f512461c341c4886110b230741c8872b1da6290497c8cb3196a1a6c906913f189a0e5c351401fa8be2d0c5cf801d2659005e65b945f1686005cb0e94de802f32cc42b833f123e248465a8cb91f822b9c34d8861266a258c39581e705c61b2c25f80eb017e1ed41dd83a280275454ae193ab0b3d001e1f48976800b00ec2e28013000a10dc19f81590002005c028805710ae42dc67b86030086007c54a803d1b1e346c6cc900500b23e0c01787330062012c03283fb000e049456a403d8076004c00b80050b8a015c42b800119ee180c01e805f1a8500f602b803b0002171442b8cf70c06004c00b833f086e00f4730805fa3320166383854f1e1d015e028803b00020cfc00284371a92007c0218d9f007a399a028c0050026005c0ac8707008e445c2408f610492532c78794cf0a9e40fc23b40438026005c1139198803f00ec0028933002e1c1c0098043003e00b411582292a5e3c3c0d094cf281e153c17b90a701fe11da021c017233100f68298d36802f001401d85c5007a0004043887d1cce0b9c6a480831b3e03640428ded01123a2c02985310086005c2a9897f1d2d010e06680cb0076171435f403d811221f4b1680cd010e22944ab893323a6379a01dc013000a10dc112803b0bfa109c4f78a7f007a02140438083011221f46cf8d491cce3a2c7428ded01b2572c2618f9d06ba3a0401fc1e329b100f601d85d3002608944f7851711e100ee00992dd237a032c112919880270fdc0578aed1ae2004a00ad4e52459004e009910f07ee02bc4644013800a004c45780151dde531a009c3f7015e443c0098005281e474c3078f3125c2452c1c54015802a00ec6ad82831c5900ee14482851a59005673e8d3f050e3852009c3f7015e004c88780052a5e17ec1ff88f10b8e174c67b826f002a022c01d82d524fe343c3698b01160a2b345718699082619ea01dc2cd115e2bb200ad52f0bf6174c13780af0b8e443c16d82d906120a443698015160a2c0467b869925c619f2002c03b07ee02bc0028013810e020c16c887d0106021c8e68197117d0016009817f002600ec1b381590009004e01d801300d617ec0a691168027004c01d83ff0bf634f477785d704e1004e01d83f7015e443c2e296a119ee031406386bb08ae004a01dc00f0b8a010401e857908ae00ec06580cd23d61afc902889902a622c49bc94190dd20c9c37183970ab2169c00988f30df6257201dc5f707da00f401d800f0b8a23c4567803f044e1a3c22b800f130a05fc009403f807623c411385f7001e1714937803d00da0fdc1f6803b159e470c478822704520dfc01f901d030e07643a3403f807623c400785f70b8a089c02080b50d6e54747db83cc807b00ec020806f0182445c24080f9018e030c062904d1e4a40f400785c508ae0fec1f688f108da089ca55929514363d2c01e8cf706aa00fc311879b1baa06bc3cd8de11b8637246da8dbf1b5a0774187403d80de4a5406180c1207a004c1b3914b2a463d7c0e887468077010422b846d07f611a400785c5029a01bc7929295007633dc241803c807f1e9401ec6c519e900ee2fb804100de4a54007851706ce004e00b80128073394c75b86091d4500d672a86031d49005eac591c4802b4bc4576400d95fa3e3c581400b8d3a1a6c57b40058bf6))) (q (ReplayFast.packedGroup 6 0x3a7a0afc0ab00120e448ac410581564b442e5800918261bbc5e892ca81570584055809d020a33ac0af8163026e20d410989bd192a074c66c819519e2382418e8cec82c702ac04e8969020b05ac01081610156041419485630de6156c1aa8a7304720e441c4870d016a216c3d0833d023a058c1fd8a3682c710ac7a291d102c505ae055809d02c2156c0108ccb12520e3c1c88b49149a058c7a2416587260e3c4fb4105820a3afa0b1c5110a1e2b3c53940ab82c2156c0b18165263602ac7a24165a2960ea40b2842b27720b347b64165a26641b20b1c16106ca04dc98d914b0752058c088829113fe1c144c284891231058e0b0816306320d948a582cb24b9058e0b081370ab60fbc98d83a9065a1dd47f4416188360584a3c83fb282905864df8355111242620afd3cf18b904165fe809d07f62fd2030c5d50d1e286c94a878880473a5419f8085010e020c0448def1cd236941a983511cae3a6ca62822103c6008c6ee8105037a1d9c0cc86730cee1d947d480610bfa487a011ce95069a021c734835306a20ba404294c502a6020c6d28023004a0cfc0af917b242217dc879415f9cae389c82d8fd522cd055e42b870c82a31234859912282470e645ea41218242048c09289d482970a848a540bbac5a02ea0a2c6f51399050e3d48846827f19cc573412d919a35c206fc0df230104ae2688fbc81e30ccc078411180b64e82085c5df158102ce35980b28213176c92841078baa4b0a081c55f0a0503fe21b920081fb062ca7740fba4120d82079c5db0d0d03c62ef823681df016c86a40e186ca3a52060d2f918b9029642b8fc080a30084021c389016900ee2e691f480432f0c0108043177d00865e2802110c21bc49764021978a00ec5b58043177e008405a8a8b0e5e2f1a010cbc500862efc322803b013a2ef45b586f5105a00845e080e71b264be434b8a8b04b635d437f88590db21e9c1a28397014a1a2a021c02117822f1401d809d177a17545b580e711ba2a2c32f8eb110b23b4c0219573008b2c3c12e89cf00a25282021cbc7016a02745de80e716d647f433a86970b4e3b4498d837104c202bc5898247031500ee5e280211782039cb0e80b5008a2efc5e380e1177a00ec1c680431421011642b80e70bfa1bc402280c1177900865e28021177a19cc073835510462f1a010c021067e19cc46c88db15162f141aa80ef06d2452c1488bc70d364bd476c93351f820c5418681e710b621841d188310e561ed433f8f510d9503be01080ef178a038407340ef978a2efc54586490042039c378848927520302010ca8b0ce62f141aa80ef177a2dac96f8eb1177e218439580f10cca2e2c0798bc516d61bd407380ef177a007498d92df177e174c20280f10cca3ac442c8ed311ba2f1c010869b280e1c5ca09839714760dfc63582a1205103c65b58bc51d62218439580ef177a19cc1aa80f107f610045c580f39732408c5e340f181de2ef45e28b6b25be2efc2e980e700ca54bc758885b0fde237418f8cbd0e064fd4a2980f115b20fc400e9413263503c6214840a81df02745e240e987665592073cbc501b3039c5458b17177a2f1c37793b3178203645de40e781ce1abc5e940e797a62f1c37780e717320fdc2008bc31716098c9ad885b10c61fbc32d945281cf2f1c37784a101e255dc34b80e71716098c7e38bc281cf128407780f12aee5284057804f0bf217545e383fb003e545c074920701cd03c63c580ae81df10ec05740e984722c5c5b58a8b04923f6c1128dd117563cfc5df825b0c9a0af47e6402180422f0a073cdd1175500865e386ef17162a2c331870d10b23b4c430872b16d61774010802b005a0fc45cc9023241a2f0434b8d9307c6209405a8bb30e06383433a40e1816a4c6442b8bc71f82216476988610e56174c5e188dd003a2e640708bc1280e408c5c586650902145c4f240e1803a02bc123824510ae2f1c7e088591da62374070818b016e169c4dc926b0d2e53da070c857178e3f0442c8ed310b6201c05a88dd1766038493592770d2e0db42c8912481c302bc123824518d6461c4298acf06b617e469540c1816a1c3442c8ed310c21cac5e182b911ba236446d8bbf178e4d2c998869d0b4e079c1cd89ad27f620bc3058bc100ae0914123838d142200740c58b9918d639ac8c388f0808b03045df404380862c5c04b82fa8087215c7e088591da6216c3f786ef11ba4ef45e0808b0bb603a45d98043092201145d594010d2e4ad476894e2808b142c1f789b88087007c0708fd080772f1442b8bc70dde3f04021885b1782207c403808b007602d41c68a11008a039a01dcbc517561bcc0218bc1178a215c5d586f30e1a21647698bc32286007c04580d9016a2f1c01d8bb318d6141c2c78718808b2f1442b88dd008a2e2c30f829881cf2f1442b80e681d32f1442b8fc110b62f0c01d80e7803e44c4070c00902a6263201dc2b9011602d442b88d911b62f1c01d8bbf0bb6272c070403b90ae3f04430872b0b923ee41ce80910d3a09dc01d40e18a1a179c68680dd8632036e027824e81b32f140458862818348545e240bd8a16202a021c673008502ee0288b0e8173175412b82272baa28b2006c3f114d1002e57f800b0019004661880a900222de205acc33186202a45bc80ad002230aa056c09d015330cc98d80a918622de40498aab015a) (q (ReplayFast.packedGroup 6 0x14bc099806d01e602f41518ed10d26136c77c806fa0be042438f820880bf002c1fd80230aea017c8998729296a057c08791271291017e00583eb00460fd4026805f054a25c437395150709017e1fd800b07fa0fac1fa806f00be0c62037ca63071a30f2005d4690d6e0ff41fd80230aea10dc02682b901b606dc07d830906420c8c13983670cd22bc40378e951d323524464800b029e367c1e5926310a903ee1fd80fb19dd00f61fe83eb00460fd46b794f5007a042207dc0db07fa0fac2ba83f50a1603ec080920518290406787831881f70fec026802301b61b8c07d9205017a040414882d5044a4bdc1b3866912662b92080c10107122f0c5e48489178104267f182da820330dc61d8489187103ee09983fd07d6008c9bc80bd004e0a8407d40db87f60fd401180db19dd03ee01e82d681b7213c18c40ab8cd22622024c02d0bc60122036c025010e032c8f8810902ed008e01183eb07fa0fd4a34813101e601b4732802f010e05da036c02307d63d1c1fa82a31da21a4c0bb84930d221c0c325405f849e08ac024c2a302ed008e7a383f500920c643c98f4700460fac1fe941b14764d62024c02307d60fec1fe8049263e275a024cf47009a0fec02f8792804f00bca0995fa80473d1c1fa804d03ee012401387990045009e024946907f6482c1f583fd1e8e0fd40138138809307dc1f5850b07fa0124381898f1e1e05347328f110b81012602483fb0cd10126a34804900da4042024c3fb0a1615d4024813110ee1b8c23b959f07f60ff41278227026207dc1fa804d153232a446892c080bf02744a4404983ee01241fd83f507fa4e447a391e300be00a41148a97044e32a41c2931a80bf142c5f34049a3de01341fa8f47084607dc01183fd075a0fd41fe8f47004f0a8493f40239ece451c87a917305a5006e02480270046006c383850b217d0136024802700461c1c2858f0f23ca46248b4404982a60124a34801b009a009c0119211260201242ba83f50e0e142c3dc80bd2382452c02f90e12b3227d441f85b719a1017e00d870700920fd401188ed0a160134013921126021ee405e91c1229608c40ad81b51ee64044334805f0846557406a83af0155017e1fa831901b5013602485750a16056401191ef215e4f02024c05f004e012402683190ca61ab427a83531d1d013607d804904d2100c1f791ef147d012607d805f0bfa009c011804d0e0e142c6958049080647bc0ac92c680930c64206804909ea194c35681691ca6389473a821d1b4503ee013802300361c1c28580fb07de48442f291c104620b541e383c104a503ee013802300361c1c95e921081b71adc67b88c91b56183c58e404da3de009c01187070a1605640268fff081a00bc8e0901b2319017e3388027804e47bc2564027804617dc908402386620cbc00d80fb0046020c01782b707de0f5c1f5815324860d3427a86711432036c04d402381f60cbc1988027005e006c19680231426553a013c02300360cb419783310202017c07d80271aee054c8ec813d28d1008e080802706620cbc196801b056e0fecaa7887d0bf2008c8ec815310f205ba02fc50b00be10048f2954e82030cbc07d832d0036553c080840107de4794a654101865e0cc407d911d065a1b9c38380270a5a07644d3855b0036553c11c8101056e21f443f920507120c24489890f12124d344864101865a1e4c196885712923b845bf40fb865e0cb400d8a9e804f006c196832f153e009a06dc35b25b1026e0bd86672455009e01394cb07964812013c32d0036054c1e5802707de47843fd8a32804f0f2c197802702a60f2400d850b017a085404d852f07de0fcc1eb807106620cbc196835b0a8603ec5228f0b09ea0b3c6f18319242e1ab4556409b87920f2c29f832f065a006c383850b039e431c16b96c501a60f5c04d854327061eda04dc50b0a5a156200dc0db065e0cc409d911d01b61b9c1978331003604ec0bc850b0d1a1a4c043802f0a5a0f5c1f5815312b604f40ad8e5d01364cfc373868d0d26397416584e1065a13d43db90c723f604020bcc1790d26021ca31417981120caa09dc04d003704ec027801a82ef1a3c4da8692803704ec20180db065a05dc00d80a107c2013c3528a8d115504ee06d8331065e0cb4373813b036647bc01783ef07d64474346869302a60a7c0bc81810d4a344c52282cd0312074c10683c9092e45c41ad8d3902f6199c55d8ac71d1d0626198832d02b63d7a0c0c0db065e0cc409d91ef005e0cb41f7817682f3490c766807082ef0c643c9413b81b61b9cb1f80db065e0cc415b824e81b7054c09d912902b215d490885d50bc6036c09d91f324221c1c28591ef1ff2100c02d85d50bc609bc336817b063205a416d80a10f2505a618c88970d5a13d47128d551ca637647478279078a26040b48dfc827748442f085d50bc647cc383850b02b204ec1e383c110ee09bc1b1413b8a16481409c8ff9027648142a48c75076a04f20b8c9c50bee11820b7c891121d05b62b2842a82d70ffc1f694cb084e19942e9810b0a29058e9c0899282c314c4737415fa1ae42bc9bf852e820b423c1c040ab8d6e0c1a004c0ab020a2f64004815f02c602bc1c78e9f048a1574447816102d604bc478416b815600240828bd902be058c057838f1d3e0e2495c81610426157444784f907da2b3a0b1c01d071e) (ReplayFast.packedGroup 6 0x24b44928d9f0ac2352a03bc66500020ffc1f685d302163ce201fc5d30cca0004a99800f00a63a140858015007e11da029c0ed0003011400a86650ba61c142fe833f0842109c31580011a22014c042962d221e0fec2288065025a2b3ca728fdb1d1e352403b94d31cce03942ca859b05ce487c74b8ffb1bd90216229866508ae005431583fb084e109474a808512664b2a042c2f50d79005602a86650ba61c143188c6d03e609ac04284210ba6199431883f72c5a44940328015016e354a042c42107ee4e442e986650c620ffc36f80da80ab01543d580ca80ab03642e98a9b0cca042ca998e8501c63a54076803f8cca003c6a484651d1e00fc74584db0b2500fe07284bd0cca001402a84370bfa572c1e887bf1f3a1f3c3a0808d065a1f1437c8357010a399c740803f1bd902361fd86650ba61c145b2811711e248fc04185871b3e11f473c808d01bd03b633285d32a6609ac08587052c5a01941f680da81c719942e99533000a09ac0858705001258b41f683ff01b7005408b88f081b3199400280cb0d2e1c1431580d9001258b41fd87c506c60e5c4b18c128197174c33283f70e0a31b40f980cb01b3114c74a40cb801258b489283ff0f8a2b646a940bd8b0601342c240b1a52a1adc53a84d52d123c82056d133150a043c88e40ab9b2e30fa052cfbf0b19026ea418a76811f0e246134087810e09f41448e56810f0a0473b408187be0f9c31c4069aa96226c07a80f70626059c03481731bf2367c6e7808115e6439c3a28773016102067368d9f05720b149078fdb1c3901f6381925680f71adc82f83050c4a1e62033c933000239b41708e6d1a92038c18b8fe700cd01e61528c0e80e302ec3b440459286251c0228079128e1bbc47589470dde1bd447e8389128e1bc449e86ef0de6011442b871100f601f4040832d02a601c443d89550ad63e2c4934081928e1bbc488407d928e1bbc02d891080f7251c47f805b001101e68fb88a080e322cc4b2823f011d011642d8831008a01e44a3895112be022c038407990b61f6447288bd010201ec1c8888d003a12ac48e4071872a242a022c09b128e027449c80a510b602ac42c8ed30fb201e403e8697008a2f0446188eb0246231c4e78b0f2c5e233c567808707da232a022c07d00e2029442d80ab0712011405a92f912810116445888100f2011203fc2a5139e018203ec0a510b602ac3d680ad00f901c64a3885b0156218441685c70baa174c47a8355127a01c437f88a680fb01f403f8bc1118623ac6c98375118d02b61c489411b2602d2055c831010201fc33f894a814b216c052883100fe020433f88c1071e23aa052c0a528aa22ea052c8b9071e251c04e885b11be230c44a85d5100e1e544a3807d01020514052869704721a340578a73091a234c88188d48137216c418809b220a02f404d8021071202b44a3409b90b602ac04d8021008602f602d89408137201c4a3807900fa020403f8489013624f44758389071e2444460832d22960ea41508b65146a249c1c891031126492449a40ab91be0e24483805b129e026c4aa40a580f601fc164409b928e020403f93250149023e8fc91212209021e040807b095101c634e869912c901be78f806d854a283a031c2b9071e036202fc0870112032c066964480930124127403d80be1c0c036803d03a6480c03185d310ca0f2c44281150155018e036803d03a6083400581d7014e3d1c02695bd02b9017e7a3804d06ce01b401e81d7014e002c7a3850b0a5e3d7403781d3009a017c27a866f2a5e0f2c13889331576151c50c405f807a142c005806d03ae029c85483d700be3d1c2978f5d00de13d491d809a80bf142c01e800b00da3d740eb80a7020e4aac7a3852f00de074c02683c909ea017c309866f131631c202fc00b007a01b40eb80a709ea074c1e483cb0a163d7408392ab1e8e14bc037804d059e1a4c3478be3060617e402f403d9e8e013401e836700e100f602680bd00da3d74031813301e6220c381803d295a3bf45cb4071811e018c026800b1e8e01b47ae80710a5a02f409980f32556036c026852d017a018c4418349048a262a06dcb690c82264c33391da811f018c026800b1e8e14b405e8133013a036c0b1800b009a1c0c8f9803d011e0cdc119867881b7013429680bd1106100456d8348807b0134285870323e600f419b4063817a14b40058f4700da3d74038804d00c60fbca5683f307ae1c0c5b4866709ea20f2031c04d0a5a02f4441806d1ee6142c0998f5d1e8e002c01780db10ce31d48e09151011e35bc9c8952f015e0b5409586ad06ce0f047448e631cfe0dac03140db8e0601b47ae8133009a02f4441802f001640b45ba908920c902f6296806d1eba3d1c02680bd2096506a05ec50b1e8e04cc1eb94910dc649e2055c04d0a161c0c442833704524402038c18500e203b40ea406f831e01c407681d880db3d1c026951480bf2864279403d9e1e178c9834023a0f60b52005c04d00462c341fe8023009a002c04e803d28d204f4087810d00be449c3c9403d807a142c2ba852f02660ff41f583f500be01240368c1480bf0134005809d07f6008c46486b706ce187201ec50b0aea14bc1fd802307ea01348f890e1017a017c01e8321064655746898f930155017e87090db1da25574037400b87fa0fac011857507ea0134285800b00be)))) (q (q (ReplayFast.packedGroup 6 0x167c2ab8ab080c30fb43c7402b801e0034015806100d7124c27085a080c3175403283ed28364a5477c887509f60f34035821300c21d1a035c3fb271a15fc2a19140805700d4007800d005500d6887962d0dc21ba428d859b0c6a534a015d10f0baa0e9c94a83ed00ca58b415584930d122ac4aef86bf1df231bc3718ab3019e04041e690fb035a084c456400f801e4d9cabb910f0baa4aac06080b1252a1d4450c400f801a01ac00785d500ca4474155400f801a01ac05d910f21f6003c2499350801f003479585d5005245e4035800f0b324aac27a802b006a349435f8061019e00f4718402b8baa4aac06094590199004eb16807b03f63d9c4b080d4801f449443a9078801b1754032910f2c5a12344f48257044e02dc95d912280031754032962d011e0004009952f016e003c1f880b3091a27a412b800d224626e408c812b00fa42ca007c013015658b42ea80652a5e02dc887800f00563cac08680ad0b3a167c2498f19156102b683a92ef0a2a00f4056410d802658b42ea80652a5e02dc887800f005626e4095863300fa1acc088962d0baa0194009952f016e443c00780bb8226167a007c0b7018200bc88e87f907ae02eca99800f244902eeafb8429216502ae3ea80ba802717540328a2d00d6004c1f984e30256534c6fb951f218213d406080cd0156198c3308d0081572bac32e810c80271754887806b1d7a1f4c89290790b3a168c95386b31eaa0df4381845e800300041f685d507f6023c032910f2c5a04ac2e280ab084a114c22884570026089c05b802f0232362c8ab916308be46744998aeb25961b1201cc9330071046634490c10232168a009c08f000204ac055845708a610942e283ed07ee0fecabb86b50c4e023c00985d500ca443cb16812d0dd2146c31a9327094a281c10892d2825b1baca0988a88257050c47c40abac5a0fdc000910f0d0618bc43486330d661ad4095812d02623c941e0968501560524240413180020fdc88786830c5e21a431986b3025604b409883c301ea413461f849682630f3412f91570b3d04b623b930923aa4b4a095c001221e1a0c0958a930b3d04ae000862f221e1a0c43486330d6604460fc85c281cf030407984f520ce4a4a04dc647018100561d187830029023e04d80e719c20444095808b011d04ae04d8ce101ce027442b8ce30dde4ef46724111976e026e096809b19c2039c671811102622b7c045812a82630274029885b103e215c8fc87ed0c3d04b60108ce101ce338c37790a281cf33640968b4f19b204b41c780e6825b00841c48111003a32346708ce3025a0d547e088591da621843958cdf022200740578247048a1bbc4988cdd002244fc811839709fe0302096c11125f20142095ca8907122aa2091cfc110b23b4c430872b0dde44fc09f90871e760e841cf804482431ad4347411b841a4da208bc22721f6254a08ad62d230e101c6bc4111820e294a07dc5e300520ab419980fb04ae4e12087c6ef0e1a216c3f78021003e3d6c28289bb0722295410984352291043654a838f07120e445408ab525f227aa085cbd919dd040614f951d05ad01fe02f92f900fd032e02f807e8127024c01040c18a72008489780cb18ca0e2405a808b0181032e065810b14723194065810b144e040404e914b0522014c42d88310f22318a065cc6502020274029885b103e0d545c98c7b019647e2085cc6502020274029885b103e0d543d18c650dde040404e805317820e241c78c11167e588c1968c57083e314c01e8153189e3d6c4d2410198c20404897410787220082080c05118ce31940808c5d18c600740578247048a08e455d81b706aa3f0497a869b0c16216c4308309062a2c8499a87a1100e20c43959205072e169c84393331d8e12fc5c8803d189a008448a8c4b18be3154a338ee521f20c9c92c833c8203276c59540cb847e2aea02bc5d500ae19bc06540fb86663daa07bc567003d00e60a08aeb1302048453e403599ee1ab427a866f006a00e2079d06700f903360348a18806b00d430085ff1c99032606480cd0b8503b61c88c6a81cb338c67f8cf90076327a071c0531d55037e4f88b7281b30fcc50a408582aa008203bc0df0ba60cb4848808500ee118200ac0eb097e0052001c0870005032e0328fda817f02fc2e98705065a1bac06c80cb2122036e06f8a34819702fc38280ca81b31c1405f80850197020c08840858e0a174c03b80bf21220cb406f8ad90196021401080db01b1037e12285a881b715f400e80db0722293206dc5bb003a129406d80df1d26376c1b2891a81b7007406d80df8722058206dc6f3065a1bac02988591da61c641cb8381023648fa06cc705017e0cb403b80852171032e004805b017f008404280938712024a046c40102ed021600080210086020e1b282b080ab289459d405390ae1c447e080531826055c42b8fc10de6014c497871100122ec41c78b4d00aa42641c8853514a1015602988571f820ec4388405380aa013442b8fc100a501de12381a880ab054c42b87111f82051a029c06316b90116022882e807f011405f4019808a3e7a00ac0450ea50016022801880031c146b883ed000221f41ff94cb16ca215c08b8acf02220e2a000cd7100a619942e980012a660014742801500aa0fdc21b85fd001e352401f84d507f609949828e8b2b961f1c39e80770106) (q (ReplayFast.packedGroup 6 0x2a74577835502462ba200bc09d10ae014c42d881f13be0c640318059004a030404e805310b61fbc42b85e701ee01d40389623011e25ec00b407582a615f433880e080c7018c02c809d212201d4010805310b6207c42b87a311ae555c11c937320360a8401ac3ef006901d6045805981260096012808b00b100960128021013a014c42d881f10ae1e8c46b937280b34c6c012c05900c64dec03183f500420274029885b0712016442b811d025e17ac11c823f1f1247bc81883c1154a0cb4012405987ea008404e805310b6215c031807500a2016408e85eb04723e2404a83cb16e902560d194aa80b30fd46d780a72292075c1e5819f0346029c47b810900b101d61fa80718042027442b806300e2049c48d83891046264404580b480e3008404e805310b6215c2f5823f2629018e04e805310b23b4c42d8831103e215c19f806300ea02542e591f9274e1bbc34d946f0f2244fca4385a703ce088c23c87210a0216240384095813a215c029885b103e17c404e8241011b016c028407580c60274029885b103e215c11e91f916c6016c1ca8b3680e31674047406ba50e0392034c1a7223e5234030804b1ee60aec7a74061834e0a941c194990d2a423a020c0a7011e046c0d3804b1ee62dd406a83c3090a404a01ac403142900a6848832d01b62d92012c0a702360dfc4f9816d00b1004e274897b1e5e4ff45838d72801f148c36d400180ba000403a800f00ba00040208033004a58b476280c100d6004c0c381910a5d009602e800100660d540bf80138bf201a2007c05d00020104007803301820094014802d0bb2089c114824500d601cc06280c3018e03e400980350a1a42f42008f19093244548698577017644a40c380cc806b06bc96083870e8d004e02e8227006617640169577011a000402e8041006601cc07c80c7018201ac11485d9005a143485e8f19006a004c06640359b7619ba000c0c100d602ac000800f00420e4452d805d06ce13d401980c107224b1404a4001806610040078001006a01842ad909f0011018601a800f006601742fc800106aa13d403081831d650186060802107224b1452d4035801e00cc02e85f900020d5427a80c1019a35247479391088e3a542bb92ef222a00ac74b40018066017405b8001001e4c6a000d62d0bf20fcc2fb941300e23f6c79481772aee0dfc01a8587077a000403040bba3da0924337822928d902de2038032805703b4737400f806603d41f980b72c5a017406084070bf202ec60a800f032200aa007c03300ba02ac05b80f5080e02ec08085f909ea0304007806b01f9003e2fc812b001d04064f193b881fb58b41f98c1503063a3c4998ac6817700cc02e840701ea0fcc05580b70baa00a4113822902ee4adc7a380ba81eb00cc05b80ab00ba030407a84f50bf203f4113822900ea0d9ca699577143244ec6be90c081fb101c12440f5806602dcb16805d048a00f42c18348816f01740198355016e00f400480f506ce160c2fc8e9481eb00cc02e80b7007a09142038213026e47641f99069159e49348aa80bb84c21c2205bc021123203041aa80ab0dae1bd41c4870d071e2184395842b00aa2cb48118b3481571004019405d815600cc057805d003a1aba056c0ad157902ae055808f006629cc70b80c1003e02b62b387cb12f502ae01985d514e6443c057805d003a385c0608235091a095c17f823301561404289940b0e1a216c55e87ef141102ae9338dbb0c85017601980c101564c6c70b85d514e602bc1f881a92c5a273c07d898712ce159c2938fc102ca216c81487ef00b902ae01980af080200cc05780c1003e159c70b8b15080a02ac388885b0fde3f4404796391e5a148428081070066174c52687031e024c6a055c0331c2e19bc60085fb0b8e02ac5e0870d10c2216441687a7072229ac5108a6d13ce299c37f8f410e264d8a055cc010066385c3868819006619bc3cf82710bf61b9c2e38c011c2e0304386885b106202ac07b80b1016e0c2416d82d5015a0a4470095ef15f902de40489ac81632bac5e1839110ba288a056c3131f6102ae70b8c010e1a2164769885b106201fe02a874713fe454c4c2407d811e3f4400f405d92e63f4404740338066008404e8580806700cc04e89688067027467880c1013a00cc18c807d06ce4e0403a8409007a2b942c1805d137501f601983190426284c8da840c80f725ec0474033818206dc15c80a700fa059c1099635229203dc03d86530ce205d46a48d9f1bf200cc43690d080fb02749c086530ce242842c2803d0b0501ee0c386530ce201a2035c6630cba2baa01cc0c1002600ae015865d00d100ae0608aeb0cc601a2009c17f06cd003e7778274801b023c00085d500561a3c887800f07da089c032801316ee4674006868d09260fecb1683cd23aa01ac2cc81ef261a548c13a807b233603547b9803880f7443c2ea868f00ca2ada035c5d50d1a124c347910f07da089c0328b77233a0f348ea962d016e458c07e8a2b00d62584124406b8baa1a3c887919d07f631f401cc21701ea00e2009d62d001e443c2ea802b0d1e089c47880650d1a124c17e807b2336004c0899162802707ec035801280f7443c2ea802b0d1e019403f8fda80d7461c2e14061ac4e0aaa015c02b0baa417cb13806b006a0aaa015c00f07da1754887802b2d5e137c289889d00c2) (ReplayFast.packedGroup 6 0x49ac6784003800a000c00780b30bb658fc00880c301d20142008c0050006003c00882a500a1004600280110bb658fc059809f01a900462ed963f018a033c14f85ec801f0004006c01728b5000e001800113d9000e00285db240e465c4b8805080030014b168001017e05ac8c385db0006443c03282b7001a0fc40b889b904d242aa006c70501ce42e41a580f28007000c2fc80ae8007001400080bf000608b4b168a6e80070014b168001017e05ac06080030e0a215c02d86d1015a023a004cf611629000e1f781148003000c0608001000a04ac2ed800900ca003427a80f30afa00e407f400d800a009400180c10cc6000407b871110b61fbc009800d017201f2006c0052c5a273c00e931a801317e40094003800a0fec009803f0cca0fdcb168009090258bc52b80052c5a1994004848107ee58bc1fd8013007e502c095870f10b61fbc00680030d2e55dc31982cb084a114487b86c48007001400983fb007e58b4332800909020fdcb17940b0e1e216c3f78003001b2f0c1c48255183d000e0028013007e502c38788610e56199409580250cbe1b34184800d06ce003c0bf8002801f060c1b3400d9d2a11b44994009800a0fec009803f2816176c332806507da0fdc21b812b004a3f6c124957702ee0aa434b800f0e1e21843c3872b0022197c4e680090afe11b40b381830d9a0c240334009847200143398025001a0d9c0b38e571cd23b5c3c6873700120c244f18325051e369406b95c88013000ca9f8187203a0022008d40b0e1e216c3f78bc3168a0e3c5a5400d8b0e0034002400f9d92273474f40099cee395c6d28e691bfe41c46ee4005802a0014004807700a100160288015000a003c53980092736424421581a300e9003e0048005002a003c028914b273606ac53991f1009e089c1f9802e801f003c004805310b620c40028015080201aa007c08f00120014028800f0036025a007c009000a0054196914b022e29ca004c005002a0fec0004005802a0d5402c80050032004c11c802107120e4405a801f0012302452d8bfb0e1a216c3d087ef26ea047409280551381002600f8021071202d41c88025002a016400280190022004c11c835500560074007800928161c4436d885b023a1fbc034400f800a009400a80590032004401083890722007c015801d016a004c122823906aa27bc06080f70e22216c3f7800f023a01a2015c0b500260d5450f8a5f1d621a6c42d886116424cd43f7872b072e421c01580c1258a01ec1f88ad28057004c65e83ed15a600aa02ac21324b6025404740139ae20172008c05517820e24009801080ab002465e936080272f041c88355180a1c3442d87ef0fb217f402a80c100ba08e400f86db023a01fc009807080ff29ac00e806980d21482038cc99003a296202acbc107220d54602870d10b61fbc00f83f70cca32f40458f2d011e293c495863c80332d5c02a80190856009448c810700e1006600c8b3a807f27bc11285c48033246400a801106aa1a6c012944f00b20e248fe8b0a800b001400a802107120042002c07f002a021400e80af048e08e41aa80e310b61e8400f8059004a00fc5e0800526ea2fe2002c059003e005403f8085003a02bc11c8025048e00fc67d8059003e005403f835501c6021400e80af04720094123803f178233cc600833910b6047403488510ba2173c08f812910c21cac64c8bf919fe24fc10193fb012200141d0839f01d6139c00c403f86aa038c430882d007e0232034c5010a0a023cb1c925b042601a2046ccf51d6a292c5fd403f81c6216476988610e56216c40387a10042202436686cb062a0c3401f860b25be2ffa01fc1b706d2300449d8cf9192e2fdca03913f09ce4dd42d381e7023e3b1c01f808f1f0e066487c408586aa038c430882d00b2009441580b1010a182c96f80de80ff0164012842b180226144ff8a010126182c9904059802a02a403b8059003d01de19685d3017e01dc90380ee80b302a48a5832d26f2027400a80ab00fe0c6402c85f5080a445a03fc291069e014c42c8ed310b620c411c822700fe091c0468159236502361aa810302821adc004857f001e377c5d8808d141902ae8a591c707520054012836502a6094c004805917b60f340be8f072a05016602c831881534c6c04ec01500a2014c42d88310856588c196914b27364de400e8077011e0a840d180af048e46cc0358097865a014c42c8ed310b620c420f8ccd1632333a04ac97b01160302049c699139902361c885e8811732f40048fd080ef00a403b407587e62b3a038c9fb289e296200ac01500c7005c4b4401586aa009400b80630dde3f0443088590e563b4c038833f00ea0da4b11808f011624dc6769407027e421c89f85ab061a0052045c01719d501d60388021071202a2038c0171572005c675835500c63f0442c8ed300e2023c377801719da564489f85a7072e55c4b04407186aa018c7e088591da62184395885b10621bbc00b8ced2b2204fc843869b227e169c18484e5072e58248a6816d192a1a047854063802e33c2022c1a70089016652385fa804b00949b740458efa3ca2012c89f004a014c42c8ed310c21cac42b8aef0dde0164574806305722baca03913f027e421c0f382e30089018e0128021012e010a02cc08d004b008400b838915ca02d41c8838f14f22bac4f092f9113e))) (q (ReplayFast.packedGroup 6 0x25bc1c1808900c201b2007c011001e005c053924b240a005200bc00b0012000400b80070d36006c23d93f1290e0094419803d10421fc400f85ef2a6e0cec0104017801e0a94893805f07061b9c037400f802e004400580090002195400e800f0fda001a00ec0090016065403b80210022000400d801d007a01d4012831d0e021c5400389d90071007600d8655003e235c2f8804710e22074003880525ca012200cc04b1ee6003403c939b00c6019c9c89353101a136401685dd275e117a006c051001a019a00ac0a716ea075c9258213078604241c08335006a52aa007c2a5014e23dc1e0804e8013002402b807b00963dcc00680c9001e136403186e900aa014c1c08acf004e0f04243400f80f6015c0258f73001a0324082930d0dd20cd4199877f223a018a006c05900b6238a004d2f9000e007400485a701320034019801b08f6002c9db8039197a4244026400d803a4be4003800d08f6006a006c009013200f497c801d0b4e001c00d801f216a1f74a144009a5f2001c00e8009007a0034007801507f613d40198075003611ec754806b00d20064069802d04da020200cc4db00d50056004801d25f200e401886b707f60052007d14b0052471c041848a801b002401e86e3080e4de4006870902960362006c6e326f2101c07880d88013007497c8007001a1b8c3769379001e00640048cbd01e200bc00d86a3001611ec1cb802b014a1c62004c007007200c4004401982960112007c033000e01fc381803900621adc00a400d803a00ec5d1801d0076003c01c802322964e6c1968b65225617e4848832d003a00cc27a85d300424be4003886f0fe6028400c800d05b5008e00e803b006613d4007803925f2001c0db807d02ce084c0688267223a01c499f8d3d00e6006c23d80231c423aa46fd8d5103c200dc141902e80e342e483385f90c5d00ee0078039003a4be40038d7107da19941228069003611ec01d8eaf008a32f403a404587524244351403b9ae2461402281a32735003e2fe800f22964e6c1969091029617d48e3819f091650141e383c906ca46cc050899e802b13d401985fd0cde01c475b400fa5f217f40188007003a002600d803b001e00544148008807700ec00f40458cca174c43e91850d4601147b284b680ff006c017847b28521f5c40280750b19008e31d94290fbe21343678010803311ec1be8fff00d201fc6e9400d80460064006407f88f60cec710407d86ce2a442c28e8c80f7015c032800300ce02241f28f5d004d006618482910d3601ec3668845108620c4769867f229e11e42d38021003620c41488ee507220064032c05700c901ee31d8d3d0002195400b4077800208fc0104071813601c457540758056002a038c64f018101ae2c3849a80d3161c24e40678b3e023a032c5a1011d018e2d1808e80c3124c047405d891e023a02dc5b7011d01662dc808e80af069c04740558a32023a029c51b011d0146289808e809f50644f9403b8b9a1bdc01d847b0a0a20cc90c934f1ee101360b58cbc8093097480b85db072e4cc401c40478a0a505a022c33506dd00fe1c88018800300046774039800233da019c0010d5900c600088c8805f0004653402b80024f82012c00119a5008e0008ca08037000464e40198002297200bc00115d900560008b08802700045ad401180023402007c0011a2d00360008ca28017000468240098002302a003c00119f900160008c03180e1a6c6054003a94e023a000c051001200041fb8003000a00240008a9b000e4be4b1694a3055a43ec4784003800a00240008a9b000e4be4022400180120004005800d0cd2003c00191cd281e3be41258007000a009418c89c907ea4ad41e383c10796028c4ac8977026a2a82001c001000e002c0078669001a00240028025049627b402f8db3077a000a007d5b704e20c04a24400d800a0a9400381b700020094578866900be018407188610f0e184c00688f700620122006c239054a0ae4339830906420b44145828f0c7e0ee48038e668017016c0024009800a002402d80328013001c00080050baa4be400480570cde286cabb8065060a275a003c063004200149af80010196010a001c3f9000d0006000801728b6000400b80030066001447080512ae60a9434b800b001a0fd43ea809f0216382403c87310c51003600280512ae61ad400183191092000401288e10bb6284c4b88061054a55cc78f800d1d823c2c86e80470452275c00883bd0c2a24ca006c3230e4e5572005c00500a255cc34b82a50bb6097478f8001002e000c0198703084e002c0078e370c5e0cd4011863b06120c6443b8a1313c625c48968a6127fe18a2005c00500a20a94470800b014e23dc1e089f28017001402887d5011e176c0008017000600cc00580fb001a3cfc31d810f0c5100362ed95b7024209b2001c003065a000400b853b000a003405985db00061ba438288570002005c0098671002a01340a885bb1c123a5c1a583ef27f1005600b928b12d219c4198832f002a1dac12789b127ae3e2200ac857004a02f4aa58e951aae0d2c1e380868027176cb1f86e907d20fe44dc400d80060cbc00080dc80070004001800c801f1bac78f825d0022541a001c0050006176c38286eb0a02014c000800f00a2004612e82a52aa1003e42c8ed310b6201c00b808f1c12163423c90e30d2e) (q (ReplayFast.packedGroup 2 0x345f88015072e000c03280630b4e140437491cf070a0a4499b802106520012001c015072e003c02b804b1ee64e6c0088007001611e4044939126a63dc4847803900ba136400c80030dc21b9401392550c7100560088007001e015c005941907021ba40318067003211e42d393b7007100460078057054a) (ReplayFast.packedGroup 1 0x4200fc00180010085000e431838f0026000600780570002029c92592050081000600480010022001c2e5800f00ae002c025939b1ee6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41011 : (runProg 6 (evenMask 217) (s41011,get4 s41011 0) p41011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h64 h75 h84 h90 h96 h98 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s41011 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3729,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z780 u48 48),(R Z4934 u120 120),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u98 Z1755 98),(R Z5502 u127 127),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2620,Z7490,Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4067,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z980,(R (R Z5071 u84 84) u124 124),Z980,Z980⟩,⟨Z1895,(R (R Z5707 u124 124) u127 127),Z1895,Z1895⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7739 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z386,(R (R Z4393 u48 48) u112 112),Z386,Z386⟩,⟨(R u71 Z1172 71),(R (R Z5188 u84 84) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,(R (R (R (R Z5850 u48 48) u112 112) u120 120) u124 124),Z2083,Z2083⟩,(R u57 Z3034 57)⟩,⟨⟨(R u75 Z581 75),(R (R (R Z4761 u48 48) u84 84) u112 112),(R u75 Z581 75),(R u75 Z581 75)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5337 u90 90) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2292 u124 124),Z6930,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3778,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),Z4962,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1794,(R (R Z5552 u48 48) u112 112),Z1794,Z1794⟩,⟨Z2651,Z7552,Z2651,Z2651⟩⟩,⟨⟨Z290,(R (R (R Z4163 u48 48) u84 84) u112 112),Z290,Z290⟩,⟨Z1054,(R Z5103 u84 84),Z1054,Z1054⟩,⟨Z1924,(R (R Z5750 u120 120) u124 124),Z1924,Z1924⟩,⟨Z2834,Z7823,Z2834,Z2834⟩⟩,⟨⟨Z452,(R (R Z4563 u48 48) u112 112),Z452,Z452⟩,⟨(R u96 Z1210 96),(R (R Z5207 u90 90) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R (R Z2157 u34 34) u46 46) u58 58),Z6746,(R (R (R Z2157 u34 34) u46 46) u58 58),(R (R (R Z2157 u34 34) u46 46) u58 58)⟩,Z3321⟩,⟨⟨Z629,(R Z4824 u124 124),Z629,Z629⟩,⟨Z1572,(R Z5377 u90 90),Z1572,Z1572⟩,⟨(R (R Z2345 u110 110) u125 125),Z7007,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z882,(R (R Z5014 u48 48) u112 112),Z882,Z882⟩,⟨Z1827,(R Z5578 u120 120),Z1827,Z1827⟩,⟨Z2669,(R Z7593 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z318 71),(R Z4251 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,(R (R Z5135 u84 84) u120 120),Z1082,Z1082⟩,⟨(R u7 Z1987 7),(R Z5785 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2877 u127 127)⟩,⟨⟨(R Z489 u90 90),(R (R Z4659 u48 48) u112 112),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1352,(R (R Z5261 u48 48) u112 112),Z1352,Z1352⟩,⟨Z2220,(R Z6839 u28 28),Z2220,Z2220⟩,Z3373⟩,⟨⟨Z663,(R (R (R Z4886 u48 48) u112 112) u120 120),Z663,Z663⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R (R Z5399 u48 48) u90 90) u112 112),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7114,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3645⟩⟩,⟨⟨⟨Z163,Z3862,Z163,Z163⟩,⟨Z940,(R Z5044 u120 120),Z940,Z940⟩,⟨Z1853,(R (R Z5689 u48 48) u112 112),Z1853,Z1853⟩,⟨Z2685,(R Z7645 u28 28),Z2685,Z2685⟩⟩,⟨⟨(R u7 Z339 7),(R Z4296 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),(R (R Z5169 u84 84) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),(R (R (R Z5821 u48 48) u112 112) u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u75 (R Z543 u67 67) 75),(R Z4712 u120 120),(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R u75 Z1387 75),(R Z5301 u124 124),(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨Z2246,Z6887,Z2246,Z2246⟩,Z3441⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4914 u48 48) u84 84) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R (R Z5424 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),Z7172,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3737,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z784 u32 32) u48 48),(R Z4940 u90 90),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u98 Z1759 98),(R (R Z5507 u120 120) u127 127),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2632,Z7500,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4100,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z989,(R (R Z5080 u84 84) u90 90),Z989,Z989⟩,⟨Z1902,(R Z5716 u127 127),Z1902,Z1902⟩,⟨Z2761,(R Z7754 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u1 Z396 1),Z4408,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1182,(R (R (R Z5192 u84 84) u124 124) u127 127),Z1182,Z1182⟩,⟨(R u57 Z2099 57),(R Z5855 u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R Z3069 u124 124) u127 127)⟩,⟨⟨Z587,Z4774,Z587,Z587⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5355 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2306,Z6955,Z2306,Z2306⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R (R Z4972 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,(R Z5564 u124 124),Z1805,Z1805⟩,⟨Z2657,Z7563,Z2657,Z2657⟩⟩,⟨⟨Z294,(R Z4176 u84 84),Z294,Z294⟩,⟨Z1062,(R Z5107 u84 84),Z1062,Z1062⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5761 u48 48) u112 112),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2846,Z7834,Z2846,Z2846⟩⟩,⟨⟨Z460,(R (R Z4596 u48 48) u112 112),Z460,Z460⟩,⟨(R u57 Z1239 57),(R Z5221 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u98 Z2164 98),Z6802,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3333⟩,⟨⟨Z641,(R (R Z4852 u48 48) u112 112),Z641,Z641⟩,⟨(R u96 Z1580 96),(R (R Z5381 u90 90) u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2413,Z7062,Z2413,Z2413⟩,Z3575⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3829,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5019 u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1837,(R (R Z5585 u120 120) u127 127),Z1837,Z1837⟩,⟨Z2673,Z7601,Z2673,Z2673⟩⟩,⟨⟨(R u71 Z324 71),(R Z4260 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1099 u54 54),(R Z5143 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1995 7),(R Z5795 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2897⟩,⟨⟨(R u75 Z520 75),(R (R (R Z4668 u48 48) u112 112) u124 124),(R u75 Z520 75),(R u75 Z520 75)⟩,⟨(R (R Z1365 u11 11) u28 28),(R (R Z5278 u48 48) u112 112),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u75 Z2225 75),(R Z6846 u28 28),(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3380⟩,⟨⟨Z679,(R Z4897 u127 127),Z679,Z679⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5403 u90 90),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u57 Z2509 57),Z7126,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3656⟩⟩,⟨⟨⟨Z178,Z3868,Z178,Z178⟩,⟨Z958,(R Z5048 u120 120),Z958,Z958⟩,⟨(R u98 Z1857 98),Z5693,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z7683,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4308 u90 90) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5174 u48 48) u84 84) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2042,(R (R Z5838 u48 48) u112 112),Z2042,Z2042⟩,(R u121 Z2963 121)⟩,⟨⟨Z557,(R Z4735 u90 90),Z557,Z557⟩,⟨Z1447,(R Z5315 u90 90),Z1447,Z1447⟩,⟨Z2257,(R Z6891 u28 28),Z2257,Z2257⟩,Z3447⟩,⟨⟨(R u71 Z733 71),(R (R Z4918 u84 84) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1739 98),(R (R Z5457 u48 48) u112 112),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),(R Z7322 u28 28),(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3752,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z795,(R (R (R Z4945 u48 48) u90 90) u112 112),Z795,Z795⟩,⟨(R u98 Z1763 98),Z5528,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2642,Z7518,Z2642,Z2642⟩⟩,⟨⟨Z269,(R Z4116 u124 124),Z269,Z269⟩,⟨Z1023,(R (R Z5084 u84 84) u90 90),Z1023,Z1023⟩,⟨Z1909,(R Z5729 u120 120),Z1909,Z1909⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7762 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4419 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1195,(R Z5198 u90 90),Z1195,Z1195⟩,⟨(R u121 Z2119 121),(R (R Z5868 u124 124) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z592,(R Z4795 u90 90),Z592,Z592⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5361 u90 90) u124 124),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6978,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3524⟩⟩,⟨⟨⟨Z35,Z3803,Z35,Z35⟩,⟨(R u65 Z853 65),(R Z4976 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1815 u67 67),(R (R (R Z5569 u48 48) u112 112) u120 120),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2661,Z7576,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4184 u84 84) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1072,(R Z5111 u84 84),Z1072,Z1072⟩,⟨Z1954,(R (R Z5769 u48 48) u112 112),Z1954,Z1954⟩,⟨Z2851,Z7842,Z2851,Z2851⟩⟩,⟨⟨Z470,(R (R Z4624 u48 48) u112 112),Z470,Z470⟩,⟨(R u121 Z1277 121),(R (R Z5228 u48 48) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,(R Z6808 u28 28),Z2189,Z2189⟩,Z3341⟩,⟨⟨Z649,(R Z4865 u120 120),Z649,Z649⟩,⟨(R u96 Z1585 96),(R (R Z5389 u90 90) u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2425 u48 48),Z7076,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z915 u90 90),(R Z5028 u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u98 Z1845 98),(R Z5669 u120 120),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2677,Z7622,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z331 71),(R Z4272 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,(R (R (R Z5150 u48 48) u84 84) u112 112),Z1114,Z1114⟩,⟨(R u71 Z2010 71),(R (R (R Z5799 u48 48) u112 112) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u75 Z526 75),(R Z4683 u120 120),(R u75 Z526 75),(R u75 Z526 75)⟩,⟨(R u75 Z1373 75),(R Z5290 u124 124),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2232,Z6869,Z2232,Z2232⟩,Z3386⟩,⟨⟨(R Z699 u94 94),(R (R Z4903 u124 124) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1672 1),(R Z5408 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),(R Z7136 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3665⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3882,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5057 u84 84) u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1861,Z5698,Z1861,Z1861⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),Z7721,(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z363 71),Z4348,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),(R Z5178 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2057,(R (R (R Z5842 u48 48) u112 112) u127 127),Z2057,Z2057⟩,(R u57 Z3020 57)⟩,⟨⟨(R u75 Z573 75),Z4746,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1458,(R (R Z5324 u90 90) u120 120),Z1458,Z1458⟩,⟨(R Z2267 u48 48),Z6896,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3471⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z4923,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u98 Z1744 98),(R Z5479 u124 124),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),Z7409,(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3757,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z806 u112 112),(R (R Z4949 u90 90) u120 120),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1788,Z5538,Z1788,Z1788⟩,⟨Z2646,(R Z7526 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z286,(R Z4136 u84 84),Z286,Z286⟩,⟨Z1049,(R Z5092 u84 84),Z1049,Z1049⟩,⟨Z1920,(R (R Z5734 u48 48) u112 112),Z1920,Z1920⟩,⟨Z2826,(R Z7768 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4488 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1205,(R Z5203 u90 90),Z1205,Z1205⟩,⟨(R u121 Z2126 121),Z6713,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z620,(R (R Z4806 u48 48) u112 112),Z620,Z620⟩,⟨Z1566,(R (R (R Z5366 u48 48) u90 90) u112 112),Z1566,Z1566⟩,⟨Z2336,(R Z6994 u28 28),Z2336,Z2336⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3821,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,Z4997,Z864,Z864⟩,⟨Z1823,Z5573,Z1823,Z1823⟩,⟨Z2665,(R Z7588 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4227 u48 48) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,(R Z5128 u84 84),Z1076,Z1076⟩,⟨Z1977,(R (R (R Z5773 u48 48) u112 112) u127 127),Z1977,Z1977⟩,⟨(R (R Z2873 u120 120) u127 127),Z7851,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z481,(R (R Z4651 u48 48) u112 112),Z481,Z481⟩,⟨(R u30 Z1294 30),(R Z5233 u124 124),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2210,(R Z6829 u28 28),Z2210,Z2210⟩,Z3355⟩,⟨⟨Z653,(R (R Z4876 u48 48) u112 112),Z653,Z653⟩,⟨(R u96 Z1637 96),(R (R Z5395 u90 90) u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2440,Z7093,Z2440,Z2440⟩,Z3613⟩⟩,⟨⟨⟨Z153,Z3858,Z153,Z153⟩,⟨Z924,(R (R Z5038 u48 48) u112 112),Z924,Z924⟩,⟨Z1849,(R Z5684 u120 120),Z1849,Z1849⟩,⟨Z2681,Z7630,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4285 u48 48) u90 90) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5158 u48 48) u84 84) u112 112),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2018 71),(R (R Z5817 u48 48) u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u75 Z535 75),(R Z4700 u120 120),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u75 Z1379 75),(R (R (R Z5295 u48 48) u112 112) u120 120),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2236,Z6880,Z2236,Z2236⟩,Z3413⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4907 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5413 u90 90) u124 124),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u121 Z2542 121),Z7165,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3672⟩⟩,⟨⟨⟨Z194,(R (R Z4024 u48 48) u112 112),Z194,Z194⟩,⟨Z973,(R (R (R Z5066 u48 48) u84 84) u112 112),Z973,Z973⟩,⟨Z1871,(R Z5702 u120 120),Z1871,Z1871⟩,⟨Z2738,Z7729,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z367 71),(R Z4360 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1165 71),(R (R Z5184 u84 84) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2079 u120 120),(R (R (R Z5846 u48 48) u112 112) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u75 Z577 75),(R Z4750 u127 127),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1485,(R (R (R Z5333 u48 48) u90 90) u112 112),Z1485,Z1485⟩,⟨Z2277,Z6900,Z2277,Z2277⟩,Z3491⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z4929,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u98 Z1751 98),(R (R Z5490 u48 48) u112 112),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u98 Z2602 98),(R Z7451 u28 28),(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3732,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z781 u32 32) u48 48),(R Z4935 u124 124),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨(R u98 Z1756 98),(R Z5504 u124 124),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2623,(R Z7491 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4068,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z982,(R (R Z5072 u84 84) u127 127),Z982,Z982⟩,⟨Z1897,(R (R Z5710 u48 48) u112 112),Z1897,Z1897⟩,⟨(R Z2745 u61 61),(R Z7749 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z387,(R (R Z4395 u48 48) u112 112),Z387,Z387⟩,⟨(R u71 Z1174 71),(R (R Z5189 u84 84) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),(R (R (R (R Z5851 u48 48) u112 112) u120 120) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u75 Z582 75),(R Z4764 u84 84),(R u75 Z582 75),(R u75 Z582 75)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5338 u90 90) u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6936 u28 28),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3780,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z828 1),(R Z4963 u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1796,(R Z5556 u120 120),Z1796,Z1796⟩,⟨Z2652,Z7556,Z2652,Z2652⟩⟩,⟨⟨Z291,(R Z4168 u84 84),Z291,Z291⟩,⟨Z1056,(R Z5104 u84 84),Z1056,Z1056⟩,⟨Z1928,(R (R Z5752 u124 124) u127 127),Z1928,Z1928⟩,⟨Z2836,Z7825,Z2836,Z2836⟩⟩,⟨⟨Z453,(R (R Z4564 u48 48) u112 112),Z453,Z453⟩,⟨(R u96 Z1222 96),Z5208,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6793,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3322⟩,⟨⟨Z631,Z4841,Z631,Z631⟩,⟨(R Z1574 u32 32),(R Z5378 u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7029,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3568⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3826,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z887,Z5016,Z887,Z887⟩,⟨Z1828,(R Z5580 u127 127),Z1828,Z1828⟩,⟨Z2670,(R Z7594 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z320 71),(R Z4255 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u30 Z1084 30),(R (R Z5136 u84 84) u124 124),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u7 Z1990 7),(R (R Z5787 u120 120) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2884⟩,⟨⟨(R Z490 u90 90),(R (R (R Z4663 u48 48) u112 112) u120 120),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1359,(R (R Z5270 u48 48) u112 112),Z1359,Z1359⟩,⟨(R u75 Z2222 75),(R Z6841 u28 28),(R u75 Z2222 75),(R u75 Z2222 75)⟩,Z3375⟩,⟨⟨(R u30 Z664 30),(R (R (R Z4887 u48 48) u112 112) u124 124),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R (R (R Z5400 u48 48) u90 90) u112 112) u120 120),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R (R Z2452 u112 112) u127 127),Z7116,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3647⟩⟩,⟨⟨⟨Z164,Z3863,Z164,Z164⟩,⟨Z942,(R Z5045 u124 124),Z942,Z942⟩,⟨Z1854,(R (R (R Z5690 u48 48) u112 112) u120 120),Z1854,Z1854⟩,⟨Z2686,(R Z7647 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R u7 Z340 7),(R Z4300 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),(R (R Z5170 u84 84) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2024,(R (R (R Z5822 u48 48) u112 112) u127 127),Z2024,Z2024⟩,(R u121 Z2957 121)⟩,⟨⟨(R u75 (R Z544 u67 67) 75),(R Z4716 u124 124),(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨Z1389,(R Z5307 u120 120),Z1389,Z1389⟩,⟨Z2250,Z6888,Z2250,Z2250⟩,Z3443⟩,⟨⟨(R u7 Z719 7),(R Z4915 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R (R Z5447 u48 48) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2551 121),(R Z7297 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3738,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z785,(R Z4942 u90 90),Z785,Z785⟩,⟨(R u98 Z1760 98),(R (R Z5508 u124 124) u127 127),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2634,Z7508,Z2634,Z2634⟩⟩,⟨⟨Z247,Z4107,Z247,Z247⟩,⟨(R Z992 u28 28),(R (R (R (R Z5081 u48 48) u84 84) u90 90) u112 112),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1903,(R (R Z5718 u48 48) u112 112),Z1903,Z1903⟩,⟨Z2764,(R Z7757 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4411 u120 120),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1183,(R Z5193 u90 90),Z1183,Z1183⟩,⟨(R u121 Z2112 121),(R (R Z5860 u120 120) u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z588,(R (R Z4777 u48 48) u112 112),Z588,Z588⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R (R Z5356 u48 48) u90 90) u112 112),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2310,Z6957,Z2310,Z2310⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),Z4973,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1808,(R (R Z5566 u48 48) u112 112),Z1808,Z1808⟩,⟨Z2658,Z7564,Z2658,Z2658⟩⟩,⟨⟨Z295,(R (R Z4177 u84 84) u120 120),Z295,Z295⟩,⟨Z1064,(R (R (R Z5108 u48 48) u84 84) u112 112),Z1064,Z1064⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z5763,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨Z2848,Z7835,Z2848,Z2848⟩⟩,⟨⟨Z461,Z4608,Z461,Z461⟩,⟨(R u57 Z1248 57),Z5223,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u98 Z2171 98),Z6804,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3335⟩,⟨⟨Z644,(R (R Z4861 u48 48) u112 112),Z644,Z644⟩,⟨(R u96 Z1581 96),(R (R (R Z5383 u48 48) u90 90) u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2417,Z7064,Z2417,Z2417⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5020 u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1838,(R (R Z5656 u48 48) u112 112),Z1838,Z1838⟩,⟨Z2674,Z7612,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z325 71),(R Z4267 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1103,(R Z5144 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1996 7),(R (R Z5796 u48 48) u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u75 Z522 75),(R (R (R Z4671 u48 48) u112 112) u127 127),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1369,(R Z5282 u120 120),Z1369,Z1369⟩,⟨Z2226,Z6864,Z2226,Z2226⟩,Z3382⟩,⟨⟨Z680,(R Z4900 u127 127),Z680,Z680⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5405 u90 90) u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u57 Z2512 57),(R Z7132 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3658⟩⟩,⟨⟨⟨Z182,Z3875,Z182,Z182⟩,⟨Z961,(R Z5051 u120 120),Z961,Z961⟩,⟨(R u98 Z1858 98),(R Z5695 u120 120),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7693 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4311 u90 90) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5175 u48 48) u84 84) u112 112) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2052 u48 48),(R (R Z5839 u48 48) u112 112),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z559,Z4739,Z559,Z559⟩,⟨(R u30 Z1449 30),(R (R (R Z5320 u48 48) u90 90) u112 112),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2258,Z6892,Z2258,Z2258⟩,Z3449⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R Z4919 u84 84) u124 124),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u98 Z1740 98),(R (R Z5466 u48 48) u112 112),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7358 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3753,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z796 96),(R Z4946 u90 90),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u98 Z1764 98),(R Z5529 u120 120),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2643,Z7520,Z2643,Z2643⟩⟩,⟨⟨Z270,(R Z4119 u127 127),Z270,Z270⟩,⟨Z1044,(R (R (R Z5085 u84 84) u90 90) u120 120),Z1044,Z1044⟩,⟨Z1911,(R Z5731 u127 127),Z1911,Z1911⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7763 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4420 u127 127),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1198,(R Z5199 u90 90),Z1198,Z1198⟩,⟨(R u121 Z2121 121),(R (R Z5869 u120 120) u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3231⟩,⟨⟨Z598,(R (R Z4796 u90 90) u120 120),Z598,Z598⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5362 u90 90) u127 127),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6980,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3805,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),(R Z4977 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1816 u67 67),(R (R (R Z5570 u48 48) u112 112) u124 124),(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2662,(R Z7578 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4187 u84 84) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1073,(R (R Z5112 u84 84) u120 120),Z1073,Z1073⟩,⟨(R u98 Z1957 98),(R (R Z5770 u48 48) u112 112),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2863,Z7844,Z2863,Z2863⟩⟩,⟨⟨Z473,(R Z4640 u120 120),Z473,Z473⟩,⟨(R u121 Z1279 121),Z5230,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,Z6814,Z2194,Z2194⟩,Z3351⟩,⟨⟨Z650,(R Z4866 u124 124),Z650,Z650⟩,⟨Z1590,(R (R (R Z5390 u48 48) u90 90) u112 112),Z1590,Z1590⟩,⟨(R Z2426 u48 48),Z7078,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3837,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5029 u48 48) u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u98 Z1846 98),(R (R Z5673 u48 48) u112 112),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2678,Z7625,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z332 71),(R Z4275 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1123 u94 94),(R (R Z5154 u84 84) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2012 71),(R (R (R Z5800 u48 48) u112 112) u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u75 Z529 75),(R Z4684 u120 120),(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R u75 Z1375 75),(R (R Z5292 u48 48) u112 112),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u75 Z2233 75),Z6874,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3388⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4904 u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u1 Z1674 1),(R (R Z5409 u90 90) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2535 121),Z7158,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3666⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3883,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5059 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1863,(R Z5699 u120 120),Z1863,Z1863⟩,⟨Z2719,Z7723,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z364 71),Z4352,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),(R (R Z5180 u84 84) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2069,(R (R Z5843 u48 48) u112 112),Z2069,Z2069⟩,(R u57 Z3021 57)⟩,⟨⟨(R u75 Z574 75),Z4747,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1461,(R (R Z5326 u90 90) u127 127),Z1461,Z1461⟩,⟨(R Z2268 u48 48),Z6897,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3472⟩,⟨⟨(R u71 Z745 71),Z4925,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1746 98),(R (R Z5481 u48 48) u112 112),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R u98 Z2589 98),(R Z7413 u28 28),(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,(R (R Z4950 u90 90) u124 124),Z811,Z811⟩,⟨Z1789,(R Z5540 u124 124),Z1789,Z1789⟩,⟨Z2647,(R Z7527 u28 28),Z2647,Z2647⟩⟩,⟨⟨Z287,(R Z4144 u84 84),Z287,Z287⟩,⟨Z1050,(R Z5093 u84 84),Z1050,Z1050⟩,⟨Z1921,(R (R (R Z5735 u48 48) u112 112) u120 120),Z1921,Z1921⟩,⟨Z2827,Z7792,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z431 65),(R Z4504 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1206 u32 32),(R Z5204 u90 90),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2128 121),(R Z6721 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3317⟩,⟨⟨Z621,Z4818,Z621,Z621⟩,⟨Z1568,(R (R Z5370 u90 90) u120 120),Z1568,Z1568⟩,⟨Z2339,(R Z6996 u28 28),Z2339,Z2339⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3822,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z875,Z4998,Z875,Z875⟩,⟨Z1824,(R Z5574 u120 120),Z1824,Z1824⟩,⟨Z2666,(R Z7590 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z315 7),Z4239,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,(R (R (R Z5131 u48 48) u84 84) u112 112),Z1077,Z1077⟩,⟨(R u7 Z1981 7),(R Z5780 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2874 u120 120)⟩,⟨⟨Z484,(R (R Z4653 u48 48) u112 112),Z484,Z484⟩,⟨(R u30 Z1305 30),(R Z5234 u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2212 u11 11),Z6835,(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3357⟩,⟨⟨Z654,(R (R Z4883 u48 48) u112 112),Z654,Z654⟩,⟨(R u96 Z1638 96),(R (R Z5396 u90 90) u127 127),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2448 u112 112) u127 127),Z7096,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3620⟩⟩,⟨⟨⟨Z158,Z3859,Z158,Z158⟩,⟨Z926,(R (R (R Z5039 u48 48) u112 112) u120 120),Z926,Z926⟩,⟨Z1850,(R Z5685 u124 124),Z1850,Z1850⟩,⟨Z2682,Z7632,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4287 u48 48) u90 90) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5165 u48 48) u84 84) u112 112),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2019 71),(R (R Z5818 u48 48) u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u75 Z538 75),(R Z4704 u124 124),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R u75 Z1381 75),(R (R (R Z5296 u48 48) u112 112) u124 124),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2242,Z6883,Z2242,Z2242⟩,Z3415⟩,⟨⟨Z705,(R Z4909 u84 84),Z705,Z705⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R (R Z5415 u90 90) u120 120) u124 124),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u121 Z2544 121),Z7167,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3674⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4047 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z974,(R Z5067 u84 84),Z974,Z974⟩,⟨Z1879,(R Z5704 u127 127),Z1879,Z1879⟩,⟨(R (R Z2740 u54 54) u61 61),Z7730,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4364 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R (R Z5185 u84 84) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R (R Z5847 u48 48) u112 112) u120 120),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u75 Z578 75),(R Z4754 u84 84),(R u75 Z578 75),(R u75 Z578 75)⟩,⟨Z1487,(R Z5334 u90 90),Z1487,Z1487⟩,⟨Z2283,(R Z6922 u28 28),Z2283,Z2283⟩,Z3498⟩,⟨⟨(R u71 Z751 71),(R (R Z4930 u48 48) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1752 98),(R (R (R Z5491 u48 48) u112 112) u120 120),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7474,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z782 u32 32) u48 48),(R Z4936 u127 127),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R u98 Z1757 98),(R Z5505 u127 127),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2625,Z7497,Z2625,Z2625⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4076,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z983,(R (R Z5074 u84 84) u90 90),Z983,Z983⟩,⟨Z1899,Z5712,Z1899,Z1899⟩,⟨Z2757,(R Z7752 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4396 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R (R (R Z5190 u84 84) u120 120) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),(R (R (R (R Z5852 u48 48) u112 112) u124 124) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3059 121)⟩,⟨⟨Z583,(R (R Z4765 u84 84) u120 120),Z583,Z583⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5339 u90 90) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6940,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3782,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),(R Z4965 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,(R (R Z5559 u48 48) u112 112),Z1797,Z1797⟩,⟨Z2655,Z7559,Z2655,Z2655⟩⟩,⟨⟨Z292,(R Z4172 u84 84),Z292,Z292⟩,⟨Z1058,(R Z5105 u84 84),Z1058,Z1058⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R Z5754 u48 48) u112 112),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨Z2838,Z7826,Z2838,Z2838⟩⟩,⟨⟨Z456,(R Z4584 u124 124),Z456,Z456⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5215 u48 48) u112 112),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z6795,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,Z3326⟩,⟨⟨Z632,(R (R Z4842 u48 48) u112 112),Z632,Z632⟩,⟨(R Z1578 u32 32),(R (R Z5379 u90 90) u120 120),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2347 u125 125),Z7032,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,Z5017,Z897,Z897⟩,⟨Z1835,(R Z5581 u120 120),Z1835,Z1835⟩,⟨Z2671,(R Z7595 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z321 71),(R Z4256 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1088,(R (R Z5137 u84 84) u127 127),Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R (R Z5789 u48 48) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2885⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4665 u48 48) u112 112) u124 124),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1363 u28 28),(R Z5274 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2223,(R Z6843 u28 28),Z2223,Z2223⟩,Z3376⟩,⟨⟨(R u30 Z666 30),(R (R (R Z4888 u48 48) u112 112) u127 127),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u96 Z1649 96),(R (R (R (R Z5401 u48 48) u90 90) u112 112) u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2453 u127 127),(R Z7118 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3649⟩⟩,⟨⟨⟨Z165,Z3864,Z165,Z165⟩,⟨Z943,(R Z5046 u127 127),Z943,Z943⟩,⟨(R u98 Z1855 98),(R (R (R Z5691 u48 48) u112 112) u124 124),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2695,(R Z7648 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4303 u90 90) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5172 u48 48) u84 84) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,(R Z5832 u120 120),Z2030,Z2030⟩,(R u121 Z2961 121)⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R Z4719 u127 127),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u96 Z1426 96),(R (R Z5312 u124 124) u127 127),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2252,Z6889,Z2252,Z2252⟩,Z3445⟩,⟨⟨(R u7 Z720 7),(R Z4916 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R Z5451 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2556,Z7301,Z2556,Z2556⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3739,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u96 Z787 96),(R Z4943 u90 90),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u98 Z1761 98),(R (R Z5525 u48 48) u112 112),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2635,Z7510,Z2635,Z2635⟩⟩,⟨⟨Z267,(R Z4111 u120 120),Z267,Z267⟩,⟨(R Z994 u28 28),(R (R Z5082 u84 84) u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1905,(R (R Z5725 u48 48) u112 112),Z1905,Z1905⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7759 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4412 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1189,(R Z5194 u90 90),Z1189,Z1189⟩,⟨(R u121 Z2115 121),(R Z5864 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z589,(R (R (R Z4792 u48 48) u90 90) u112 112),Z589,Z589⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5358 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6961 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),Z4974,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1813 u67 67),(R (R Z5567 u48 48) u112 112),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2659,Z7566,Z2659,Z2659⟩⟩,⟨⟨Z296,(R (R Z4179 u84 84) u120 120),Z296,Z296⟩,⟨Z1067,(R Z5109 u84 84),Z1067,Z1067⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R Z5765 u120 120),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨Z2849,Z7838,Z2849,Z2849⟩⟩,⟨⟨Z462,(R Z4616 u124 124),Z462,Z462⟩,⟨(R u121 Z1274 121),Z5224,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u98 Z2177 98),Z6805,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3337⟩,⟨⟨Z646,Z4863,Z646,Z646⟩,⟨(R u96 Z1582 96),(R Z5385 u90 90),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2422 u48 48),Z7066,(R Z2422 u48 48),(R Z2422 u48 48)⟩,Z3591⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3831,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z913 u84 84),(R (R Z5022 u48 48) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1839 u34 34),(R (R Z5665 u48 48) u112 112),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2675,Z7613,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z326 71),(R Z4269 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1105,(R (R Z5146 u84 84) u124 124),Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R (R Z5797 u48 48) u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u75 Z523 75),Z4676,(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R u75 Z1370 75),(R Z5284 u127 127),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u75 Z2228 75),Z6865,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3384⟩,⟨⟨Z683,(R (R Z4901 u120 120) u124 124),Z683,Z683⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5406 u90 90) u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u57 Z2518 57),(R Z7133 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3661⟩⟩,⟨⟨⟨Z185,Z3880,Z185,Z185⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5053 u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u98 Z1859 98),(R Z5696 u124 124),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R Z2716 u84 84) u124 124),(R Z7695 u28 28),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨(R u71 Z361 71),Z4325,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5176 u48 48) u84 84) u112 112) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2053,(R (R (R Z5840 u48 48) u112 112) u120 120),Z2053,Z2053⟩,Z3018⟩,⟨⟨Z561,Z4740,Z561,Z561⟩,⟨(R u30 Z1450 30),(R Z5322 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2262,Z6894,Z2262,Z2262⟩,Z3469⟩,⟨⟨(R u71 Z739 71),(R (R Z4920 u84 84) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1741 98),(R (R Z5474 u48 48) u112 112),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R (R Z2584 u34 34) u58 58),(R Z7360 u28 28),(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z798 96),(R Z4947 u90 90),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1765,(R Z5530 u124 124),Z1765,Z1765⟩,⟨Z2644,Z7521,Z2644,Z2644⟩⟩,⟨⟨Z271,(R (R Z4127 u84 84) u90 90),Z271,Z271⟩,⟨Z1046,(R (R (R Z5086 u84 84) u90 90) u124 124),Z1046,Z1046⟩,⟨Z1914,(R (R Z5732 u48 48) u112 112),Z1914,Z1914⟩,⟨(R Z2771 u125 125),(R Z7764 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R Z4485 u48 48) u112 112),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1201,(R Z5200 u90 90),Z1201,Z1201⟩,⟨(R u121 Z2123 121),(R (R Z5871 u124 124) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z599,(R (R Z4797 u90 90) u124 124),Z599,Z599⟩,⟨(R (R u30 Z1521 30) u32 32),(R Z5363 u90 90),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨Z2332,Z6988,Z2332,Z2332⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),(R Z4978 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1817 u67 67),(R (R (R Z5571 u48 48) u112 112) u127 127),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2663,Z7584,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z309 7),(R Z4192 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1074,(R (R Z5113 u84 84) u124 124),Z1074,Z1074⟩,⟨(R u98 Z1963 98),(R (R (R Z5771 u48 48) u112 112) u120 120),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2864,Z7845,Z2864,Z2864⟩⟩,⟨⟨Z477,(R Z4647 u127 127),Z477,Z477⟩,⟨(R u121 Z1280 121),Z5231,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2200,Z6816,Z2200,Z2200⟩,Z3352⟩,⟨⟨Z651,(R Z4867 u127 127),Z651,Z651⟩,⟨Z1591,(R Z5392 u90 90),Z1591,Z1591⟩,⟨Z2427,Z7080,Z2427,Z2427⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,(R (R Z5036 u48 48) u112 112),Z917,Z917⟩,⟨(R u98 Z1847 98),(R (R Z5680 u48 48) u112 112),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2679,Z7626,Z2679,Z2679⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4283 u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5155 u84 84) u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2013 71),(R (R (R Z5801 u48 48) u112 112) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u75 Z531 75),(R Z4691 u127 127),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u75 Z1377 75),(R (R Z5293 u48 48) u112 112),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨(R u75 Z2234 75),Z6876,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3390⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4905 u84 84) u90 90),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u1 Z1675 1),(R (R Z5410 u90 90) u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2538 121),Z7161,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z3884,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R Z969 u67 67),(R Z5061 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1864,(R Z5700 u124 124),Z1864,Z1864⟩,⟨Z2731,Z7725,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z365 71),Z4355,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),(R (R Z5181 u84 84) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R (R Z5844 u48 48) u112 112) u120 120),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u75 Z575 75),(R Z4748 u120 120),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R Z1473 u61 61),(R Z5328 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2270,Z6898,Z2270,Z2270⟩,Z3473⟩,⟨⟨(R u71 Z746 71),Z4927,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1749 98),(R (R Z5488 u48 48) u112 112),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2590,Z7442,Z2590,Z2590⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R (R Z4951 u90 90) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,(R (R Z5544 u48 48) u112 112),Z1790,Z1790⟩,⟨Z2648,(R Z7529 u28 28),Z2648,Z2648⟩⟩,⟨⟨Z288,(R Z4160 u84 84),Z288,Z288⟩,⟨Z1051,(R (R (R Z5095 u48 48) u84 84) u112 112),Z1051,Z1051⟩,⟨Z1922,(R (R (R Z5736 u48 48) u112 112) u124 124),Z1922,Z1922⟩,⟨Z2830,Z7821,Z2830,Z2830⟩⟩,⟨⟨Z440,(R Z4543 u120 120),Z440,Z440⟩,⟨(R Z1207 u32 32),(R (R Z5205 u90 90) u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2131,Z6735,Z2131,Z2131⟩,Z3318⟩,⟨⟨Z625,(R (R Z4819 u48 48) u112 112),Z625,Z625⟩,⟨Z1569,(R (R Z5372 u90 90) u127 127),Z1569,Z1569⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6997 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z877,(R Z4999 u120 120),Z877,Z877⟩,⟨Z1825,(R Z5575 u124 124),Z1825,Z1825⟩,⟨Z2667,(R Z7591 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z316 7),(R Z4243 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u30 Z1078 30),(R Z5132 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1984 7),(R Z5782 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨(R Z487 u90 90),(R (R Z4655 u48 48) u112 112),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5251 u48 48) u112 112),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2217,Z6837,Z2217,Z2217⟩,Z3359⟩,⟨⟨Z657,(R (R Z4884 u48 48) u112 112),Z657,Z657⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R (R Z5397 u48 48) u90 90) u112 112),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R Z2449 u112 112),(R Z7097 u28 28),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3642⟩⟩,⟨⟨⟨Z161,Z3860,Z161,Z161⟩,⟨Z935,(R (R (R Z5040 u48 48) u112 112) u124 124),Z935,Z935⟩,⟨Z1851,(R (R Z5687 u48 48) u112 112),Z1851,Z1851⟩,⟨Z2683,Z7639,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4288 u48 48) u90 90) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,(R Z5167 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2021 71),(R (R Z5819 u48 48) u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R Z4708 u127 127),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u75 Z1384 75),(R (R (R Z5297 u48 48) u112 112) u127 127),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2244,Z6885,Z2244,Z2244⟩,Z3417⟩,⟨⟨(R u7 Z707 7),(R Z4911 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R (R Z5417 u90 90) u124 124) u127 127),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u121 Z2547 121),Z7168,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4052 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z976,(R Z5069 u84 84),Z976,Z976⟩,⟨Z1893,(R (R Z5705 u120 120) u124 124),Z1893,Z1893⟩,⟨(R (R Z2741 u54 54) u61 61),Z7732,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4367 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),(R (R Z5186 u84 84) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R (R Z5848 u48 48) u112 112) u124 124),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u75 Z579 75),(R Z4758 u84 84),(R u75 Z579 75),(R u75 Z579 75)⟩,⟨Z1490,(R Z5335 u90 90),Z1490,Z1490⟩,⟨(R (R Z2289 u112 112) u124 124),Z6926,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3500⟩,⟨⟨Z758,Z4932,Z758,Z758⟩,⟨(R u98 Z1753 98),(R (R (R Z5492 u48 48) u112 112) u124 124),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2613,Z7481,Z2613,Z2613⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z783 u32 32) u48 48),(R Z4938 u90 90),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u98 Z1758 98),(R (R Z5506 u120 120) u124 124),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2630,Z7499,Z2630,Z2630⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4092,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z986,(R (R Z5078 u84 84) u90 90),Z986,Z986⟩,⟨Z1900,(R Z5714 u120 120),Z1900,Z1900⟩,⟨Z2758,(R Z7753 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u1 Z395 1),Z4399,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1177,(R (R (R Z5191 u84 84) u120 120) u127 127),Z1177,Z1177⟩,⟨(R u57 Z2095 57),(R Z5854 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3060 121)⟩,⟨⟨Z586,(R Z4768 u90 90),Z586,Z586⟩,⟨(R Z1499 u125 125),(R Z5353 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2295,Z6942,Z2295,Z2295⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3784,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),Z4967,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,(R Z5563 u120 120),Z1799,Z1799⟩,⟨Z2656,Z7562,Z2656,Z2656⟩⟩,⟨⟨Z293,(R Z4175 u84 84),Z293,Z293⟩,⟨Z1060,(R Z5106 u84 84),Z1060,Z1060⟩,⟨(R (R Z1947 u34 34) u54 54),(R Z5759 u124 124),(R (R Z1947 u34 34) u54 54),(R (R Z1947 u34 34) u54 54)⟩,⟨Z2843,Z7828,Z2843,Z2843⟩⟩,⟨⟨Z459,(R Z4587 u127 127),Z459,Z459⟩,⟨Z1235,(R Z5219 u120 120),Z1235,Z1235⟩,⟨(R (R (R Z2162 u34 34) u46 46) u58 58),(R Z6796 u28 28),(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R (R Z2162 u34 34) u46 46) u58 58)⟩,Z3328⟩,⟨⟨Z635,(R Z4846 u120 120),Z635,Z635⟩,⟨Z1579,(R (R Z5380 u90 90) u124 124),Z1579,Z1579⟩,⟨Z2401,(R Z7058 u28 28),Z2401,Z2401⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3828,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,(R Z5018 u120 120),Z909,Z909⟩,⟨Z1836,(R Z5582 u124 124),Z1836,Z1836⟩,⟨Z2672,(R Z7596 u28 28),Z2672,Z2672⟩⟩,⟨⟨(R u71 Z322 71),(R Z4259 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 Z1090 30),(R (R (R Z5141 u48 48) u84 84) u112 112),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u7 Z1993 7),(R Z5793 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2888⟩,⟨⟨(R Z492 u90 90),(R (R (R Z4667 u48 48) u112 112) u124 124),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5275 u124 124),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u75 Z2224 75),(R Z6844 u28 28),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3378⟩,⟨⟨(R u30 Z669 30),(R Z4896 u124 124),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R (R (R Z5402 u48 48) u90 90) u112 112) u127 127),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2507,Z7124,Z2507,Z2507⟩,Z3651⟩⟩,⟨⟨⟨Z166,Z3866,Z166,Z166⟩,⟨Z954,Z5047,Z954,Z954⟩,⟨(R u98 Z1856 98),(R (R (R Z5692 u48 48) u112 112) u127 127),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7650 u28 28),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4304 u90 90) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5173 u48 48) u84 84) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2033,(R (R Z5837 u124 124) u127 127),Z2033,Z2033⟩,(R u121 Z2962 121)⟩,⟨⟨Z546,Z4734,Z546,Z546⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R Z5313 u90 90),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨Z2256,Z6890,Z2256,Z2256⟩,Z3446⟩,⟨⟨(R u7 Z725 7),(R Z4917 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),(R Z5453 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,Z7303,Z2560,Z2560⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3750,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z790 96),(R Z4944 u90 90),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u98 Z1762 98),Z5526,(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2640,(R Z7512 u28 28),Z2640,Z2640⟩⟩,⟨⟨Z268,(R Z4112 u120 120),Z268,Z268⟩,⟨(R Z996 u28 28),(R (R Z5083 u84 84) u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1908,Z5728,Z1908,Z1908⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7761 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4416 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1194,(R Z5196 u90 90),Z1194,Z1194⟩,⟨(R u121 Z2117 121),(R (R Z5866 u120 120) u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z590,(R Z4794 u90 90),Z590,Z590⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5360 u90 90) u120 120),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6972 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3522⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3801,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u65 Z851 65),Z4975,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1814 u67 67),(R (R Z5568 u48 48) u112 112),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2660,(R Z7568 u28 28),Z2660,Z2660⟩⟩,⟨⟨Z298,(R (R Z4180 u84 84) u120 120),Z298,Z298⟩,⟨Z1070,(R Z5110 u84 84),Z1070,Z1070⟩,⟨(R u98 Z1951 98),(R (R Z5768 u48 48) u112 112),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2850,Z7840,Z2850,Z2850⟩⟩,⟨⟨Z467,(R Z4620 u127 127),Z467,Z467⟩,⟨(R u121 Z1276 121),Z5225,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6807,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3339⟩,⟨⟨Z647,Z4864,Z647,Z647⟩,⟨(R u96 Z1584 96),(R (R Z5387 u90 90) u120 120),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2423 u48 48),(R Z7072 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3598⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3833,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R Z914 u84 84) u90 90),Z5025,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1844 u34 34),Z5668,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2676,Z7621,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z330 71),(R Z4271 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,(R (R Z5147 u84 84) u127 127),Z1108,Z1108⟩,⟨(R u71 Z2007 71),(R (R Z5798 u48 48) u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u75 Z525 75),Z4679,(R u75 Z525 75),(R u75 Z525 75)⟩,⟨Z1372,(R (R Z5285 u48 48) u112 112),Z1372,Z1372⟩,⟨(R u75 Z2230 75),Z6867,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3385⟩,⟨⟨Z689,(R (R Z4902 u120 120) u127 127),Z689,Z689⟩,⟨Z1659,(R (R Z5407 u90 90) u127 127),Z1659,Z1659⟩,⟨(R u57 Z2521 57),(R Z7135 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z3881,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5055 u120 120) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u98 Z1860 98),(R Z5697 u127 127),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),Z7703,(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z362 71),Z4337,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5177 u48 48) u84 84) u112 112) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2055 u48 48),(R (R (R Z5841 u48 48) u112 112) u124 124),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u57 Z3019 57)⟩,⟨⟨Z564,(R (R Z4744 u48 48) u112 112),Z564,Z564⟩,⟨(R u30 Z1455 30),(R Z5323 u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2264 u48 48),Z6895,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3470⟩,⟨⟨(R u71 Z740 71),(R Z4921 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 Z1743 98),(R Z5478 u120 120),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),Z7393,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z801 96),(R Z4948 u90 90),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1787,(R (R Z5535 u48 48) u112 112),Z1787,Z1787⟩,⟨Z2645,(R Z7522 u28 28),Z2645,Z2645⟩⟩,⟨⟨Z284,(R (R Z4128 u84 84) u90 90),Z284,Z284⟩,⟨Z1047,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1047,Z1047⟩,⟨Z1919,(R (R Z5733 u48 48) u112 112),Z1919,Z1919⟩,⟨Z2825,(R Z7766 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z4487 u48 48) u112 112),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R Z1203 u32 32),(R (R (R Z5201 u48 48) u90 90) u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2125 121),(R (R (R Z5872 u120 120) u124 124) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z615,(R (R Z4798 u90 90) u127 127),Z615,Z615⟩,⟨Z1553,(R Z5365 u90 90),Z1553,Z1553⟩,⟨Z2334,Z6990,Z2334,Z2334⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z859,(R (R Z4995 u48 48) u112 112),Z859,Z859⟩,⟨Z1818,Z5572,Z1818,Z1818⟩,⟨Z2664,Z7586,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z312 7),Z4200,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1075,(R (R Z5114 u84 84) u127 127),Z1075,Z1075⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R (R Z5772 u48 48) u112 112) u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2872 u120 120) u127 127),Z7848,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z479,(R (R Z4649 u48 48) u112 112),Z479,Z479⟩,⟨(R Z1282 u90 90),(R Z5232 u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2206,Z6817,Z2206,Z2206⟩,Z3353⟩,⟨⟨Z652,(R (R Z4869 u48 48) u112 112),Z652,Z652⟩,⟨(R Z1605 u127 127),(R (R Z5394 u90 90) u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2438,Z7091,Z2438,Z2438⟩,Z3611⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨Z922,(R (R Z5037 u48 48) u112 112),Z922,Z922⟩,⟨(R u98 Z1848 98),Z5683,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2680,Z7628,Z2680,Z2680⟩⟩,⟨⟨Z334,(R Z4284 u90 90),Z334,Z334⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5157 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2016 71),(R Z5810 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u75 Z532 75),Z4696,(R u75 Z532 75),(R u75 Z532 75)⟩,⟨Z1378,(R (R Z5294 u48 48) u112 112),Z1378,Z1378⟩,⟨(R u75 Z2235 75),Z6879,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3412⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4906 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5411 u90 90) u127 127),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u121 Z2541 121),Z7163,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3671⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z3885,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z971,(R Z5065 u84 84),Z971,Z971⟩,⟨Z1869,(R Z5701 u127 127),Z1869,Z1869⟩,⟨Z2735,Z7728,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z366 71),Z4356,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),(R Z5183 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2078 u112 112),(R (R (R Z5845 u48 48) u112 112) u124 124),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u75 Z576 75),(R Z4749 u124 124),(R u75 Z576 75),(R u75 Z576 75)⟩,⟨Z1484,(R Z5330 u90 90),Z1484,Z1484⟩,⟨Z2272,Z6899,Z2272,Z2272⟩,Z3475⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z4928,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u98 Z1750 98),(R (R Z5489 u48 48) u112 112),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u98 Z2596 98),(R Z7449 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R (R Z4959 u48 48) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,(R Z5548 u120 120),Z1791,Z1791⟩,⟨Z2649,Z7537,Z2649,Z2649⟩⟩,⟨⟨Z289,(R (R (R Z4161 u48 48) u84 84) u112 112),Z289,Z289⟩,⟨Z1053,(R (R Z5099 u84 84) u120 120),Z1053,Z1053⟩,⟨Z1923,(R (R (R Z5737 u48 48) u112 112) u127 127),Z1923,Z1923⟩,⟨Z2832,Z7822,Z2832,Z2832⟩⟩,⟨⟨Z450,(R (R Z4561 u48 48) u112 112),Z450,Z450⟩,⟨(R Z1208 u32 32),(R (R Z5206 u90 90) u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2136,Z6737,Z2136,Z2136⟩,Z3319⟩,⟨⟨Z628,Z4821,Z628,Z628⟩,⟨Z1571,(R (R (R Z5375 u48 48) u90 90) u112 112),Z1571,Z1571⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6999 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z879,(R (R Z5005 u48 48) u112 112),Z879,Z879⟩,⟨Z1826,(R Z5576 u127 127),Z1826,Z1826⟩,⟨Z2668,(R Z7592 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z317 7),(R Z4248 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,(R Z5134 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1986 7),(R Z5783 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨Z488,(R (R Z4657 u48 48) u112 112),Z488,Z488⟩,⟨Z1341,Z5254,Z1341,Z1341⟩,⟨(R u75 Z2219 75),Z6838,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3372⟩,⟨⟨(R u30 Z660 30),(R (R Z4885 u48 48) u112 112),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u96 Z1640 96),(R (R (R Z5398 u48 48) u90 90) u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2450 u112 112) u127 127),Z7105,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3644⟩⟩,⟨⟨⟨Z162,Z3861,Z162,Z162⟩,⟨Z938,(R (R (R Z5041 u48 48) u112 112) u127 127),Z938,Z938⟩,⟨Z1852,(R (R Z5688 u48 48) u112 112),Z1852,Z1852⟩,⟨Z2684,Z7641,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z338 7),(R Z4291 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),(R Z5168 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R (R (R Z5820 u48 48) u112 112) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u75 (R Z541 u67 67) 75),(R Z4711 u120 120),(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R u75 Z1386 75),(R Z5300 u120 120),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2245,Z6886,Z2245,Z2245⟩,Z3420⟩,⟨⟨(R u7 Z713 7),(R Z4912 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),Z5419,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z7169,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4060 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z977,(R (R Z5070 u84 84) u120 120),Z977,Z977⟩,⟨Z1894,(R (R Z5706 u120 120) u127 127),Z1894,Z1894⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7736 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),Z4387,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),(R (R Z5187 u84 84) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R (R Z5849 u48 48) u112 112) u127 127),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u75 Z580 75),(R Z4760 u84 84),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5336 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2291 u112 112) u124 124),Z6928,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3501⟩,⟨⟨(R Z779 u32 32),Z4933,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u98 Z1754 98),(R (R (R Z5493 u48 48) u112 112) u127 127),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2619,Z7484,Z2619,Z2619⟩,Z3727⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41011 ok41011)
