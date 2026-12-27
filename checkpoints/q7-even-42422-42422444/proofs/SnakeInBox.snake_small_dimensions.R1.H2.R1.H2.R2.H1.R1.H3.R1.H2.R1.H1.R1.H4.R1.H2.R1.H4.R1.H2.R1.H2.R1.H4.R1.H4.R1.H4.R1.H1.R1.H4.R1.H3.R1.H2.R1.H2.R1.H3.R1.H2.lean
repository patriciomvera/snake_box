import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s23319 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918828887084204056) (lf 90117) (lf 90117)) (node (lf 26941055131661) (lf 1117010363385905238) (lf 26941055131661) (lf 26941055131661)) (node (lf 2031830) (lf 765702100364902436) (lf 2031830) (lf 2031830)) (lf 3227943)) (node (node (lf 106507) (lf 85769423634460) (lf 106507) (lf 106507)) (node (lf 13356277955) (lf 5682272789415183171592) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132933) (lf 909834881834975288) (lf 130307766132933) (lf 130307766132933)) (lf 3424597)) (node (node (lf 46732801187861) (lf 8634058110177997701172) (lf 46732801187861) (lf 46732801187861)) (node (lf 99740291233317385855918090) (lf 7305577262904345001996) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 131407411765419) (lf 126452897726488)) (node (node (lf 2886000675) (lf 136347495825466) (lf 2886000675) (lf 2886000675)) (node (lf 44535523156041) (lf 909808493555810324) (lf 44535523156041) (lf 44535523156041)) (lf 8121147497) (lf 7516782603))) (node (node (node (lf 1597573) (lf 128649974431768) (lf 1597573) (lf 1597573)) (node (lf 3154468903) (lf 126451354222688) (lf 3154468903) (lf 3154468903)) (node (lf 990912328639266970) (lf 91263223595046) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244337)) (node (node (lf 112711552966797) (lf 7527082324569524437036) (lf 112711552966797) (lf 112711552966797)) (node (lf 55531042086981) (lf 6272631650169745866760) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 8191246189211708604484) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375461)) (node (node (lf 954862087519248516) (lf 116553870278710) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 42336231399437) (lf 6272586616372495335436) (lf 42336231399437) (lf 42336231399437)) (lf 110620845065368920025317422) (lf 94567328907308)) (node (node (lf 10773348927598900822020) (lf 116555749425224) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14027423888) (lf 738672805482364950) (lf 14027423888) (lf 14027423888)) (lf 3162371) (lf 1026937272601968724))) (node (node (node (lf 1409392645) (lf 112157702848536) (lf 1409392645) (lf 1409392645)) (node (lf 1482805) (lf 1103509462390210586) (lf 1482805) (lf 1482805)) (node (lf 122610245099727) (lf 8191291208715307974694) (lf 122610245099727) (lf 122610245099727)) (lf 3359035)) (node (node (lf 113259362467974) (lf 981879283209945132) (lf 113259362467974) (lf 113259362467974)) (node (lf 1630279) (lf 74770549178376) (lf 1630279) (lf 1630279)) (lf 9076870068535266394278) (lf 3162479)) (node (node (lf 1261038683667218452) (lf 119854284357686) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 114912724033677) (lf 882782497342423052) (lf 114912724033677) (lf 114912724033677)) (lf 974931) (lf 116553870131211)) (node (node (lf 56628540137507) (lf 1117018059967332424) (lf 56628540137507) (lf 56628540137507)) (node (lf 1744981) (lf 909809593067372566) (lf 1744981) (lf 1744981)) (lf 3195149) (lf 1117012562409111563))) (node (node (node (lf 1105927) (lf 125351842578456) (lf 1105927) (lf 1105927)) (node (lf 11437512781245968695318) (lf 7231754255613330292744) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 15772475619) (lf 8560199070791429079082) (lf 15772475619) (lf 15772475619)) (lf 3342663)) (node (node (lf 1812111379) (lf 98962489425972) (lf 1812111379) (lf 1812111379)) (node (lf 40136939708425) (lf 8560172030501967134728) (lf 40136939708425) (lf 40136939708425)) (lf 15638257893) (lf 3219847)) (node (node (lf 10537361557) (lf 7516782650) (lf 10537361557) (lf 10537361557)) (node (lf 6375989323) (lf 7453160227091591118868) (lf 6375989323) (lf 6375989323)) (lf 2040053) (lf 7516667915)) (node (node (lf 15570616456) (lf 1035940071998275660) (lf 15570616456) (lf 15570616456)) (node (lf 12618104422856248573974) (lf 8191246163922941165590) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3277079) (lf 1117018059967332363)))) (node (node (node (node (lf 286727) (lf 94565516541976) (lf 286727) (lf 286727)) (node (lf 1351106279510458380) (lf 119854284406874) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 52232909840411) (lf 909817289648767012) (lf 52232909840411) (lf 52232909840411)) (lf 3162411)) (node (node (lf 1155211) (lf 9150503880653881835548) (lf 1155211) (lf 1155211)) (node (lf 13624729795) (lf 675614714117668872) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229124) (lf 936857579513495608) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408215)) (node (node (lf 99516339626131) (lf 1053941275965521972) (lf 99516339626131) (lf 99516339626131)) (node (lf 129206375243971) (lf 8559955859918876213260) (lf 129206375243971) (lf 129206375243971)) (lf 1062978719843958954) (lf 810733698323546123)) (node (node (lf 12013838499) (lf 112156629106760) (lf 12013838499) (lf 12013838499)) (node (lf 62128917192781) (lf 7305793440084505690132) (lf 62128917192781) (lf 62128917192781)) (lf 2007277) (lf 981896878281670732))) (node (node (node (lf 1204363) (lf 7516667928) (lf 1204363) (lf 1204363)) (node (lf 11216124826914795126800) (lf 136347495825504) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14832853149) (lf 909818389160460326) (lf 14832853149) (lf 14832853149)) (lf 3424565)) (node (node (lf 7527046286980775231620) (lf 94562832269356) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97926681115943860034904068) (lf 7305649318299359805448) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135805726957799) (lf 8191291225207982391364) (lf 135805726957799) (lf 135805726957799)) (lf 3506533)) (node (node (lf 47830836387863) (lf 954875276826345526) (lf 47830836387863) (lf 47830836387863)) (node (lf 1495237412451287052) (lf 7674584201973245181964) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16040943847) (lf 98965106786356)) (node (node (lf 99517413499043) (lf 119853210615880) (lf 99517413499043) (lf 99517413499043)) (node (lf 5704933443) (lf 747680005273993238) (lf 5704933443) (lf 5704933443)) (lf 3252619) (lf 116555749425163))) (node (node (node (lf 4630683653) (lf 116555749425176) (lf 4630683653) (lf 4630683653)) (node (lf 11363446580124630417428) (lf 134703730999352) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122610177982670) (lf 909820588183715882) (lf 122610177982670) (lf 122610177982670)) (lf 3506491)) (node (node (lf 5435957261) (lf 94565516967980) (lf 5435957261) (lf 5435957261)) (node (lf 98531217785703672605851654) (lf 936823494652854280) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66527500755045) (lf 3342703)) (node (node (lf 50031738740763) (lf 7516979254) (lf 50031738740763) (lf 50031738740763)) (node (lf 8707854109071898132676) (lf 999876089398886412) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 679987) (lf 9328918582)) (node (node (lf 10847144912192639614982) (lf 128650377510984) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1531270608053633044) (lf 909809593067438102) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162383) (lf 126452897726560))) (node (node (node (lf 581639) (lf 1117021358502264856) (lf 581639) (lf 581639)) (node (lf 66524279119897) (lf 5534689829625983565832) (lf 66524279119897) (lf 66524279119897)) (node (lf 15772442787) (lf 114354578456624) (lf 15772442787) (lf 15772442787)) (lf 3244363)) (node (node (lf 12013707411) (lf 981883680853655604) (lf 12013707411) (lf 12013707411)) (node (lf 57729796874309) (lf 8560181037701221892104) (lf 57729796874309) (lf 57729796874309)) (lf 1925227) (lf 9060286475)) (node (node (lf 14832345237) (lf 1117004865827602490) (lf 14832345237) (lf 14832345237)) (node (lf 7449862223) (lf 693635710233821204) (lf 7449862223) (lf 7449862223)) (lf 8121147495) (lf 116557292929096)) (node (node (lf 58827831894059) (lf 1026937269984690260) (lf 58827831894059) (lf 58827831894059)) (node (lf 14967038151) (lf 7453223280784909303834) (lf 14967038151) (lf 14967038151)) (lf 3162395) (lf 128650377510923)))) (node (node (node (node (lf 286739) (lf 1026919677798285336) (lf 286739) (lf 286739)) (node (lf 130303739076749) (lf 1053962167089184858) (lf 130303739076749) (lf 130303739076749)) (node (lf 1558295504352788506) (lf 1044925280483213348) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309867)) (node (node (lf 1155085) (lf 1026906483659112476) (lf 1155085) (lf 1155085)) (node (lf 15235375299) (lf 7453160220494521352200) (lf 15235375299) (lf 15235375299)) (node (lf 9003074085041038983332) (lf 936859778536783928) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440987)) (node (node (lf 117108525670533) (lf 1035926877858742324) (lf 117108525670533) (lf 117108525670533)) (node (lf 8043708269824413548682) (lf 6272568601973985820684) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 15906726061) (lf 85768349646859)) (node (node (lf 15235080355) (lf 112157702848584) (lf 15235080355) (lf 15235080355)) (node (lf 101553901283135817486237712) (lf 7674755343157132083220) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16577847519) (lf 112157702848523))) (node (node (node (lf 1597587) (lf 6443040792) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 1117019159479058534) (lf 1466419) (lf 1466419)) (node (lf 995415378645057692) (lf 1071947978161717286) (lf 995415378645057692) (lf 995415378645057692)) (lf 3359031)) (node (node (lf 647199) (lf 94564442914860) (lf 647199) (lf 647199)) (node (lf 125908377247941) (lf 7231871349203642138632) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608413863) (lf 7674755370644922777670) (lf 128108608413863) (lf 128108608413863)) (lf 3424615)) (node (node (lf 84023517546408279781031942) (lf 1117004865827602486) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 130306155323595) (lf 8191102043237306908684) (lf 130306155323595) (lf 130306155323595)) (lf 131407344877774) (lf 981883680853491723)) (node (node (lf 15369347237) (lf 1117012562409111624) (lf 15369347237) (lf 15369347237)) (node (lf 14295916739) (lf 7674593214670058078230) (lf 14295916739) (lf 14295916739)) (lf 3383707) (lf 117656804655190))) (node (node (node (lf 11074084997) (lf 1053962166686400536) (lf 11074084997) (lf 11074084997)) (node (lf 134152566751396) (lf 5460866824533992112136) (lf 134152566751396) (lf 134152566751396)) (node (lf 6913040483) (lf 7305793452179133595690) (lf 6913040483) (lf 6913040483)) (lf 3195205)) (node (node (lf 9731940489) (lf 1116987273641852972) (lf 9731940489) (lf 9731940489)) (node (lf 127008023109831) (lf 936823494652919816) (lf 127008023109831) (lf 127008023109831)) (lf 66527500755017) (lf 3424627)) (node (node (lf 85772310036618) (lf 128650377510966) (lf 85772310036618) (lf 85772310036618)) (node (lf 8707854107422429315212) (lf 7674755338759085572108) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007219) (lf 9329049654)) (node (node (lf 126455045701766) (lf 8043744298613848326220) (lf 126455045701766) (lf 126455045701766)) (node (lf 14832804037) (lf 1071939182068695062) (lf 14832804037) (lf 14832804037)) (lf 3293455) (lf 9060614240))) (node (node (node (lf 1630343) (lf 9150359765465805717532) (lf 1630343) (lf 1630343)) (node (lf 32439015923739) (lf 666607514862911496) (lf 32439015923739) (lf 32439015923739)) (node (lf 1603338648727339076) (lf 909834881834975280) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3490125)) (node (node (lf 14161207443) (lf 918833286473154612) (lf 14161207443) (lf 14161207443)) (node (lf 12101532530700077023300) (lf 5534689831825006821388) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 1630363545428901930) (lf 9060286488)) (node (node (lf 2080595991) (lf 119854284357690) (lf 2080595991) (lf 2080595991)) (node (lf 16040730831) (lf 747678905762365460) (lf 16040730831) (lf 16040730831)) (lf 7986667575) (lf 119855827861576)) (node (node (lf 90068884532267569981440010) (lf 1117009263874277460) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16577650839) (lf 7453250302382673575962) (lf 16577650839) (lf 16577650839)) (lf 3375389) (lf 136348502524016)))) (node (node (node (node (lf 1106053) (lf 112155286749208) (lf 1106053) (lf 1106053)) (node (lf 129753983254668) (lf 1053967664244621408) (lf 129753983254668) (lf 129753983254668)) (node (lf 122610245001371) (lf 7674755351953225105444) (lf 122610245001371) (lf 122610245001371)) (lf 3506477)) (node (node (lf 81000834017446539126980612) (lf 1116978477548699676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 55531042021443) (lf 6272586614173472079880) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273252903) (lf 1044949469739221048) (lf 57731273252903) (lf 57731273252903)) (lf 3318163)) (node (node (lf 954848892909928580) (lf 6442926134) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8634058124478159274122) (lf 7453160222693544607756) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1067481769849749676) (lf 918828891312324652)) (node (node (lf 55528894275619) (lf 116554675683400) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912791199888) (lf 693636809745448982) (lf 114912791199888) (lf 114912791199888)) (lf 16510730462) (lf 963886877818667092))) (node (node (node (lf 872488965) (lf 136347495497752) (lf 872488965) (lf 872488965)) (node (lf 3959873587) (lf 1103463281961631756) (lf 3959873587) (lf 3959873587)) (node (lf 53332690001951) (lf 7674755353052736733222) (lf 53332690001951) (lf 53332690001951)) (lf 3211577)) (node (node (lf 1187975) (lf 918828889500385324) (lf 1187975) (lf 1187975)) (node (lf 954875284410613892) (lf 765686706665242632) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805726941351) (lf 8781587038866296668234) (lf 135805726941351) (lf 135805726941351)) (lf 3441003)) (node (node (lf 13745439023113) (lf 116555749425206) (lf 13745439023113) (lf 13745439023113)) (node (lf 121509793849485) (lf 7674611223571009454092) (lf 121509793849485) (lf 121509793849485)) (lf 7584210993) (lf 1116991671687872523)) (node (node (lf 99517413499013) (lf 7516979272) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430134419) (lf 7305676347593705472022) (lf 14430134419) (lf 14430134419)) (lf 3260681) (lf 117657073221718))) (node (node (node (lf 13221601413) (lf 128649974775832) (lf 13221601413) (lf 13221601413)) (node (lf 31339772698647) (lf 6124949611188743929864) (lf 31339772698647) (lf 31339772698647)) (node (lf 15504023779) (lf 7453376411968333201450) (lf 15504023779) (lf 15504023779)) (lf 3211591)) (node (node (lf 14026940553) (lf 1026919677798301748) (lf 14026940553) (lf 14026940553)) (node (lf 1035945575865442438) (lf 7305793433487435923464) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 66528037642313) (lf 3408249)) (node (node (lf 15944730714125) (lf 119852807815226) (lf 15944730714125) (lf 15944730714125)) (node (lf 5436465223) (lf 6272568606372032331796) (lf 5436465223) (lf 5436465223)) (lf 1859795) (lf 117653516009483)) (node (node (lf 15637717129) (lf 9150566957436944203852) (lf 15637717129) (lf 15637717129)) (node (lf 1761367) (lf 8191237156723686408214) (lf 1761367) (lf 1761367)) (lf 3277077) (lf 136347495694347))) (node (node (node (lf 9740205138888510980100) (lf 1035913683047727132) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1597507) (lf 7453151213295266594824) (lf 1597507) (lf 1597507)) (node (lf 130307766132963) (lf 936859778536783920) (lf 130307766132963) (lf 130307766132963)) (lf 3293521)) (node (node (lf 1220629) (lf 954862084565925940) (lf 1220629) (lf 1220629)) (node (lf 50033081294923) (lf 6272559594774731063308) (lf 50033081294923) (lf 50033081294923)) (lf 131407546245323) (lf 117657073008664)) (node (node (lf 1278096) (lf 7516979258) (lf 1278096) (lf 1278096)) (node (lf 14966972615) (lf 81367618945044) (lf 14966972615) (lf 14966972615)) (lf 2023655) (lf 125353386082376)) (node (node (lf 1053936882281627786) (lf 981902372954128470) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16711868629) (lf 936833390257569818) (lf 16711868629) (lf 16711868629)) (lf 3195173) (lf 85768349646872))))) (node (node (node (node (node (lf 155653) (lf 981879282806915096) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 1026938370301657174) (lf 24741897609229) (lf 24741897609229)) (node (lf 2031828) (lf 7453250307880231714852) (lf 2031828) (lf 2031828)) (lf 3260711)) (node (node (lf 221195) (lf 85768350007324) (lf 221195) (lf 221195)) (node (lf 13624713411) (lf 6051207670890045292552) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132901) (lf 936856480001851448) (lf 130307766132901) (lf 130307766132901)) (lf 3473749)) (node (node (lf 83417800140907063963435012) (lf 981883682330198068) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 99740291233317385788735498) (lf 7453151215494289850380) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1071986469458690250) (lf 9060614168)) (node (node (lf 3422904355) (lf 954875276826345544) (lf 3422904355) (lf 3422904355)) (node (lf 62128917192783) (lf 936830091722686484) (lf 62128917192783) (lf 62128917192783)) (lf 1693419988264484920) (lf 9329049672))) (node (node (node (lf 1204359) (lf 7516635160) (lf 1204359) (lf 1204359)) (node (lf 7449468971) (lf 1117019159478976608) (lf 7449468971) (lf 7449468971)) (node (lf 999919527894007962) (lf 909818389160394790) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309873)) (node (node (lf 6346382602072256233604) (lf 810742497369554988) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 55531042021381) (lf 738665108900970504) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407277777123) (lf 8560181070686570725444) (lf 131407277777123) (lf 131407277777123)) (lf 3391845)) (node (node (lf 1237015) (lf 6443040822) (lf 1237015) (lf 1237015)) (node (lf 44535388872717) (lf 7453178237092054122508) (lf 44535388872717) (lf 44535388872717)) (lf 13503521126143666798638) (lf 94565516541963)) (node (node (lf 11611185315) (lf 1117009263874179144) (lf 11611185315) (lf 11611185315)) (node (lf 1728595) (lf 738672806019235862) (lf 1728595) (lf 1728595)) (lf 3187075) (lf 1035944471856726100))) (node (node (node (lf 2483134469) (lf 1117004865827602456) (lf 2483134469) (lf 2483134469)) (node (lf 31339638464533) (lf 134701314932774) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967070935) (lf 93462246850602) (lf 14967070935) (lf 14967070935)) (lf 3391803)) (node (node (lf 1187857) (lf 981879284283686956) (lf 1187857) (lf 1187857)) (node (lf 56630687899719) (lf 882780298319101960) (lf 56630687899719) (lf 56630687899719)) (lf 9076870067985174806694) (lf 3244399)) (node (node (lf 1269787) (lf 125351037239350) (lf 1269787) (lf 1269787)) (node (lf 130306155323533) (lf 891789696731381772) (lf 130306155323533) (lf 130306155323533)) (lf 974899) (lf 117653515976715)) (node (node (lf 56628540203047) (lf 1053968763756265544) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734814781461) (lf 936831191234248726) (lf 46734814781461) (lf 46734814781461)) (lf 3244301) (lf 1117012563684425818))) (node (node (node (lf 73735) (lf 1117018059967332376) (lf 73735) (lf 73735)) (node (lf 31339772813337) (lf 7305541231908302716936) (lf 31339772813337) (lf 31339772813337)) (node (lf 15504007363) (lf 8781559999676346351658) (lf 15504007363) (lf 15504007363)) (lf 3490121)) (node (node (lf 1812127763) (lf 98963563167796) (lf 1812127763) (lf 1812127763)) (node (lf 57729796874311) (lf 7453376393276635529224) (lf 57729796874311) (lf 57729796874311)) (lf 16712016103) (lf 3416479)) (node (node (lf 10537361549) (lf 136347495497786) (lf 10537361549) (lf 10537361549)) (node (lf 7449731147) (lf 7674521155976508391444) (lf 7449731147) (lf 7449731147)) (lf 2007269) (lf 9329049658)) (node (node (lf 15570600072) (lf 9150639015030982262860) (lf 15570600072) (lf 15570600072)) (node (lf 14967038163) (lf 7674755344256643710998) (lf 14967038163) (lf 14967038163)) (lf 3293463) (lf 1117018061242564708)))) (node (node (node (node (lf 155659) (lf 1116987273641295896) (lf 155659) (lf 155659)) (node (lf 1351104630041640972) (lf 1117012562409160794) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1558297154224275530) (lf 936838887815643172) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195179)) (node (node (lf 1269899) (lf 954848890426392604) (lf 1269899) (lf 1269899)) (node (lf 14161600707) (lf 675614714654539784) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229092) (lf 999907975236206648) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424599)) (node (node (lf 117108525670547) (lf 98963563479092) (lf 117108525670547) (lf 117108525670547)) (node (lf 129207314784459) (lf 8781316788803793485836) (lf 129207314784459) (lf 129207314784459)) (lf 1071985919098699946) (lf 963856087935844363)) (node (node (lf 15235063971) (lf 1026932871938015304) (lf 15235063971) (lf 15235063971)) (node (lf 62128917192777) (lf 7453367392674450538516) (lf 62128917192777) (lf 62128917192777)) (lf 2007261) (lf 112156629106699))) (node (node (node (lf 1335435) (lf 112155286896664) (lf 1335435) (lf 1335435)) (node (lf 11216124826914795126800) (lf 1035953266137808996) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14832804045) (lf 936839987327336486) (lf 14832804045) (lf 14832804045)) (lf 3473717)) (node (node (lf 253969) (lf 918828887084285996) (lf 253969) (lf 253969)) (node (lf 117111747289283) (lf 7453223270889304653832) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777095) (lf 8560226106682844512324) (lf 131407277777095) (lf 131407277777095)) (lf 3539301)) (node (node (lf 47832447000599) (lf 112156629106742) (lf 47832447000599) (lf 47832447000599)) (node (lf 1495239061920055308) (lf 747674507715854348) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 131407411994831) (lf 98960878764043)) (node (node (lf 125906229436579) (lf 1026940568519524424) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107619411) (lf 7231871356900223533078) (lf 6107619411) (lf 6107619411)) (lf 3293443) (lf 116557561593940))) (node (node (node (lf 4630814725) (lf 117654187327512) (lf 4630814725) (lf 4630814725)) (node (lf 1387137825643986964) (lf 1103509465208782916) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510338129) (lf 936842186350592042) (lf 6510338129) (lf 6510338129)) (lf 3522875)) (node (node (lf 3288473609) (lf 1116987273641721900) (lf 3288473609) (lf 3288473609)) (node (lf 98531217821735768226848774) (lf 882780298319167496) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 57731273498697) (lf 3482023)) (node (node (lf 85232590831888008332066826) (lf 136347495694390) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8117504253868195217548) (lf 1044912086343680012) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1666396739890462770) (lf 125353386082358)) (node (node (lf 10847144912193109417990) (lf 1117021358502264904) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 186922681532436) (lf 936831191234314262) (lf 186922681532436) (lf 186922681532436)) (lf 3211535) (lf 126450683084811))) (node (node (node (lf 1122439) (lf 136347495825432) (lf 1122439) (lf 1122439)) (node (lf 1405154423445291032) (lf 5682263782215928414216) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 8634112179769926238370) (lf 122052099375152) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3293515)) (node (node (lf 14161191059) (lf 98962489540660) (lf 14161191059) (lf 14161191059)) (node (lf 44535120437257) (lf 7674755336560062316552) (lf 44535120437257) (lf 44535120437257)) (lf 61030076604459) (lf 112159246352395)) (node (node (lf 14832345229) (lf 116554675683386) (lf 14832345229) (lf 14832345229)) (node (lf 14027448523) (lf 7453178241490100633620) (lf 14027448523) (lf 14027448523)) (lf 8121147447) (lf 116557561364552)) (node (node (lf 90067113590792198824411146) (lf 1035944469373648980) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14967038103) (lf 747682204297248794) (lf 14967038103) (lf 14967038103)) (lf 3195163) (lf 128652189499498)))) (node (node (node (node (lf 548883) (lf 1053941275965161496) (lf 548883) (lf 548883)) (node (lf 95119165653132) (lf 9150639022727563657306) (lf 95119165653132) (lf 95119165653132)) (node (lf 121510733373595) (lf 7305793448880598712356) (lf 121510733373595) (lf 121510733373595)) (lf 3326251)) (node (node (lf 42334217805837) (lf 1035913683048071196) (lf 42334217805837) (lf 42334217805837)) (node (lf 8338874188302428700867) (lf 7674521149379438624776) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 999910174259494968) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 117110136348821) (lf 1053941276368257076) (lf 117110136348821) (lf 117110136348821)) (node (lf 8634004080183119200394) (lf 675616913140924428) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15906676941) (lf 85769423388683)) (node (node (lf 12013887651) (lf 1117004865827602504) (lf 12013887651) (lf 12013887651)) (node (lf 101553901350691461298487312) (lf 6051225692985136201750) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2023663) (lf 112159515082828))) (node (node (node (lf 1597603) (lf 125351037042712) (lf 1597603) (lf 1597603)) (node (lf 3691421747) (lf 1117021358502314090) (lf 3691421747) (lf 3691421747)) (node (lf 1826911) (lf 7305793449980110340134) (lf 1826911) (lf 1826911)) (lf 3408183)) (node (node (lf 647215) (lf 981879282807144492) (lf 647215) (lf 647215)) (node (lf 117111747289221) (lf 7305658325498614562824) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526599) (lf 8191291226307494019142) (lf 131407143526599) (lf 131407143526599)) (lf 3309929)) (node (node (lf 10134634630) (lf 116554675683382) (lf 10134634630) (lf 10134634630)) (node (lf 114912724082829) (lf 765688906225369100) (lf 114912724082829) (lf 114912724082829)) (lf 62129856913489) (lf 98962489376779)) (node (node (lf 12148056197) (lf 125351037239368) (lf 12148056197) (lf 12148056197)) (node (lf 14295916691) (lf 8560036930209727168534) (lf 14295916691) (lf 14295916691)) (lf 3178761) (lf 117654187327499))) (node (node (node (lf 13221568645) (lf 119854284357656) (lf 13221568645) (lf 13221568645)) (node (lf 134152566751380) (lf 5534653800828964536328) (lf 134152566751380) (lf 134152566751380)) (node (lf 7181475939) (lf 7453367404769078444074) (lf 7181475939) (lf 7181475939)) (lf 3227973)) (node (node (lf 1187981) (lf 98960878780468) (lf 1187981) (lf 1187981)) (node (lf 963883583311200390) (lf 999873890375630856) (lf 963883583311200390) (lf 963883583311200390)) (lf 66528037642341) (lf 3506547)) (node (node (lf 119857237680266) (lf 136347495825462) (lf 119857237680266) (lf 119857237680266)) (node (lf 8707854109071898083468) (lf 5682272796012252938260) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023651) (lf 136347495350283)) (node (node (lf 11208532105) (lf 9150548943038434689100) (lf 11208532105) (lf 11208532105)) (node (lf 14832803989) (lf 7305793441184017317910) (lf 14832803989) (lf 14832803989)) (lf 3326223) (lf 7516979211))) (node (node (node (lf 1122313) (lf 810733701276532764) (lf 1122313) (lf 1122313)) (node (lf 172627285393450) (lf 666607515399782408) (lf 172627285393450) (lf 172627285393450)) (node (lf 1603338648727339044) (lf 936856480001851440) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3178833)) (node (node (lf 12013756563) (lf 918833287546896436) (lf 12013756563) (lf 12013756563)) (node (lf 12101532526851584983048) (lf 5682263784414951669772) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 1630361895557480490) (lf 116553869885451)) (node (node (lf 6375596059) (lf 125351037239354) (lf 6375596059) (lf 6375596059)) (node (lf 13893198023) (lf 7453232284685629177876) (lf 13893198023) (lf 13893198023)) (lf 2040055) (lf 9060483144)) (node (node (lf 129204227498147) (lf 1026937270790029396) (lf 129204227498147) (lf 129204227498147)) (node (lf 122609976631495) (lf 909811792090628122) (lf 122609976631495) (lf 122609976631495)) (lf 3440925) (lf 136347495825419)))) (node (node (node (node (lf 1138821) (lf 6442893336) (lf 1138821) (lf 1138821)) (node (lf 3288719403) (lf 125351842578528) (lf 3288719403) (lf 3288719403)) (node (lf 999920078253867210) (lf 765703199876530214) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522861)) (node (node (lf 95117487743109) (lf 1026906484464451612) (lf 95117487743109) (lf 95117487743109)) (node (lf 46734412161093) (lf 693629113164054536) (lf 46734412161093) (lf 46734412161093)) (node (lf 56631493189671) (lf 1071971067906097208) (lf 56631493189671) (lf 56631493189671)) (lf 3408225)) (node (node (lf 954862087519248530) (lf 7516667958) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1679437) (lf 7674521151578461880332) (lf 1679437) (lf 1679437)) (lf 1957999) (lf 963864887586111532)) (node (node (lf 55528894341157) (lf 1026937269984591944) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912791199888) (lf 7305604289999667413014) (lf 114912791199888) (lf 114912791199888)) (lf 991345) (lf 981901273039798283))) (node (node (node (lf 1409359877) (lf 954875276826345496) (lf 1409359877) (lf 1409359877)) (node (lf 12148170915) (lf 1103492969312894996) (lf 12148170915) (lf 12148170915)) (node (lf 52232909938767) (lf 8191264187117543702566) (lf 52232909938767) (lf 52232909938767)) (lf 3227961)) (node (node (lf 1695889) (lf 9150503889449974857772) (lf 1695889) (lf 1695889)) (node (lf 1026932878448541828) (lf 765686707202113544) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 131407143297191) (lf 3457387)) (node (node (lf 31337759301653) (lf 117654187327542) (lf 31337759301653) (lf 31337759301653)) (node (lf 130305886871693) (lf 76969572433932) (lf 130305886871693) (lf 130305886871693)) (lf 62129856716849) (lf 9060286518)) (node (node (lf 125906229436549) (lf 136347495694408) (lf 125906229436549) (lf 125906229436549)) (node (lf 14698569923) (lf 7453250300183650320406) (lf 14698569923) (lf 14698569923)) (lf 3293449) (lf 119853210615819))) (node (node (node (lf 11074183301) (lf 7516979224) (lf 11074183301) (lf 11074183301)) (node (lf 65424767508503) (lf 6272523563778688778248) (lf 65424767508503) (lf 65424767508503)) (node (lf 15772459235) (lf 7674737340853250474026) (lf 15772459235) (lf 15772459235)) (lf 3227975)) (node (node (lf 1712273) (lf 1035926877187260468) (lf 1712273) (lf 1712273)) (node (lf 8486466157489704943750) (lf 7453367386077380771848) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13282196226605860044900) (lf 3449251)) (node (node (lf 156132597514260) (lf 6443040826) (lf 156132597514260) (lf 156132597514260)) (node (lf 6376005711) (lf 675621311187435540) (lf 6376005711) (lf 6376005711)) (lf 1859763) (lf 119852807700491)) (node (node (lf 11141415048) (lf 1026932871938179148) (lf 11141415048) (lf 11141415048)) (node (lf 52232641372183) (lf 8781532967083465801750) (lf 52232641372183) (lf 52232641372183)) (lf 3162391) (lf 136348770959456))) (node (node (node (lf 9740205143286557491204) (lf 85769423601692) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4765294659) (lf 7674512142180183867400) (lf 4765294659) (lf 4765294659)) (node (lf 128108474425541) (lf 999910174259494960) (lf 128108474425541) (lf 128108474425541)) (lf 3342673)) (node (node (lf 29139004497941) (lf 963869282746941492) (lf 29139004497941) (lf 29139004497941)) (node (lf 58829979623499) (lf 666609713886167052) (lf 58829979623499) (lf 58829979623499)) (lf 131407546245291) (lf 119852807421963)) (node (node (lf 1335331) (lf 136347495694394) (lf 1335331) (lf 1335331)) (node (lf 16040714439) (lf 909808493555744788) (lf 16040714439) (lf 16040714439)) (lf 2023639) (lf 126452897726536)) (node (node (lf 128654337392778) (lf 981902374027870294) (lf 128654337392778) (lf 128654337392778)) (node (lf 16644751572) (lf 8560172040397571784730) (lf 16644751572) (lf 16644751572)) (lf 3227941) (lf 85769423388696))))) (node (node (node (node (node (lf 286725) (lf 94564442800152) (lf 286725) (lf 286725)) (node (lf 26941055082509) (lf 1026940568519573594) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794139) (lf 7674611236765148987428) (lf 1794139) (lf 1794139)) (lf 3309863)) (node (node (lf 352267) (lf 85769423749148) (lf 352267) (lf 352267)) (node (lf 14161584323) (lf 6124994647185017716744) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 999906875724562488) (lf 128108474179749) (lf 128108474179749)) (lf 3490133)) (node (node (lf 83418980732527781374738436) (lf 1026919677798645812) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 120410416455883) (lf 7674512144379207122956) (lf 120410416455883) (lf 120410416455883)) (lf 1071986469458690218) (lf 9329049624)) (node (node (lf 11208532131) (lf 963882476215304264) (lf 11208532131) (lf 11208532131)) (node (lf 53331750395977) (lf 999880487445397524) (lf 53331750395977) (lf 53331750395977)) (lf 16712130793) (lf 136348770959432))) (node (node (node (lf 1335431) (lf 136347495350296) (lf 1335431) (lf 1335431)) (node (lf 7449468967) (lf 128650377511008) (lf 7449468967) (lf 7449468967)) (node (lf 14832853205) (lf 882796790993584166) (lf 14832853205) (lf 14832853205)) (lf 3375413)) (node (node (lf 7526974222789667537028) (lf 810742498443296812) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97926090784102505085681668) (lf 738665109437841416) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608643271) (lf 7674755369545411149892) (lf 128108608643271) (lf 128108608643271)) (lf 3424613)) (node (node (lf 30238247673875) (lf 7516782646) (lf 30238247673875) (lf 30238247673875)) (node (lf 1495239061920104516) (lf 738667308461096972) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 13503521126143398363182) (lf 94567329038380)) (node (node (lf 12148056227) (lf 117654187327560) (lf 12148056227) (lf 12148056227)) (node (lf 5839167571) (lf 7674584207470803320854) (lf 5839167571) (lf 5839167571)) (lf 3195139) (lf 1053958868151468043))) (node (node (node (lf 4630618117) (lf 116554675683352) (lf 4630618117) (lf 4630618117)) (node (lf 1387139475112869924) (lf 1103492970520854566) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14967070927) (lf 909820588183650346) (lf 14967070927) (lf 14967070927)) (lf 3440955)) (node (node (lf 1140957193) (lf 1026915279752134700) (lf 1140957193) (lf 1140957193)) (node (lf 56630687948871) (lf 891787497708060680) (lf 56630687948871) (lf 56630687948871)) (lf 1908841) (lf 3285391)) (node (node (lf 32437673631771) (lf 126450683084854) (lf 32437673631771) (lf 32437673631771)) (node (lf 121509793800333) (lf 909804095509299212) (lf 121509793800333) (lf 121509793800333)) (lf 811091) (lf 9060483126)) (node (node (lf 10846928735012479320070) (lf 126451354222664) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 186922681647172) (lf 882787994900561942) (lf 186922681647172) (lf 186922681647172)) (lf 3293453) (lf 125353386082400))) (node (node (node (lf 188423) (lf 126451354222616) (lf 188423) (lf 188423)) (node (lf 66524279136309) (lf 7453115184498247565320) (lf 66524279136309) (lf 66524279136309)) (node (lf 15504007331) (lf 108856349229104) (lf 15504007331) (lf 15504007331)) (lf 3162443)) (node (node (lf 10134659219) (lf 918833285130944564) (lf 10134659219) (lf 10134659219)) (node (lf 44535120453641) (lf 7674737322161552801800) (lf 44535120453641) (lf 44535120453641)) (lf 16712016101) (lf 3383707)) (node (node (lf 86322065875085) (lf 112156629106746) (lf 86322065875085) (lf 86322065875085)) (node (lf 6375989319) (lf 8191029990041315360788) (lf 6375989319) (lf 6375989319)) (lf 2007253) (lf 136347495383051)) (node (node (lf 1400875) (lf 1117004865827897420) (lf 1400875) (lf 1400875)) (node (lf 14430134471) (lf 8191291199919214952470) (lf 14430134471) (lf 14430134471)) (lf 3326231) (lf 126452897808486)))) (node (node (node (node (lf 286731) (lf 98960878764056) (lf 286731) (lf 286731)) (node (lf 95119232770189) (lf 1026940569324912730) (lf 95119232770189) (lf 95119232770189)) (node (lf 1558297154224275482) (lf 909817289648832548) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244331)) (node (node (lf 1400971) (lf 981870487116922908) (lf 1400971) (lf 1400971)) (node (lf 15235342531) (lf 7231799291609604079624) (lf 15235342531) (lf 15235342531)) (node (lf 9003056068993060733092) (lf 1044943972181000248) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3490135)) (node (node (lf 117110136283283) (lf 1116991671688233012) (lf 117110136283283) (lf 117110136283283)) (node (lf 129206509461699) (lf 6051207673089068548108) (lf 129206509461699) (lf 129206509461699)) (lf 15906726117) (lf 963856091493089308)) (node (node (lf 11476983971) (lf 1035940071326974024) (lf 11476983971) (lf 11476983971)) (node (lf 62128917192721) (lf 7674728321559367811092) (lf 62128917192721) (lf 62128917192721)) (lf 1941725) (lf 112159514951756))) (node (node (node (lf 1597579) (lf 117653516124184) (lf 1597579) (lf 1597579)) (node (lf 1369155862660497424) (lf 9150621013826612281444) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14832803997) (lf 999890383050047526) (lf 14832803997) (lf 14832803997)) (lf 3506485)) (node (node (lf 385041) (lf 94564442882092) (lf 385041) (lf 385041)) (node (lf 125907840311491) (lf 7674584199774221926408) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777063) (lf 8560289157077627813956) (lf 131407277777063) (lf 131407277777063)) (lf 3359079)) (node (node (lf 84022336846697872777953286) (lf 1026932871938015286) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 114912724082885) (lf 7231871351402665394188) (lf 114912724082885) (lf 114912724082885)) (lf 16040943823) (lf 918833285130780683)) (node (node (lf 12148121765) (lf 1035947767908483144) (lf 12148121765) (lf 12148121765)) (node (lf 14430150867) (lf 7305658333195195957270) (lf 14430150867) (lf 14430150867)) (lf 3318163) (lf 1117009263874179083))) (node (node (node (lf 9463472261) (lf 117655261069336) (lf 9463472261) (lf 9463472261)) (node (lf 1387139475112755220) (lf 1103509465611436106) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 193520556818512) (lf 999892582073303082) (lf 193520556818512) (lf 193520556818512)) (lf 3350935)) (node (node (lf 5435957257) (lf 9150611975841031946284) (lf 5435957257) (lf 5435957257)) (node (lf 98531217821735768159698950) (lf 891787497708126216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 66528037642343) (lf 3359091)) (node (node (lf 85232590957989897410068490) (lf 125351842578486) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8707800064226900869260) (lf 7674728317161321299980) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007267) (lf 126452897726518)) (node (node (lf 88859811120685952352403462) (lf 136347495825480) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295916741) (lf 999881586957025302) (lf 14295916741) (lf 14295916741)) (lf 3244303) (lf 128649974775819))) (node (node (node (lf 1237127) (lf 774704904257503260) (lf 1237127) (lf 1237127)) (node (lf 1405189058262908980) (lf 6124985639985762959368) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1876069) (lf 127550328602672) (lf 1876069) (lf 1876069)) (lf 3342667)) (node (node (lf 10403111059) (lf 98963563282484) (lf 10403111059) (lf 10403111059)) (node (lf 57729259970569) (lf 8191291192222633558024) (lf 57729259970569) (lf 57729259970569)) (lf 1630363545429098570) (lf 9060139032)) (node (node (lf 121506572181645) (lf 116555749425210) (lf 121506572181645) (lf 121506572181645)) (node (lf 14027448519) (lf 738671706507608084) (lf 14027448519) (lf 14027448519)) (lf 7986798679) (lf 117656804573256)) (node (node (lf 90068884478223274941366282) (lf 1053958868151566420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16577650887) (lf 7453232287984164061210) (lf 16577650887) (lf 16577650887)) (lf 3244315) (lf 1117021358502264843)))) (node (node (node (node (lf 548899) (lf 98963563118616) (lf 548899) (lf 548899)) (node (lf 129753983303844) (lf 1117012562409291866) (lf 129753983303844) (lf 129753983303844)) (node (lf 122610245066955) (lf 7674728330355460833316) (lf 122610245066955) (lf 122610245066955)) (lf 3375405)) (node (node (lf 80999653353768227677749252) (lf 1053928081825988636) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1613893) (lf 8191029983444245594120) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 1044946171204288568) (lf 61029942616135) (lf 61029942616135)) (lf 3539291)) (node (node (lf 117110136283269) (lf 1116991671688364084) (lf 117110136283269) (lf 117110136283269)) (node (lf 8634058124478226456714) (lf 7231799293808627335180) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 15906676909) (lf 1116978477548142603)) (node (node (lf 15235113123) (lf 963886874261880904) (lf 15235113123) (lf 15235113123)) (node (lf 101553901350691461298454544) (lf 6272586621870053474326) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2023647) (lf 1117004865827602443))) (node (node (node (lf 7158066364012550996100) (lf 128649974579224) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959857203) (lf 134699301666824) (lf 3959857203) (lf 3959857203)) (node (lf 53332690034775) (lf 7674728331454972461094) (lf 53332690034775) (lf 53332690034775)) (lf 3506487)) (node (node (lf 81605370723245044590002182) (lf 94564443029548) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 125908377182341) (lf 7453232278088559411208) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526567) (lf 8560226107782356140102) (lf 131407143526567) (lf 131407143526567)) (lf 3342697)) (node (node (lf 117657878806662) (lf 1026937269984591926) (lf 117657878806662) (lf 117657878806662)) (node (lf 130305886871749) (lf 7231889365801174908940) (lf 130305886871749) (lf 130305886871749)) (lf 62129856913457) (lf 1035926879402246196)) (node (node (lf 15369412773) (lf 126450683084872) (lf 15369412773) (lf 15369412773)) (node (lf 14698602707) (lf 765694403246637078) (lf 14698602707) (lf 14698602707)) (lf 3211529) (lf 117657073090646))) (node (node (node (lf 10000375941) (lf 125351037239320) (lf 10000375941) (lf 10000375941)) (node (lf 1098977826827436180) (lf 5682227753418909384712) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7181492323) (lf 7674728333653995716650) (lf 7181492323) (lf 7181492323)) (lf 3342661)) (node (node (lf 14026940557) (lf 918833285130797108) (lf 14026940557) (lf 14026940557)) (node (lf 1035941177349128326) (lf 1044909887320424456) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129454227529) (lf 3539315)) (node (node (lf 119857170497674) (lf 112155286896698) (lf 119857170497674) (lf 119857170497674)) (node (lf 1695823) (lf 6051207677487115059220) (lf 1695823) (lf 1695823)) (lf 2023635) (lf 9060286522)) (node (node (lf 15637733541) (lf 981896875395989580) (lf 15637733541) (lf 15637733541)) (node (lf 14295802005) (lf 7453367393773962166294) (lf 14295802005) (lf 14295802005)) (lf 3195157) (lf 9329049696))) (node (node (node (lf 9739988966106397196292) (lf 810733702350274588) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 172627285393434) (lf 7231790284410349322248) (lf 172627285393434) (lf 172627285393434)) (node (lf 1603336999258325028) (lf 909835981346619440) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211601)) (node (node (lf 14161240211) (lf 9150503893848021368884) (lf 14161240211) (lf 14161240211)) (node (lf 12101532530700077006856) (lf 6051198665889813790732) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 13355938164155175485482) (lf 117656804573208)) (node (node (lf 6375596055) (lf 126450683084858) (lf 6375596055) (lf 6375596055)) (node (lf 14966972619) (lf 765693304271880212) (lf 14966972619) (lf 14966972619)) (lf 16712130791) (lf 6443040779)) (node (node (lf 94569476931722) (lf 1053958868554301524) (lf 94569476931722) (lf 94569476931722)) (node (lf 122609976533143) (lf 882790193923817498) (lf 122609976533143) (lf 122609976533143)) (lf 3490077) (lf 136348770959472)))) (node (node (node (node (lf 1204357) (lf 125351036895256) (lf 1204357) (lf 1204357)) (node (lf 3288719399) (lf 1117018059967332448) (lf 3288719399) (lf 3288719399)) (node (lf 999920078253867162) (lf 7453250308979743342630) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178801)) (node (node (lf 112711552868493) (lf 1053928082228723740) (lf 112711552868493) (lf 112711552868493)) (node (lf 55530505183301) (lf 7453178234893030866952) (lf 55530505183301) (lf 55530505183301)) (node (lf 65428391780423) (lf 1071984262045827128) (lf 65428391780423) (lf 65428391780423)) (lf 3440993)) (node (node (lf 954862087049461892) (lf 136347495383094) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 44535388921925) (lf 8191029985643268849676) (lf 44535388921925) (lf 44535388921925)) (lf 62129856929895) (lf 981879286095626284)) (node (node (lf 10773132750418740527108) (lf 1035944469373550664) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912791199888) (lf 7453178242589612261398) (lf 114912791199888) (lf 114912791199888)) (lf 991329) (lf 116557293027412))) (node (node (node (lf 2483101701) (lf 112156629106712) (lf 2483101701) (lf 2483101701)) (node (lf 12148170899) (lf 1103492969447112726) (lf 12148170899) (lf 12148170899)) (node (lf 12913153249393756454942) (lf 8560199068592405823526) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277113)) (node (node (lf 1695883) (lf 954857685445673004) (lf 1695883) (lf 1695883)) (node (lf 1026937276495052932) (lf 7453250292487068925960) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 135805189808295) (lf 3506539)) (node (node (lf 31337759301641) (lf 117655261069366) (lf 31337759301641) (lf 31337759301641)) (node (lf 121510062301381) (lf 909804095509233676) (lf 121510062301381) (lf 121510062301381)) (lf 62129454063665) (lf 4832280587)) (node (node (lf 8412526040113556504708) (lf 1035953265466703944) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698569875) (lf 7674611229068567592982) (lf 14698569875) (lf 14698569875)) (lf 3326217) (lf 119856096346202))) (node (node (node (lf 13221666949) (lf 136347495694360) (lf 13221666949) (lf 13221666949)) (node (lf 30239992635415) (lf 630578717843881992) (lf 30239992635415) (lf 30239992635415)) (node (lf 15369789635) (lf 7674755355251759988778) (lf 15369789635) (lf 15369789635)) (lf 3260743)) (node (node (lf 1204243) (lf 98963563135028) (lf 1204243) (lf 1204243)) (node (lf 44535120453701) (lf 7674728314962298044424) (lf 44535120453701) (lf 44535120453701)) (lf 13282160193960349040712) (lf 3473785)) (node (node (lf 1279038238836817932) (lf 125351037042746) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7449747535) (lf 7231799298206673846292) (lf 7449747535) (lf 7449747535)) (lf 1728691) (lf 9328918586)) (node (node (lf 15570616484) (lf 112157703012428) (lf 15570616484) (lf 15570616484)) (node (lf 12618104422856248672326) (lf 7453376400973216923670) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3211543) (lf 125353386180708))) (node (node (node (lf 9740205143287027277830) (lf 1116978477548355612) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 5033730115) (lf 8191020976244990836744) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425509) (lf 1071967769371164720) (lf 128108474425509) (lf 128108474425509)) (lf 3375445)) (node (node (lf 46731190542357) (lf 963869283820683316) (lf 46731190542357) (lf 46731190542357)) (node (lf 99739700883462732043010058) (lf 666609714423037964) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407411962059) (lf 9060483096)) (node (node (lf 2617548835) (lf 125351842578490) (lf 2617548835) (lf 2617548835)) (node (lf 16040845519) (lf 882786895388934164) (lf 16040845519) (lf 16040845519)) (lf 16577781975) (lf 128651921014856)) (node (node (lf 1417261) (lf 1053959967663194198) (lf 1417261) (lf 1417261)) (node (lf 1753300) (lf 747687701855387684) (lf 1753300) (lf 1753300)) (lf 3162407) (lf 94561624227864))))) (node (node (node (node (node (lf 548869) (lf 1053936877918584856) (lf 548869) (lf 548869)) (node (lf 1351106279510458404) (lf 1035947767908532314) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 52232909905947) (lf 90163711967268) (lf 52232909905947) (lf 52232909905947)) (lf 3326247)) (node (node (lf 614411) (lf 1116978477548503068) (lf 614411) (lf 614411)) (node (lf 15235326147) (lf 6272568599774962565128) (lf 15235326147) (lf 15235326147)) (node (lf 130307497435301) (lf 1044942872669356088) (lf 130307497435301) (lf 130307497435301)) (lf 3539285)) (node (node (lf 83418980840614172431630340) (lf 1035926877187604532) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 120410282221763) (lf 8191020978444014092300) (lf 120410282221763) (lf 120410282221763)) (lf 1071986469458493610) (lf 136347495104523)) (node (node (lf 11476967587) (lf 981896874993221704) (lf 11476967587) (lf 11476967587)) (node (lf 62127843418185) (lf 1071938082557067284) (lf 62127843418185) (lf 62127843418185)) (lf 136905708437736) (lf 963882479772155980))) (node (node (node (lf 1597575) (lf 6442926104) (lf 1597575) (lf 1597575)) (node (lf 1369121227842879504) (lf 1117021358502264928) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14832853197) (lf 891803990382542886) (lf 14832853197) (lf 14832853197)) (lf 3391797)) (node (node (lf 7527046280383705464964) (lf 9150395803058917769260) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97926681079912863791333380) (lf 7231862342004387381256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608643239) (lf 8560199085085080240196) (lf 128108608643239) (lf 128108608643239)) (lf 3457381)) (node (node (lf 30238650343447) (lf 136347495497782) (lf 30238650343447) (lf 30238650343447)) (node (lf 1495239061920104460) (lf 7453223273088327909388) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 13503516619794991923246) (lf 1116987273641295883)) (node (node (lf 15369281699) (lf 117655261069384) (lf 15369281699) (lf 15369281699)) (node (lf 6107603027) (lf 8781388851895389683734) (lf 6107603027) (lf 6107603027)) (lf 3227907) (lf 116557293158484))) (node (node (node (lf 2483200005) (lf 1053958868151468056) (lf 2483200005) (lf 2483200005)) (node (lf 1387139475112869908) (lf 1103492970789290026) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14967038159) (lf 891806189405798442) (lf 14967038159) (lf 14967038159)) (lf 3473723)) (node (node (lf 3288473613) (lf 1035922479141093420) (lf 3288473613) (lf 3288473613)) (node (lf 98530627489893313900199942) (lf 909801896485978120) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 62129454243941) (lf 3309935)) (node (node (lf 50031738724379) (lf 128649974775862) (lf 50031738724379) (lf 50031738724379)) (node (lf 130305886822541) (lf 936825693676175372) (lf 130305886822541) (lf 130305886822541)) (lf 811059) (lf 6442893323)) (node (node (lf 10847144907794593103878) (lf 1117019159478976584) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 186922681647124) (lf 891795194289520662) (lf 186922681647124) (lf 186922681647124)) (lf 3326221) (lf 125351037239307))) (node (node (node (lf 319495) (lf 128650377510936) (lf 319495) (lf 319495)) (node (lf 66524279136281) (lf 7674476113383164837896) (lf 66524279136281) (lf 66524279136281)) (node (lf 15772442819) (lf 111055640920112) (lf 15772442819) (lf 15772442819)) (lf 3195211)) (node (node (lf 10403094675) (lf 954862082686779444) (lf 10403094675) (lf 10403094675)) (node (lf 57729259986953) (lf 8191246156226359771144) (lf 57729259986953) (lf 57729259986953)) (lf 136355080093924) (lf 9059893259)) (node (node (lf 10537312397) (lf 112157702848570) (lf 10537312397) (lf 10537312397)) (node (lf 7449731143) (lf 8781325800401094754324) (lf 7449731143) (lf 7449731143)) (lf 2007221) (lf 112159246352456)) (node (node (lf 58827831877675) (lf 981901274516242516) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134423) (lf 8781587010278994346006) (lf 14430134423) (lf 14430134423)) (lf 3408153) (lf 126451354222603)))) (node (node (node (node (lf 548875) (lf 98962489376792) (lf 548875) (lf 548875)) (node (lf 130303739125901) (lf 1035947768579670106) (lf 130303739125901) (lf 130303739125901)) (node (lf 1558297154224209946) (lf 936838887815708708) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260715)) (node (node (lf 1663115) (lf 981870488190664732) (lf 1663115) (lf 1663115)) (node (lf 14161633475) (lf 7305586267904576503816) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 1071965570347876408) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359067)) (node (node (lf 99516339626117) (lf 1026919678603984948) (lf 99516339626117) (lf 99516339626117)) (node (lf 129207314800843) (lf 6124994649384040972300) (lf 129207314800843) (lf 129207314800843)) (lf 15906726093) (lf 981870486713761803)) (node (node (lf 12013854883) (lf 1053954470104891464) (lf 12013854883) (lf 12013854883)) (node (lf 101553310987325458780586000) (lf 7674737328758622568468) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16376496348) (lf 1026932874287022156))) (node (node (node (lf 1335443) (lf 119852807815192) (lf 1335443) (lf 1335443)) (node (lf 1369155862660481040) (lf 1117018059967430756) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14832738461) (lf 1044926379994841126) (lf 14832738461) (lf 14832738461)) (lf 3522869)) (node (node (lf 647185) (lf 94565516623916) (lf 647185) (lf 647185)) (node (lf 125908377182403) (lf 747672308692598792) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805324288199) (lf 8781695121958818873412) (lf 135805324288199) (lf 135805324288199)) (lf 3408231)) (node (node (lf 84023517438318590189256710) (lf 112157702848566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 121510062301387) (lf 7453232280287582666764) (lf 121510062301387) (lf 121510062301387)) (lf 16040911055) (lf 963869285632622644)) (node (node (lf 11611185285) (lf 119854284357704) (lf 11611185285) (lf 11611185285)) (node (lf 14698586323) (lf 7453232285785140805654) (lf 14698586323) (lf 14698586323)) (lf 3514795) (lf 981902372551442443))) (node (node (node (lf 10000343173) (lf 119853210615832) (lf 10000343173) (lf 10000343173)) (node (lf 99517816152213) (lf 1103509466953613406) (lf 99517816152213) (lf 99517816152213)) (node (lf 1859683) (lf 1044928579018096682) (lf 1859683) (lf 1859683)) (lf 3547567)) (node (node (lf 5436219409) (lf 1053936878321745964) (lf 5436219409) (lf 5436219409)) (node (lf 127008023044291) (lf 909801896486043656) (lf 127008023044291) (lf 127008023044291)) (lf 62129454243913) (lf 3391859)) (node (node (lf 120407060603027) (lf 126451354222646) (lf 120407060603027) (lf 120407060603027)) (node (lf 8707854109071898132620) (lf 7674737324360576057356) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007251) (lf 9060614198)) (node (node (lf 15503515811) (lf 954875277631717452) (lf 15503515811) (lf 15503515811)) (node (lf 14295916693) (lf 1044917583901818902) (lf 14295916693) (lf 14295916693)) (lf 3260687) (lf 128652189450336))) (node (node (node (lf 1368199) (lf 8412490002516081475612) (lf 1368199) (lf 1368199)) (node (lf 1405189058262892568) (lf 6272559592575707807752) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 57731139018789) (lf 891820483057057840) (lf 57731139018789) (lf 57731139018789)) (lf 3457357)) (node (node (lf 12013723795) (lf 1116991671688036404) (lf 12013723795) (lf 12013723795)) (node (lf 57729796874249) (lf 8560226073697495678984) (lf 57729796874249) (lf 57729796874249)) (lf 1630363545429098538) (lf 3892510731)) (node (node (lf 990878240020267148) (lf 117654187327546) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14966989007) (lf 7453223277486374420500) (lf 14966989007) (lf 14966989007)) (lf 7986798647) (lf 117657073008712)) (node (node (lf 90068884532267570048622602) (lf 116555749523540) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14430036119) (lf 765696602806763546) (lf 14430036119) (lf 14430036119)) (lf 3277083) (lf 1117021359777448042)))) (node (node (node (node (lf 77978150488493595035746308) (lf 4832280600) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129753983303820) (lf 1035953265466703968) (lf 129753983303820) (lf 129753983303820)) (node (lf 122610245066907) (lf 7674737337554715590692) (lf 122610245066907) (lf 122610245066907)) (lf 3457325)) (node (node (lf 81000833945388945089052676) (lf 85769423945756) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 46734412128323) (lf 8781325793804024987656) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029942616103) (lf 999913472794427448) (lf 61029942616103) (lf 61029942616103)) (lf 3277151)) (node (node (lf 810733704834072708) (lf 112155286782006) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8634058123378647646346) (lf 7305586270103599759372) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 15906480301) (lf 94567060275244)) (node (node (lf 1351717) (lf 981901273039798344) (lf 1351717) (lf 1351717)) (node (lf 14027440332) (lf 693636809208578070) (lf 14027440332) (lf 14027440332)) (lf 1958111) (lf 1117004867103031372))) (node (node (node (lf 1089541) (lf 7516782616) (lf 1089541) (lf 1089541)) (node (lf 3557187619) (lf 1103492968507588616) (lf 3557187619) (lf 3557187619)) (node (lf 53332690034719) (lf 7674737338654227218470) (lf 53332690034719) (lf 53332690034719)) (lf 3178809)) (node (node (lf 1187979) (lf 94565516771372) (lf 1187979) (lf 1187979)) (node (lf 1026937276964839618) (lf 7674593206973476683784) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 127008828350631) (lf 8560226109981379395658) (lf 127008828350631) (lf 127008828350631)) (lf 3359083)) (node (node (lf 14362534022) (lf 1035944469373550646) (lf 14362534022) (lf 14362534022)) (node (lf 112713566560397) (lf 7453250294686092181516) (lf 112713566560397) (lf 112713566560397)) (lf 7584211025) (lf 98963563118603)) (node (node (lf 15369281669) (lf 128649974775880) (lf 15369281669) (lf 15369281669)) (node (lf 14430134467) (lf 765694403783507990) (lf 14430134467) (lf 14430134467)) (lf 3227913) (lf 117656804786262))) (node (node (node (lf 11074117765) (lf 126450683084824) (lf 11074117765) (lf 11074117765)) (node (lf 134152566636692) (lf 6051162634893771505672) (lf 134152566636692) (lf 134152566636692)) (node (lf 6913024067) (lf 8560172049193664806954) (lf 6913024067) (lf 6913024067)) (lf 3162439)) (node (node (lf 1187977) (lf 98962489393204) (lf 1187977) (lf 1187977)) (node (lf 1035945575395639430) (lf 1071931485487300616) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 66527500738633) (lf 3252619)) (node (node (lf 1286173) (lf 116553870278714) (lf 1286173) (lf 1286173)) (node (lf 5436465227) (lf 6124994653782087483412) (lf 5436465227) (lf 5436465227)) (lf 2023603) (lf 116553870163979)) (node (node (lf 15637733513) (lf 981896876469731404) (lf 15637733513) (lf 15637733513)) (node (lf 9003002017000365523092) (lf 7674728322658879438870) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227925) (lf 136348502524000))) (node (node (node (lf 79791760533807327459983364) (lf 85768349859868) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1414162721943142426) (lf 7305577260705321746440) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1603338648727093284) (lf 936857579513495600) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3244369)) (node (node (lf 7748434236364146507923) (lf 954862083492184116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1663051) (lf 6124985642184786214924) (lf 1663051) (lf 1663051)) (lf 131407546245347) (lf 117653515730955)) (node (node (lf 1286289) (lf 128649974775866) (lf 1286289) (lf 1286289)) (node (lf 16040714443) (lf 7453250299084138692628) (lf 16040714443) (lf 16040714443)) (lf 16712130775) (lf 9328918600)) (node (node (lf 128654404575370) (lf 1117009263874408532) (lf 128654404575370) (lf 128654404575370)) (node (lf 9076798001593970114710) (lf 909811792090693658) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522845) (lf 85765531074584)))) (node (node (node (node (lf 1335429) (lf 126450682740760) (lf 1335429) (lf 1335429)) (node (lf 7449485359) (lf 1053968763756265568) (lf 7449485359) (lf 7449485359)) (node (lf 999920078253801626) (lf 7674611237864660615206) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211569)) (node (node (lf 95118293049477) (lf 1116978477548830748) (lf 95118293049477) (lf 95118293049477)) (node (lf 55531042054213) (lf 7674539163777948139528) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 7674737355146901635140) (lf 61029808136231) (lf 61029808136231)) (lf 3514795)) (node (node (lf 7822230220957683957892) (lf 112155286896694) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 44535388921869) (lf 8781325796003048243212) (lf 44535388921869) (lf 44535388921869)) (lf 61030076833839) (lf 94564442800139)) (node (node (lf 10773348923200854310916) (lf 1053958868151468104) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027440272) (lf 6272631657866327261206) (lf 14027440272) (lf 14027440272)) (lf 925793) (lf 116557561462868))) (node (node (node (lf 4630585349) (lf 1053954470104891416) (lf 4630585349) (lf 4630585349)) (node (lf 98968060313746) (lf 1103492969715548186) (lf 98968060313746) (lf 98968060313746)) (node (lf 12913148743045081579550) (lf 8781559997477323096102) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3309881)) (node (node (lf 1695879) (lf 954857686519414828) (lf 1695879) (lf 1695879)) (node (lf 1026937276964839556) (lf 7674611221371986198536) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 9076870068535266394310) (lf 3539307)) (node (node (lf 31337759285257) (lf 119853210615862) (lf 31337759285257) (lf 31337759285257)) (node (lf 130306155323589) (lf 936825693676109836) (lf 130306155323589) (lf 130306155323589)) (lf 7583965233) (lf 116557292929078)) (node (node (lf 1368103) (lf 125351842578504) (lf 1368103) (lf 1368103)) (node (lf 8043744303020015894674) (lf 82467130572822) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3178765) (lf 119856096477274))) (node (node (node (lf 13221798021) (lf 1053967664244621336) (lf 13221798021) (lf 13221798021)) (node (lf 65424633159703) (lf 630578718380752904) (lf 65424633159703) (lf 65424633159703)) (node (lf 15369789603) (lf 8191264189316566958122) (lf 15369789603) (lf 15369789603)) (lf 3293511)) (node (node (lf 1543675923) (lf 1116991671687888948) (lf 1543675923) (lf 1543675923)) (node (lf 57729259987013) (lf 8191237149027105013768) (lf 57729259987013) (lf 57729259987013)) (lf 136904835916005) (lf 3187075)) (node (node (lf 156132597465100) (lf 128649974579258) (lf 156132597465100) (lf 156132597465100)) (node (lf 5302214727) (lf 7305586274501646270484) (lf 5302214727) (lf 5302214727)) (lf 1108019663920054450) (lf 9060614202)) (node (node (lf 127554490237064) (lf 1117004865827766348) (lf 127554490237064) (lf 127554490237064)) (node (lf 12618104422856248672278) (lf 7674737329858134196246) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3227927) (lf 125351842578443))) (node (node (node (lf 79174032212100) (lf 85768349892636) (lf 79174032212100) (lf 79174032212100)) (node (lf 5033746499) (lf 8781316786604770230280) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 891820483057057848) (lf 125909316706469) (lf 125909316706469)) (lf 3391829)) (node (node (lf 46732801155093) (lf 981883681256456244) (lf 46732801155093) (lf 46732801155093)) (node (lf 99740291179273090748661770) (lf 7231790286609372577804) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407411962027) (lf 6442647563)) (node (node (lf 2885984291) (lf 128650377510970) (lf 2885984291) (lf 2885984291)) (node (lf 1712209) (lf 891794094777892884) (lf 1712209) (lf 1712209)) (lf 2039929) (lf 9060614216)) (node (node (lf 26941055131685) (lf 117655261151318) (lf 26941055131685) (lf 26941055131685)) (node (lf 16644751572) (lf 7453232293481722200100) (lf 16644751572) (lf 16644751572)) (lf 3211559) (lf 94562832187416))))))
set_option maxRecDepth 524288 in
private def p23319 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x152a366c6d30a9516ae366854a802f16ac00b45a58b4a005a2d0c5a1002d36960338da49a9b038c0328d4c99fb016c67e4ccd80e2333206cc0d919a1375e06d8cda8623023c18840a9811202a2053c089014d122e2b1848a84ab159c12a4cc780de331a189c08f06250c5e047831683a301bc0e841fb811a07ea0fac08d03e933260468cc883f302340fc42d580e20b5209bc06d026d029604480a481470224051413580da04d2244c563091112462b18490891b158c246448f8ac6123a1ebc56507ad094e2b3825284af159c12b45878ac2161a0a8c08b02a10b5e03882d685b301c416c42d380e20b4a675c28919d537560298ce0998701bc6614dd382ce36f26e8c3430b1d30fe29a853d187e35dc61c4dcf9b7e06f26e6c2010c11372e53c815914c935160368d449b93119c01a4dc78a1e163a30bc6cb0c2d37161f78c589ad7032c6b54dc388b614226e0c15702f136fe289858e9b7b034c0bc413380da04ca6adc5170429182e6ad860a9b7701446704db98a2e0d22307c04d19bd01fe026806b01a201fa304c60903d90536041814c85b701c416d45ef81b60e7a0a6c14d03e2183c2f74db78c3e089a6dac0db073536ce0b8812d84b204b2336c64d0cd934de2df85e98dbe17a267bcd3703ce33da699c053199d02d605a853b1a65071e03381c68b9f173c05a4db186de03024e8c3db13a1169e00b85a70b85176636285d89b5f0b946d6c53b072135560388d549b57195c2d94da983fa089a6d3c31b07351abe25086cf0d5d35466a880b49b4b088469b4d9f8cb2199e3708666862b023c18a4d5587de04d22e4c063016a172436f85b300f20014371443d889610f232dc0b51aaa04ba2e6c0b50b92173436f86d70b66196c6cf82c68633023c18c4da385d60e3a6d0c0631b3f001c03c4d919b220c626cec0390131366e6b9860c9a87032c1af8d429b2f0d5c031827f1b2d36660318d9785ca0b222dbc5b70dae3656310822c9b2719cc1c84d91804e03022e9c5d30169169e36b85a69b1f02d42e486df0b6601e26c6cd730ced350e17385a980c616a269cc5c9016934ce699822c8dc734e40e346cf8dc61b3c2a545e380c6178a302cd730c4101f6031807c8bc700f403a412d80c604b434c8605038a00440028d42825b018c2dd85e3025935466a881ca9a8f005c05a8d470b49184634c86109a9302346a44d8b81ca362603683eb0269194e36b86528cc319343304d879a4a35e22e5c5cb0169361603180c5012a01dc6c1cd730b8536061d58435081907ae04281ea8c871b8c321460f8d8a183a6bfc67b0c9a171a6bec6110d3217122e8c5d1016919fe371867e9af708d41234cf5846a09d2304c60919ea089a6bcc235048934be0698d2e8bab175437085b49aef0dc40604d758dbe1822300c6d70c0135ce36b85b69ad7019c6b54d7180ca02d46aa81308c831b943204d6f8c16356c1144d6d809e33826b5c03b00e9170637085c09ad311cc69ec54b1a7a1a826b0c08500ce06046b081ed0bfe354e370860a9aa3354c30045fd80ce35822d6c04d009e05ba2d1c5fd0c0a168c2d685b30cbe35426b3c5cd016916a605a85c90b9a168c2d485b30cb635466a880789acb1b5c32d4d638c0a1a6432f4d618302071a096c075000604b2115c22b0169357e04a8d5d844e17046adc6e10c3d35660478d5786d603022efc6d70bbd35562ef8d538dae1732115c5d10456188e2d686229aa3001c1644d2f8112059c69745db8dbe176a698c075016a34c42d94d4f8d8a17ba67bccf7044d35360b8812c9a971b7c2fe45eb8dc217aa6a4c18703f5195e36f86569a8f1b842e541538116054a6a2c0e5026517862f086c50c05350e09680751a83176c36f85b29a7f1b842ea4d3d8dca1b320fbc08d03ed33a60478ce89a7716b43024d398c0a02d42d685d082ab022c0aa4d37830207120aac0ed02a934d611380b51a671874698c6df0b9134be02a80a29a5b06d41284d2b8116055268fcd1f0c8134a60c781910abd349e0a3815a9a4b1b64313c6e30c4d348e185834e87bb15b416183dc9a43062c01a46318dca18c234dc67f0dc61a6a68fc6e50c4934761d383c69a3704ac13046d18da2152a68cc5f30d031b6c340468f81e6157a2d8c5b10d1e102a349c6930d3e192268bc67d1a2b1b94347486f828e21ba689c54b0d221b6c3684d11848e16be31685af0d0a0f1a687c46b0abd34361238d0b8be618a636d86289a130eac206446b805e00c42354d078ae204ac1ef4d058856144c15883488743143c213830b06910e5e1cb80bb0741340e1d283c49a03007401882b899f70de467d4cff87ea0fcc07b4cfd849e03a408b4cd78512335a67dc3e9089133e6047837305120c62128c56704a133de2fe8cf58dbe1872679c0bb02f133c636285e099df0b54252c4a5095e157a676c0bd017e00d20c5c1890316157a675c07106e60b4a674c3750631339e1be80c099cb0dbc224439386ae0e4a671c0d702f1338606b8cdf80d601fa66ec0e50231336e1b7839e99b315cc2bc84e699af023c1b9831099ab0db4669c07105020b52668c36d073d333e03580d900fd33361b682d2835706ec0d58034999710bc2c74cc9831a07d2351c6e30d45331e25d8cc2998b0ec41d98034998706340e84cc1886a0eac2054cbf870a32ea65ec3870716277a65dc2c305e1) (q (ReplayFast.packedGroup 6 0x361611a827297db0c8c04b414597da051460e4cb986da0e6265bc0d3073d16de2db8078987b0a0415c4c0d80660aea5b7c5610b1d2c9e1ed813095571a7c6c94a498c96152a51dc02f0379204e08481a50069182634c8522858b142422d84690379005e1628017028a18240c08a3b10262d1409e8d451631204e0c08a3b1a8a37b2304c1450302005c51d82c51026182251dc0cb043602146e64813960604fc5a24609828a032c0398181043602143048de703fa08045818ded168a35ac09985b3003a03bc6e78d4b04a6071443481e104ca120c23e8509102528de215858e90d304cc01781bd03c21394241847d0a1221a2162c017019605140c08085058a378c0658073030228ec09c813f179229240f78c0d00ae36f40b580d3146d28f60c581bc9477032c5c081ef027a2dbc5b08a3b00ae36f40b580d3019601cc0c08a37810a18242c781fd014e0d0c57145df9ae601e222bc37b19a50b16069845700ae0b1451b81fd1a5e028c0b585df1a7616ec6b58aab147630ea2efc05701a628dc0fe80a302d6029c6978d9b0112177c1a1858f0ac6377451e4aab819635ac03a803f1715177e10d85fd1b36032c55585df0b76188c29f822c95c704cc6e7851306922ad624281e08bbf35ac51d85df16c12aae571806d026632dc6e78513090a0d2251bc0cb18790b161d4818100ce086c0428dd31b7a2e040ab82c488af01cc0ed43a98196086c0ff8ab4858b03846b5803b0b6616d46a58d750b4234fc0e285fd03e2115c08181050ade09c46bc83a90b56189200bc145002e0b1406180c714ca35445a28b271b0a35b458142c5830202146f482c514c9005e0698017019e01fc51b8aeb1ba629e45678d851556015c6de816b1b96163a65bccb70932125c6588deb1971005e0698017028a01fc51b8dd314f207bc55580571b7a05ac6ed81fd014e2b3c09d8a911ba228dc2ef4ddf8a7608b22efc133026e03c40778dcf07e2144c2af847f0691005e0a280170186031c2ef8a651aa2377a6f0c27b0591377e0638b27168a37b46c28d451605177e00b81450bbe37845678d9b1522351451b8dbd02d6163c1088dde9bc337846e98a789bc32aac6c28ace9b9708441a180a695c732446cd8be28c1b15ec2cc45df809a030c66f4017828a378400b42c58402182200bc18100ce086c0428de914ca080436381ed0926183430885df0b8a372c6a28a9102e2038c09785d107b20b141aa8ae305b609e41408017008a2b6a6e5ca651b96379453c4def8c0618f41354de981ae35446f44ded968a366c58c4deb86f603026f4c1811bcf02140f7860904022c9a6f2c041012937860a28de1030202146f1cd2f03fa18226b7c21b1ade07b26f0c14500fe29e45678d851556366c5488ddb03fa377e02b80d3014605ac0538a370b1e144c6eecdcf0265376e0c08dd9810a18226e7c02f01de094c0de4d9b84b236942f08d4c9afb121415e4d398d1a1b3261ec21b010a089c3048621000a2ffe6b9807496e71214597c28105792ad60bf803d03da366c03a443b8a22085a1c0c04302fe02546be81ec83df02140ff8c3c828b10ec59780c7040230fc5ff814516e6056402080950b8635cc6dd8ab500ea04fc6144145965e35b455a803900c6031c100821b010a089c69c86210c3e18740ab8d730b82354c03c809903de051434f8381187236be06d81789b47350403a4c3f818e08040428c3d82fe182261dcbaf0b1d0a1e14382850abd2ebe02b8211068e029a522c1730d3d10ee03f8ab5185236bc6d18bff185200ec065813f00ea16ec31185b51a7e038410d8dbd02ae05ac081824108762ebc0368133005e015c0698089148a08b4113858f187e07f461e8483037910ee01d813f019601d407085bb0c4616cc2f485db00c6086c0428171025e1a7c0a583d9080a10ec1168c3b19ca14fc61c4daf9b0a368e6e98b728c6318c43124d999b323676108858e9b33034c6e780a69b0b086c0ff80471ac305fc12181ed033a17ec3064d5f843a031c02182051a7135460288cde9a8735ac6e98b7699ef019c67b46098436182269cc0811abd1b8e03386e299df019c6a846e580e233ba370c04f19bd1b7e0678dae8db7021c6a145a380d2168a36bc0cd1b451b560408d848da710bc0bc46d1885a05e2365c3591b311b260408d9c8d8f08846b0407980c601e203ac06300e901ee031807a80ef018c03b41c580ce071204cc081013107b604281ec8297020c0a542c980d20b2204ac08101290bfe04382fe858f01a416342cd80d20b32165c0690595072603381c8839b019c0e641cb80ce072a098c065026104be032812e85fb021c17e4301810e0c0204bc081012d1b161c4832483e302140f84303810e0c0a0f7c08503dd1b0636d86d08d631b6c358468b8db61a2a352c6db0d4918ee36b863a8bf71b5c2fd45d78dae175a34fc6df1a71168636f85a08ccb1b7c360464f8dbe1992325c64f0c9518be327862e8c37193c30d45f78c9e17da346c69f0d191a1634f86848ce31a7c33846638d3e198a2fac69f0be91aee36586ba8cdf1b2c33746a78d961a9a2d5c6e50b551ade37286b68d5b1b94356464d8c9a1b2235ac64d0d6919ee326867a8cab193432a46998d321b1a359c6990d6518fe34c863e8d2f1b1434b463d8d8a18f22d2c6e10b49194637086508bf31b842fc454b8daa) (ReplayFast.packedGroup 6 0x6c41094e65846603ec1234e638466091a730c0b702f1397e22984729cb3023c04584251cb1346e2b88d1a9cbb091c72dc62f0d0d39661d784208947128c2af4e578112023410b4e5583ce09dc2778b778d76191a3edcb770fb5394e35384709ca3023c0458e4f876a110c21147d58b3a166c3ea463f8c7e16ea726c5670b1d392e1cf834e9c9300e403b8d830d9118c62b5823904ca091c31882609c8f01640534e45832606542af4e43810a086c2e84e4180ce05f42d04e3f86c609fc24f82cc9c7b021c1b0869e9c772e0c1758b7c9c730dec16c4e37830e07d271ac4d709a62712719c4cd09a213244df4e3188a611d23c7ce310ece0a7c3c74e3185420a6c3bc4e2f863e0c7457f4e2d86f61662259c0db01a62c12146c3e9051a166425982d4984713ac6114e2b80720c7c04b4e2988120bf2713cd8d07212ffe5ff85c29c4b360c04a4e23811a0302710c50f0a09387e06580749c3b03cc70dc4431a5517562ea81049c3300f401f8b55175e2d7270bc0f31a55196e2d285b48c17019432d41eb8436089c30581ea9c2b086c0bf81ff03d9384e1b38495059138461f78e0f81da04d2706c3e91c170de416c4e0386e6380a704c45108e5381e1d283c69ad311446b44e05876a1072090c0e702a1046e090801d0235380e14482d4857f11c435286b8856f0adc01082be9c03016419b8283057137fe31782449bfb19fc35184710a8a0f126fdc3af07ad37e615883d69bef06d412b4df58562123a6f9cd1f1af537c622d85029bdf109c185841a9bdb020c0438dc3074e1a4434083c69bd7194433a4de982220f5a6f3c45f08ba00d23f3c3af08351f2e3f387ca9bcb04040ae4de38c36082a6eec6410be1376e11a82768fcf167c3f34dd1830e07e26e4c087010237226e2c087010a37126e4c389064d371622984f29b870e9c2084dbd80ce197c6b28d3b1ace00340e34db3810e0d8c34f4db18112034c0604da9884e10826ccc28105a5362e02c80a49ac3170432c4b3f819a03140658b3e9a9b0b246d580789a87036c6d84d338bb616fa63ec4610a0531ee01f82e1059236ac03b4c79809a029263ac0ed026511062208c71876a106a631c0ed02a1317e079815098bb039c0b0815098b3032402283230131314e648825917c531162868dc2984707fc0bf8d6e981311a46e44c0389260b625fbc42d0b1d2fce146828b0abd2fc61b682d497d3013c6674bc186f60b525bdc02902652dde2cf87f496d70a041f78ccc967b00e4175832300ee2cde6c180969647143c2844ae38a5a1662563c45b09112af600d8cde8d8f01b4060460f818a00e403a4381823204840748250852f09ec163414587b204d200bc01717e6319c14b8145158e04f409f8bc11a8a2dea0a2cc67184605140618c450442183a0a2cc4500fe2cf46118221028a338214bc01717e6308c6338381158e31146cd8bc104420a5c06180af019a031463c8b3d01122a7463e86c718ea127c2fe86070c9a149a363c36d196d0a5e0c080830442019c3638b3d007201d42d985b51aea170469f81ed040635146048b7b01c205642d08105012e09e41e0831b052e31c402f82b88d8f01b40c0822100ce022406986c709262af463d8ce715c631f424f8c74957b034c044808302e62af41aa80c0957b172c34f8d530b6607b403a81fd007634bc5bd46c784421b1c2fe81fd1a7634bc2dd8b7b007601d254ec06d1aed0e0606b8017188a308c1108c670702183e03f8b3d019231e46998c71008a35b466f8b7b00a230241018d608703005c6228c2317e6035c110807f167a337c0a2c04f00a22dec60481590701005e00b8c49028a183c55e813d027e2eec6a28b76948f0a1c15e460f9892183c5dd8a3f81ae21a6099801d19bd183e09d8d6d16ed0b1612c8d4c828b005c0a280c3018e032c59b860f157905160a2801717e228fc5238b37153a05cc62f8c49157a08746d98bbb058a00746c442c598922af401c80750b6a34fc2e085b31a9608746d98bbb10d207140bd801102fa300c1628d8b16ed0b1655e803902b2040c04a824103fa06f40f08483090a375c1628c5318ba0bac41a4a9d98922af401c80750b6608746d98bbb0106019c34f8b23003a2a7409a4b2380ce08740418c49157a00e403a85b30d3e0d546a585e91b662eec43481c5039600442498a9d026a00c407282db16ee31640ac835906ca052c62e8c5f080a339254eca9d18be0d946e24a9d87ea31641b3859718c521a655e803900ea16ec31185b51a7e31240998d4501ba2ddc0ac8103048621a46014a47802e05145f88a3f043a312455e8db317762a745238d431ba636f42d985b50b762ddc0ab816b1a9634fc31180e10076040c1208243180621a40e2817b1b312b8e1bc8dda90d309041328da910d12a760418067006e015402b805900ea2ddc6018c530b6a03840be82431a7e17e42d281070532068251fc01718922fc403f8b3719c200dc027805116ee300c0708159040a090c1d4c0950206175c2e14017828a060400b8201018e376200bc01716462fdc1d480d31ba62dac09f860f15390ea600b8b231ba6005c591814517ee01fc54e83a917d2015c0698181043a2dac6b585b31a9635d46d281ed04b207f45ce80a3014e05ac571816b147e37426edc3f505b1373614083e91b970de41694d939bde36921c0c2030701))) (q (ReplayFast.packedGroup 6 0xaf4036806b00c2138c3b886e90e761da43bc877b038607043bf838d07061e3c5458acb024e049414c478f80e201b40358259152a2a3c2cb849f152d1dc61c5806d00d61e9c3a787dd05470a7c565825915190a6615182991a8d1cfe12e871b0cb213940138019057a1cfc3a5c7730b3e1dfa39fc07105ca0bac63f80270032326c09e807100da2f645e982e509c61dec2cb849f17b5196638d825d0ac201bc0368027004600641fe83d90e9619643b8813f027a2d5c5d5811905721cfc665477180de009c00c8c9b1849196606680b900e201bc03682eb007e1dc45d48c2702720d6413d8b71058e05e40b3865902ae2cac2e08bec8ee300fc17580cd00e201bc036813d175a01e41ac827b0e9b16cc32b82c68e9701bc035807100da008c00c8ab3155e2a141ac813b14da047408c816702ae05a452c8e4d01921cfc55882dd04f6011419182c71ac2025a39fc0270032120415e47358cf60e3c2cf83908e3715cc2c3470381fe0f2a380c6fd07161c0a302c27b18f5178638d8e08839b18141144131839a178409846f5827e04e45e546ed80320094289851703791a76214858e893703fc624844d9cb635ea12ec25d09360fe42b98587017e02e4038806f00da138c1cf869d089a30dc5ef82590dd91a7605f80b9073e01c4036806b02f2344434e8bdf027a2b9234ec06d00d61a74161874d0256098c5498735027e044c5b1469d80de01b43bd873b188204ac2cb8bb1093e2f9a24dc25d07f215cc2c380bf017201c4036806b09c60e7c5e58c8915a2113409c8b8307aa320c170876d02561cea226c7010de20b0c37a425d8ae6161c05f80b900de01b403580270032138c272839f057a34dc12e844d15262adc56e82590e761cfc14f874a889b01c4037806d027a2f945d88bdf17ae0b8439d859718a5097605f80b9073e01c4037806d00d62f2c6448c2b15a2320c3c782e10ed21dcc39d877b0ee211342b7825d09360e9c360869c9a6f1c0c2cf86fc9937139415e478f80d62b440388c89017e320c170876909c613943bd878f093e0e842988c9a9a231edc2cf87b098d715b469c83dc98a701c4036806b004e006412c8a9317be2f9c24f84e5057a2f5c17084e30ef53106037806d189a310464b825917c9313605f80b9073d312607f8e06987316e432e82e5058e001c03b4c1f843a1b8a096c13d0259168e2d181c6983b03240b9815908122fb469b87f6977b05f45ddc225038d2dee1c785df8bbe19da598c357063a0bf415286530cd12cb6230850a963b0cdc3fec28306211fde07081590295105e20b8d2a8fd705c407181308fb701940ba85d08f9f0edc3dfc2910abd1106213830508811ef61bb84fd05220c4a3dcc6b70c491ed62b587ab8b3a166c4a447a38ffa024c3fb44758af21662124c29f07961a0c34386a70c5e11d42a382488f430a7c3cfc45308e1150e2a085431a211e661da841b1c060fda3c6c30b06a11e26265845108e21e1e19287778ce21aa215fc453057e13b23b7c23d021a09523b1c51d08aa13b23aec5170142085a397c05901511c965578c2505c2309a390cc1b185213ac618471d88a611cc38dcdff0d551c66044808d0df306b4109469b989e2d2c1008c6c873b0e743ae859f0ec511e609f8bc4883f1184294850a873b1f543ed875116f602f405b8089005a006c7378b31073a398423c86f91ca239dc1cc82b90d361e7c3bb87bd0f1a0e9c14d83c5083e19f468a840b063e39e461a870d84b2320a34dcb7b0ea239bc598839d1cc211e42cf87ab0df22dec3a88e6f16620e7473084791cee39442cf87830b3e1efc3c983a7070a0a6c1e2869b08991be659887b888f302f4044808d0116396421683f902de1c6c2248113163a1be43978263189a0804635441f962a2d0412c8b2c873b2cc405e80b7011e0224016801b011610cc1ce8e591ca2107c73d871b0f6a1c343cc842705720e643c3876f01260a6c1c28b4c873b02dc0bc8e6f0ea22dec05e80b7011a11e421787a1073a1e8c38c871d0f7a1efc3c481e707122ef460f825918951c6605e80b7073a023c3e787210e4a1c641c482fb18a630e23e7c08f011a079c3e78bbb1892096460e47cf85f61e342cf87928f471f3c2cf87ea8f4311e42c68b3116f6023c04685090ae610cc05e87b90ab20a341fb4479966215cc2c384c5086639bc3a8823916f602f405b808f011200b400d808d011605bc07c8e7d1c9631142cc852908f21ee466f82d507ee076c1d181970f4239c43de47a188121e8432282748f431a9434083c70f4638243d047b98f6a167c3dc4e4b8ac2163c05e80b7011e02242728519073e392c1ea834a9cfb15842c78e6f017a023c046808b002e13a42b985990b0e14c423c84df1c96146273dc08f011610a420f4e799cf22c6c18e8b149cf30c7c1908bd69ceb09645594b319cc20f6405e85730b0e39d4224859908f213de1ec83fc88f315840478089005200ac045842d02de163c59883cf07aa044c1a5823f0abe13dc23c85189cef10bc7254e759cb20ff2737c02b03a239bc739c5750b0d39c62cf87be966302f405b839e963b2d2458e8259166139be01584e303a1392e05e80b7011e0224016801b1cde02f405b808f0112144c7254e6f873e0af41a547518e92167c3a84bef83ce2fba366c6cd1cdb1a141e24e6b88e639a6353862a9ccf) (q (ReplayFast.packedGroup 6 0x185604080850336082c30a86b71b8a167c3c5850f0f991cce39b859f0e6534de29f8326992b167c39b4c7b89c639ca63cc45b0a1a122a2d1c3770a0214c223cc4790b4531362218e049877016c08f4a2d89aa133c26c8a2c979f0b941764bbb898e135426989c6937b270471989bc8e2f00e438b441781ea105a5d5c0d118f12a961d7841c946b119401a47d7850233323bdc27d063a0bf23bcc4ab17811db60c681f88e2f031471280748deb04fc03a46f180960ba423782a68ddb00ec70f46eb830a0742373c05319bd169e10e82051aba314a2d2c49f17750e0e0368c7b05c20b945eb425f88560f5a106c2dd15d9041e0b180a480c30e9c1e24047880a1122012c779020e01ac106806d004a2a2c1728c4d0de900963bc8107027200940358779020e08341c182dd189a2b42012c06f00d6041c3bc8139155e31345688025154a05f43788047004e006403082b905760f4424086e680c3041c3bc813906361bac06f820d017201ac030817902ae10bc3738347066a297c56780c9012e09fc2d340258032009c083877902721bc424282bb06361db41e8806b04be297c064820d06b2011c0378aaf01be009437385170a1e0cd40fc8acf1576088413f85a5158208046db46e780d6041c3bc8139146a163a12fc06b020e1de409c8a350172097a023c06b020e1de409c8a3501720104024804714be2b2c552825f8dda30ea083c20d0ef201b403581071516037c6268ad106b2097c0ba83db158201ac0368a8b00de2abc10e80cf0dcd097e083806b041a313456882dd15961bc417187170e8a04943eb806b15a601b4545806f155e01c412f85830db2165c2ca86a315ae127c3e48bab09851696037806b155e018401286670b82169417f8abb09d207e40fe8099018e2b02083c1070196031410682e518d235f459d46ed804e00641a28d46820f1de401d8075041a0b9c1728779007602fc05c807100de01b403080250b6616d432785c1020e1dec6178bcf1932037c1cc831b065a0d0464a8b4b06be09fc17f80990b4a13a40fe81f9189d041e2da8d39189a041c3bc820d05ca01b45e580df1a7e170401d80270046006469b82b91a9a0f045a381051a22055c3764d3780460c6c19b8b47012e055c0ac86ed82a22fe2083c779041a0b940368bcb01be01bc61585b51a7e16cc01d8061004e0064648808704fe39042d28c0f18961db424283c107a20aec082810702ae090469b86ed069d35ae0ba83db025d34e610682e105ca3134641420d9a7201c43bc806d178e04e46268c89019a01bc613806b00c200946fc8c8b02ea0d6c632821d1ad616cc34f80850102311c5a181db041a07d26fccd390ef201b40388bc70272313464484330e2e1bf26a6c0b9004e006405282b902ae35326bec0bf196d35861a3858e85db358417582ed1969358664f82ef194535361e081049a8f0f4415c4d3980e201ac5664d378172006410680a28b4b02140c085a49a2301040ac8104983b012460e4c9b8ab20f5a643c40308022f9621583ad07ad1de605f80b9073e1de45f2807100d62b3456582dd15a1088610e822098f701b40358a8d17cf0b745494b8985c62e22110c22115711de65f382eb0ef1314e102809897cf2f9c5f2807118fd1b7636e8c4097cf0b943bccbe500e21de23d3c3d50f4d2f96626807100d62f941ea8a7316fe0b945c14be597ca1e9c5c14be597ce01ac1728be497cf01c45f34c418f6a160a5f3c7a716fd2f963d38a728007032c10e869f0c1616cc001807497b7060437145fd844217f25d8c5f90c3d2bae575832114cd1e9e0138019057a0ae428987a68fa31f5c2cd87d097570a54227847b08e21f125c4c2df15b92d5e22c848a8f4f008c00c811d0f1f04643bfc56719951df628b858e8ef71dec17682e119191dee63f82e7190d1de66268c890ee30b84641476d804e00646be4769875a1d9e2158df88eab0c2c28147178716049438b473f82fa307a39dc27f05f91ca60cd84768e2f16743f846eb80d6020404386eb14be0cdc56746e78dce182a380c65915991bc6038806b159a0b8c56a4479802a00146a6425d807e01dc15386510b69049612e812508f11ba622884708cb30b941758c7e88f31c04378438d884e39321c1c06d00d62b2c09d8a8c85470bac09c847883870b941758b88838329dc16e8a74824b0974038806d024a07040e182e505d60a8c09f813d16be0f545e942a380e201b45e38c7f02720f545bf41c3838204941fc871b04ba158405f806d0ee61cec3b6812b09ca1de40e18bcd08920ebc212858f05460e0c3b383890efd0e0e394806d0dda145c5d1819b0e2d0a8e2c7838302260a8a1c1c0b902f10a8e0368027003200941eb8257057606b428787550e2e07e43be829983ce2eda0e1c73b0ee602fc05c806d027e098c27187290ef61dfc1c487670856393428785310efa14745b3811302f10706092825d017201c4037806d00d607045598aaf150a04ec53683d502f22ac408982dd0e52098c39d41c1824a0fe438d806d00d6070439d876d02562a2c271878f0ef5070609283f90e3609740e0838b0f6e1d3c095807100da01ac54a8a8f09c6165c54b849f0fc90706038806d00d61d143d8812b151e0b0c27187c8824b1c6c036806b004e006432c84e50e7e0af409287450ee61e7415187c4824b009c00c825d09ca) (ReplayFast.packedGroup 6 0xf1c68c8d269e3f141466484c29e3b022404783509e37380c5f883489e3315542ab80f681a3034405344b98972157a1e4c3a707913c5e1d783b31a553c5602e811c98870edc14941bb91ee018447f41ab837606aa103c1e7040d30e61588352980315f461c4b33988630041028b329e27023c7894efb829e3bea399c0450e653c4e14180349e23037c0974f0f86f60fda147c28f0621190e1d386cc880f190c367840704e931de1bc82d498e72b2463982e118ed3c367588420835706ac1f8810904a53c2e14083f09e1303c42af4f07821200d2782c2350d990fc611d823d00690f9e1f883e70abd3bfe1da8efe9e070dbc1cc400380ce000a780c11304ad32ee1c38cba81d703a4075855e98cf319c18f8b3a9dff10a420d4efd846a08cc48c4efb877a107277cc8f3070a23b277bc38b1926261a774c0291dd10cc6198858e9deb2f5c54682e517a53bce0cd88ae8e2f081438b4ef185020b5a276c45309d936461bb8d909ddf07846a881dc9ddb132c5184eeb9dbe094246cc2a111b13ba600d811d1d152f3e28e8bce9dcf23440cd89148d131a240304ed78ae23aea507c4cb18f6283a75dc453033608cc76b48d9853e264a40ec2a1053e261a408c81d11b2099c4084e319c62091267ccebb19f13b962be855f146b118c51a4ee385560f5a756c4331d593b862bd84009dbf06940d98034943b28742cf8a2e9dbb193c2df4edb888e166276cc1b304a934de69b8ed298ab31543544e319cd238c262ac68500c11a2662a8e308b6316c435043df848e1a241ef424981fe092276bc5ab0d42397a6c8c08f1b213b5633186a89da7114c2774eb783361c722f3c6270bcd0efe01983be9d4b3adc7524ed189963822767c19b1c493b36354866305e93b2e14382ba9d070eac21a8e831b013b26150806118aa11da763c2a11cd90c961c383249d8b03fc6f44ec38a3610cc70c4ec186fa112275fc3b71ab932ce6598cc09d7b10d44264ebb86ea0c5275cc5870aee0ff275bc6910d02018275acea300b205ba683c3ab086a341a759c5570b0d312607f8c489d630dd41894e979d2e2432757c59d1d293ab628d8598942b3ab4505859f14293ab62ce859b14113aae07f8d1c9d5303fc42d4ea788b21232752c3a708193a8e0b78ea181a6029a74fc01f00660ae249bc56b0ad224da74ec3890716239274dc3151d330dd41bb8e189d2f167c48a4e958b36242a749c4550a3a13ba748c8eb09b2242a747c3ad1ab93a3605d84489d17022c044816e99f333e46544d4d9a9a0d4265bccb706a13a26158828306253a1e13282691035324e1c48385135d2d266498c8506422d2268bc3a30a92345c1eb4e8586f60b4a344c6270d113a0e348868b1a0d3a06141831699671a2c3484ca982660fda576cca919660b84576481d84ca09a440e4e7f8466098c1224d0d846603ec1318d0d02b939f602e82ba9cf7117c0d3848a9cef15f42af4e73884a0ebc738c05f00b60f5a737c3a71cdd39b6736879e9cdf0a7c3d08e6d9cda1aa2730c4c50e3539762b78d129c971a6432f498f85420a7c4c74e4181fe0f1a71ac05f057937f61508dfc9c67034c05146b38d66197a6dbcdb70d51236e2b488da9c4b08cc1224e1f8122057a624ce5d189138662b985989bff1ddc3cf4df980ae02a23dfc28f0f7d37c626285869bd3091c6db862c9bc708cc1254ddf80ae02926edce690495373e0d882149b6f1a141e54d038542340a6bec28906e60c4a6aec57b0abd353618c836b06a5351e21582b31bd134de35c86a50f3d27de073811693e327dc2cf859b13e127de4f7859d13ed347e01880210239345e07c82469a230a4418c4c5b9a3e361262ac6850d5119fe36c86270cfe091c2a483c698a706c410c4c398772157a1e2c3a71b86345c1e24bed819e2aaa5e7c2c309411b0636086b909e52e2607f81010ff12dee0c681fa967b06bc10c45e1898e1782598c0cd16f50a361f6828c902700ec70c47e98366204a3efc0e51b9d1f4e0668c388f9b09f45984789853a1e223e3c0cf1bbd1b7e1ae86de8f230dfc5e746f580761bd23c6c0e11a211e2e0218c528f030b9c5c4477b884e1e323bac4c91c691cce0648bec8e47032459e46d580721b52364c3570ef518662638e088c2b031436444f18a1a37c2194cc5b18aa0b8455f42098652082428687df0e6618540408087010a1444391819b041613c430c476380ae06f23b0c31506260ebc14183d68d7b127c23c43298e6608243f486150636020c04286bd0e4614643b08329046a191c13b46bd8fd21af430a4737810602146ed4329810e020404286170cde1aec105832909e6065c14a844f08aa123427087ca8e3f16743e946bd810e020428a87df1b8a1af4278c67106520a743c042098e6608242cf84f08d7f066c10544f18c2a021c04080850f9a1444286871f0f8e066c10586190ce20ca414e877484131854104808709e237143b187cb0f1615e428a873709be161a278c615010e020435e8671064e0e1c6e487748413021c04080850f2213c435f86bd0c3619c469b82088f23020404287910a7208223c8c087010218643388537064d185630a85130f22166c3ca8d3989ca1c6a30ac6150fbe1e2e2cf87c68c2b020404286150f161e4428787e90e4637140cd8de30d7d1e2e28b87908e6f166c39346158c2a167c38f85170f15)))) (q (q (ReplayFast.packedGroup 6 0x2c2c7d18afa8d67033c29e83948b6f3e8c21c8b0889bb0b9416e8a510897375457f44399b2a112a007c2e506ce1b2c6cb82cb001e2c0c21c85b7160d125624a8aff1f220b7c70986b309b92f6e0428bda9f4f01446674fa5802a16927a5cfa316122aac0ec8a509557033c11282e50d791b0e10e80670dc608ac0bd818103fa07d457c45c989260de403884bb09562bdc584821d14b6350c0608b0501ae294417785c90ccb3da458145c9810e0d5c2e445b786b22aac36186651aca19cc164861304f60c6c2db8afe9557087c29d83590a4916de1ba808f1e961064579817115e201b47d18b090182035c225c5b714a1003e007821f0a76033c1ac80690ba62aac33d864d072a148c18d827f160609e42748eb108962c1a7d1c7c7092a087c29d83590c3a19942924da195f6087c29d8359019e0b942db8b091f46197c2dd8da11c253e8e24a86990a4916de10f80cf05ca1af457b853b03aa2bd401e85b69b2b087c29d80cf03ae076457b8af5093e2ef43008d949f4305cc1f58b069adf14ec6b74f9f8a6a2bea254c49f04f60d9c16644a38952128a7b7c3ad1edd3e761f683e50abd35be0678d6e9f371bac0f14b0d961a080c0ff8b12961b2c341008ba09787032c0668bc29f3338bc5c64b919f322e441908b049f330c8c18e8b028bbf00fc06685df1d6539260628e488ceb0c7475984eb0cea199c17f4f9780ba047a759c31d1d6535fe6bf83909f2b004c1634f1d91ae22b40cd894295c30b9416e8ae09cef0eb473b4e5588aa051c72a4e678226399a2d7c3a70b5e092a733c42d1d15314e2898c5299970e9c07e83c698a710ac1588f1c96db145462941eb97062db45bc8b75019e07aa52dc7d514b52cb628b8cca9547023c0468b2c9543155c2ad84be8e331c641ce42ed898a0b9c1764a5d817a39641fc844894b72a84733839c94af296c5518a5703fe2972551c20104062a8a733c089011a399a7c9c0b715793e4657a846f15fd2ae63208cf49543131438d87e30fea13543c24a5b94b62a841028ab89ecb15e42308f649f1f0ed4211434f9c062fc41a74da9806600c411f44898a26122264dc42b0562326c6fa43bb80620eec0a88da89f1b02340478c449f17110c3064f898b3e21727c3c0df02ea04ba787cf0f0b313e1620c84488eef0cac3bb84769f07151c1224f619ec2215a6d5c07b1b561dca69ecd3d08e13e062cd88149eff26842cd89a2813b027410c4f7d8b82025a7bdc159012d3de60668f269eef0c7c5984f758b3e26ea7b9c1331ee300bc0e840b5819e02d27b7cbc107ed3db611a81e704ed3dae2158bb29ec3216c63d8f6097ef15945fb4f6987d233aa7b3ce4503f1329627482fb062e32927b2c529097d303600f8c0c9ec70154054448b836214542454f618b3621727afc5291c312f3e1be837518f92ec62bc85290981089e2678bce833b018c0328069151d05fe065821b02fe00f40ff82271762067279bc0cb0a7a3cda7aec565084a163a068c58d042d013602680d08b630e9c22982a108e20bec2d844918a2612427adc42d07ad1af61b386bc9eb3031403c4f57853a11c27aac02f022d3d4e01682ba9ea300e404a40e381c604ba7a7c0eb022d3d36071814a9e970dd43fe4f498402086c1134f479c8a07d27a2c27f06be0b227a1c03900ed3d061728b5e9e77007479d4f3f80620074287850d057509d611c82749e7b099440a4b21810a020c59040b5843e02d20f5c17f03fe07aa79dc03105753ce60198031047e0a1a43ec87b0b3621f269ac085043607fc69a4f37843608b279ac6550b8d137e22c84df09153cce1b9828905b53cc624b8bbd0c0e1ad426e4f2f801e00543714d579aae108420e848d05063ac237ec50d0df92eb622c8bac9e5b01fc0ed4f2b861636a2794c1011cc53bee2128c4c839b032c0e680789d670d5c1c84e0980be06f26d6c1b51d6609426c7cc7507ed355e2ac841d08420a447584cab8af616642218c8d86ea0c425d9c50f16dd2eb6270848a964f31ec2728cc303b92a96067835b1a692a16320827494db017c78947d188863bfa349c69308191f2624f849719191f1604580db1aad184e0678dac801314ec06784eb04460d5c04180090c9a148a004c6130ba600240f647b180c6363a3d3c31d0de11e7612c8da48ee70d7c13f82c6832b07dc0fa81950a051d160ba8b268dfb116c282465b884a2a921c1c501062502fe1708caa804f0ed4013401980321f42013c44307ed009632d8078803302fc092843300e201bc036806b004600643b98025004e0e0c3d8857707f20fdc3ce83a30aba1bf409d813d14da0f1c08e868304a234b42c38c7b0d4e065c3e284c51c121f22013c0bf00e201bc036806b150a2eb4173802717650e0e3b98025017e0494038806f00d60f6c559813d0df902fe3a280bf04b23bea05fc6fd017e02e4038806d00d61c6c3b9839f004a009c5ef8a8f05d604fc5e987a716bd009e05f80b9073e1dcc27187c909ca009c00c838305860af41fc87b09df700943b947d386b21f4a3e3c21f0f8d37d62898df48f17031c3c5477b8a1e1dea71fc4291df533de0728134869b07a467b434b869a16341a54d63893e38fc6b181ca9e4f0bac01f80768c07180c2dc8075000a071a792c1ad04a13c8e11e82529aef036c6bb4f219a4e342c6bd4305860a106a68cc3a701fa) (q (ReplayFast.packedGroup 6 0x8c0a680c1018616a457b806701da2bcc04180ef09720f6467f8b0702e610240c885ce81e300a4011814d0182030c2d48af700ce03b4579808301e203bc25c8031005e28e42c985970abe2c1c0b982c916060d8420485cf0ba61a5c336843f07b20c0c0fd8af917b6124c298430389d2118418182db04fe2c02164c4fd1aed05362d48af718061b2c57c818106aa019c0768af3010603c409184b901ba10f4580837906e60dec583842316062c2c0b9840909d617442e986e30592053469d866d092e36946ca8b091bee13944808631142510f654e8b050b522bdc60186cb15f20d5403380ed15e6020c25c852116160df41bb8b07160605cc20485cf0d2e10f2290c18106aa03b457984b9003a169424f860717b619840b98521160e09fc1ba8b02953b300c3658af906aa02ec2d48af701da2bcc25c802906da2a741b78b0116162c1c24f817317b5300e0068ce714a11b2e1aa85a915ee03b457984b90d9605cc583837d06f20dbc0068b0b16022c14528849f09ba11e2365c3550b522bdc03380ed15e6020c25c801d0ba2359c2e98d3b1aca19b46018b0b1c8a0dcc1b58b01160a127c7d2852181761b2c2904e4581da2bcc04184b906aa16a457b80670ba619b4601802f059207ea290ccdf14a10b265818b0b06aa020c25c80670ba619b46b38d650ba21a6427484f11b2a1024583837906de2c04582849f04fe1484164838705fd36561aa8031003a0c0c180827d06360aec57f4c0386aa00bc1bd837d06ee2c045838b03081209fc6014d7786320c4c213841c8b2316442af4225844a368452845a981e203bc0178a3903a216a458084b7896e12f42af45a981e203bc01781d101da2bcc25c800d14a216a4673c0cb15f5300e7d683028b5300345288a39096a2c2c1b38493010604dc2be855f094e2c241738fa10b5112e625c8ce7161600bc601852903a1339e10f8afa897300bc0fd8af904362bea25ac4b50971300e57b821d15f513fe2c984ff0abd2ef62cc85530a05064634b843e831f2ef451c818f03223e725dec03305ad2af606685f890d30b7414b47a79c8a07ea3a2caff0d6b0cb41cd4665819617e60068a508a6b15fc20044db98062c021b4c36706d20d8c5808665160d0b2e1ed82ca892b0e7c582444b9b322bfa21cc0cd0f610b6e1bd82da85bf075c0ea84ad14a22bec57a803d05be2c041728e130b6635d40078afb0a6213a470a8cc315f10b7e01e84ad06fe0dec66982df15fe13a41758e130b6635d43278e1515f2168c5818b91086f0d5c13e82fe85bf0dec298422583ae06fe57d8fa31611067e1ed801199b62c1a006c437001a2c2406b8af7037e37540088b01044a33846a88af9004200dc57a8f9103022f0424985fd0bfe17e40cf81ff15f500466738b071baa2bfc0df8af7001a2c2452d80d700d6126416f827b06ca0b246b2867700222bc43638d7706ee2c145818afb019e14f4759401195ee003458484991baa2bfc16f827b19ce2c1c1b282c90cbe34ec32e8cf10022072612c8afc802307240088744837f3754585843915fe00345848af7092e035c6dd8af51f2206fc5de82df05d2181c5808b050d6a0db426d83990afe321a21cc00d1f3e2c220dfcaf51f223cc2006c00d160210e4585843715ee2bec0df83710b6e2c1221bc49501ae01ac0e981d715ea2c2452d843701822c0429a8371160a1e9c22545359b2a333c582449580d6006c028805315ea2bfc0eb8afb161210dc580827b0f4e2c146bb8b0b0a6a125221bc06b01ae296c060836d160a0dec585853306e62c0c6ea8aff069638bc1748990801b00340df439397e60b52112c37b01ae01ac71141bf81ae01ac55e80c0801b3eac1b9836d06f20d5403580d702622c2c57d822503b22bd40be81bf00ce2c0c0438b07160a033c29d8dd515fe38bc00681c50bfe181c30086670cf6359c3648437072504c63bc837b005a0302006c0d715ee2bf412c886915e1002e005800d0261307e0428181183d2fb629d8bec9f730fa45834fb787b63ed62cb8b069e1303bc7844fb382662bc27d8c3d907b612a27d7c657198e330c5808493095a0b2c1738b08845314ec1144fad89d207ea7d4c0af01620d641ab835b06ba2c045818b0716163ccc2e48afa99cf375457f8fa91602035c66d8b0500d633846a8801b15ea1e9c584843919ce2c2a7d4ce0d07d238f663d84008b6f0874067837d06ee2c1c581808706b201a426e85b71aca359c6f5c17502e62bc463a8af28b6f09fc6f582c909322c22007c4dd00d22bec067803d00f216cc32b800f15ee08745558b0b06fa0ddc5838b031c7a1dcc0ba817307b22bc47078af2801f137457d80cf007a01e42de867b0b66195c00784931b422c2c1be8377160e2c0c3b983db1ee62bc2007c355019e365c5818377161614ec0078394895304d4578443995f612a46678439160912a606b86e715fe16dc0288af51f5612a424f865f1a762ef22dbc3d90b6e3eb457845b787b63ea4583836f15f616dc5824fad826a00746678b0508722bea6f5c27f06be1dcc1648deb1616127c7d5c1d715ed37ae1ec8deb1f5204dc5784fa987b2035c1ed8b071baa05e422483fd085a37ea6f5c3d906fa2c1c1ed8af1026a007467047a784f6137452d8d9515f6033c29e8fa906ee2c0c7598deb0f4d3ea606b806b0181384e06680789b2b) (ReplayFast.packedGroup 6 0xe6c18d8301080a05240144145801e2c041b6812700e22bec0088af7043a19940a28bdb0591051657d801115ee087433281291606021c0068a5100c6049c2e9866d161636cc30e800f16020db424982d504f2073a094c00f16020a241b6812700e22bec0088af70cca388c57c8ccd1c06124c60f83ef1ed22bc40ba8b06824f0d540938b0706b61252093c369161602c40078b0115f619941f485c91c71008e181800f8016003c0588022801f002c7d9800f00220532078c00b024e3eca007c0f1001e2c140068a5115f619940088af7043a067c07b8b0b08f20b8457f81450252358c581836b0d6904a600583d9025212a20a2c01115ee003c582819f001a294457d821d0396352c2d986070cc203c4332800b00ea001c16683d9026a2bc40ba8dd7160d03c6005802380460514078419f893e067a078c0f106be0d9458181bf160d03c60078b0515f6004457b821d0cca03c40cf41bf801e2c141b7800d14a206fc1708744837f003c5828afb00222bdc10e800d14a2199435e819e8047003c5828023033f03dc585402395f6004457b8af1001e2c1410e866506ce067c078400f85822bec0088af7043a003452886651556003c1728359161611e4249802315f20234060806d15e208b40df80630d3e359c3d885cd0b661804002807d02560712011c01115ee00345288afb15562c2c160800f001608941168af10d8e022c5798173004508b60ba8fb4844b004457b8181010a0d640068a5105ca2bec10e866500c6002c34f8d670b9a16cc30083d900fa071409584a8831f188c3e3401180de063c5828d59160608940088b00844b063c582806f06da03040168a5b161212c45f84011831e2c14008818f160a2bec00580f716160fd410f827f06be021c332800d14a2018c0058d671aca08947d882cc844b087c3328087001a294403185d30cda36cc30e81cf843e08b428e839706360bfa0c7c06f15f6063c5848a5b0182073c1658b011f460d8c0e841cf801a29445848afb0cca002c1178b0109760de41b982d116162c1c58181cf026a108c112422f892600345288afb0a7a19947d18b0b06ee14ac5818d970cbe188c79b822f15f207f43b6418f831e2c040068a511b420b7c585418f8962063c0e8442382ea2bc21bec2e51c250c0e580800b1aa905f61ac82dd1bc1003e5808af706062bd40be800f1616169430086210f8d0c0e10e8069157a0d540058f4b16160ddc1be8b03160e021c13f84dd06050fd60ba8fb2801f16dc0078a5086c72c2c1bb8b0306fa2c1c26e827f010e01a455e83550016063457c821b060737ac6b38d651f620b1a165cafb0a7a19941bd837316162c0c0e88185031a2bd46118af8844b0bbc0318087043e0d545f687b11c5e00dc1408cec8393116c24741bf8b46021c581412d82a22bca033c0db00cd03de1bf84b300cd02be140877880cf0dc41cf40299a562bca011cd89160d002e0338b0701ee002c58080af15ee019c58384b9004600a4006859714a22c2c6a18b0509ba1af2057c067160e165c0338b07015e2bcc07a80f3005e28e42ca855f03a22c2c0058b01025a129c0df419186ea3e12096c067160e008c0148d43160903de011802901862af4060836f1609019e0578af3086600bc0338af703a228e407a80f3096a11d2033cafb00ce17e2078c49f01e1019e332806715e212e40ba812d15f903c66de8f2f059902be0338af1015e2bdc0e4800b1602008c014819115f619940788b0b00ce2bc40b8808300162c0425c80dd1f6e35c2078cc0300162c041b380af15ee127c0338af102e2020c03284b90ba2174c69d866101ee2bec07885a514a2005400282cd025634c207bc00b16020d9c0338af102e212e404180af15ee127c67740af9ee2050c601806715e205c4041800b1602019425c80f7161602bc006836703aa294434f8afd15ea16cc09e85e281ef0894582802300520dc407b42259806124c0338af102e2020c0058b0100ca12e41ac82250ba62c2c33084ad16120b8c1658fb483230d541ac80f789660302057cf19154212fc2ac80f68017019c5788065015e28e40c8800b15ee0c0c57981710972020c2588b0909762c2c25e8493004600a47cf85990a4a0de432680c10186174a181c0f301ea12da005c06715e2072400540af8bf2019c57880af025f04f457e40af815e02c41aa81910926019c57884b901ba00c416983d9025e33c43018af709760da458542c99c462be20c8c00b00ce2bc401781d1029b072457b400b80ce2bc425c80dd0062002c1aa837906e60db45838b03160a05d40438abd1ae20f6416b800b06f22c1c0338af106aa05d41b68b05157a12e41b98b03010e01942e886991a760dec5858493029a2c2425881cb15ed053629985248017002c58284b3073d002e01882d31f722af401882d509260b4c1dc83d900ce2bc425c80dd147205d41ad8d710106002c5798af701e612da078c665093e1cfc57a8f4b1f4e2c12033c0ed15e600c40a681911602019c0b98b0707ea0b4a033c0290046053406084b301e22c2c57d853b06ba030c2d48af701da2bcc04186c303222c040338b0309260fbc799419181e22c2c0148023029a03042d48af709720642033c0f1161600a4011814d018216a457b84b900ce2c040c8c0c3001a12cc26e86bd14a1019e0a6803105a603c458583630052))) (q (ReplayFast.packedGroup 6 0x2540ac8bf902a203cc129470188c23e7204ac201018e2e0c0208bcb01be02542e185d7020636ec03140578dda015c71946ed84ae36ec0ab8b8304822b4401d86e31796018c06f81030bb216e43768c688dc7094c11e81328db706b412b46cb810a086c6b346c78b3e22fa361c5a71b3e1dca0a4c2a11b6e052235ec3770ff91ad626584511ead1a6614a8d168d2f08bc2614693875610d4635466d8a5231f200dc01b1ea519960a383a70d2609d232fc05f16e5068e0d181af006911362268d1c8c9b2a1433e407d80fa21aa318cc5f1a1e0542245c45b09ca122a309c6130c0118765bd82128c271ef420d46079cb60da2301ce5b049518061da8c4d18be35722ffc79907d6318c70245e3876a110c7c58efb0af6149463183f70f3214a46be45518aae15442f145fd888e38b22fcc59d0b3627fa2f3c5570bc715743d345d382a210822e8c5570b31173e2cf89e485e33b5417845cd87160e1c4ea43f588c20fd2171c2e315c117262b28e7687770c1c1dd45b7818e3d222d4c35d0c25169e1af873a8b4b0c7421b45a386b221a2094c57d0251164e2158ee28a9711845d84533818a3d0a295c0391eb1149621287e6833f059c0cf45238a1a2b1a290c081164114062728dac89df031c2d344dd89aa283a26dc01d0fbd0a2e140828b07ad12fe1b68db4897b034c6c5410781a6041a25dc05b1a41038e0b880e2897308047a844b780b20a0c19b82ba896b106467444b38a023742258c701191112a676a8cbe894f24242cf8912892f0e1424acf57053a3b3223cc51717ed11ce22c8df48897394c341443f8a2a373a21ec1010795108e2398e6906d1104e2228ae287eb14a463e850b0a2233221bec0ef047d0b061ea82c085670acc5868b10828304ac0a0411d80ba0f54680811c86d308d4125436783a2076a0e4c50d039104be097850486c7110c1da8dee86c301141528f35012d0cae0cd86a30c4e3e0c239401180221564795430387d604da179c4510ada152a16fc52f0b310b460388f0a85972b7418f8ada859339e45ea42c180ba347c15e42b381222c345cf820517690a260488201166508be5f982d2845b007c017811884570174523422586c238a20f8c37d06b21d320e7c05b00ae05ba0e5c1e71d25071e2778b7704e507162888b6e837f0a742658dff0655067e06980550149050607d82630282179c73141819dee324c4eb4003800628b40c084d709a228aa0c0ca2d030228ba0c6c50f0ea906062368a2d1dd905b601981f4829b12342ad825482930a8423841458566097a097c1e504e504b633182f28253118c16784be824f00c4010811681ef03f407f887281e303c407e80ff10e903c644580fb11f102e646888cb071222ea059c08f06ea030203ec89f01f62452031c06316c62f2c09f8a9280c7018c53d813d1705018e09d813915a100f6230845b09cd00de11a819b1eda079c35f8159049500a6080844d0795008e26b847680230c2c591400f81aa028a006c25104ae03a402a816d014a10ac08c400b8a2a06c45d6400588122742001c9bd0eea2eec4e6400180022bec10d8af9043e2c2c10e8af701660044578800d14a2000c58080050b663edc7d74005801e12cc0068a5115f6000c58082e500222bc4061812f00f9000e000821b15f2087c585821d198e2bda000c00f0002000c58084b31f520d6c7dc4003801e0d64259400180222bc40068a51025e003c000801115e205c4579800b02ee0542000c00115ee000c57d800f0186003452880631a6200dc01f803d15fe008c57a4003801628e4042808701062be45818af3031a07d45bd8d2b0a22104c2c74001801a29440088af1025e000401485b28003003c061800d14a201d40028001000500a62ed801115e2003c005817715fa0b140964005801e004457884b302ea2c1c061800d14a23c9c03e8aff09ba3734580400395f60044578800f018602ec0068a5100c61a7c6b38d31000616cc300800507b201f40e382c309b5008e0c2800f017202dc0068a510016074424980351e260a0458181d516021b6c5844011801604ca007c00b001e2c0407b801106f22c1c0ba8af1024e04d2008c00f1602004457b802315e201c47118af9005216cc6a5879d15f900a60938029160a003c580800d14a203c4225412781ee003c580812715e205d47dc4127801e0fbc58040f780522c14093800f160201c457d801115ee08740068a510cca03dc57c812915fe00fc17587b1010e2c0c1b98e228253003c580828101ee2be40078b0100e2388c0148b05024e003c5808afb00222bdc332837b06e62c2c581853b010e04a416b84930d8504a657d801115ee0874332800d14a2018c093800f16020dcc58180870ba619340148b0506f62c2c29d822b03fa03dc57c8a390a4613a41f283ed1ecd03de0148b05024e003c5808afb00222bdc10e800d14a21994031808517b6390c6b384930d3235cc0788aff0502380c5e08b03161613ac29d852281e300fc1758e12805303dc0078b0106da01c40068a5115f6004457b8665028a388c57c80290926335457f803f025219a46b9860100ea03c46d24129801e2c041b6802909260b5413c812916062c2c0388e2315f213ac0938da705fd00a60948b031616003c580836d00e205147118af909d6004457b8181024e2bec10e800b0bfa17fc6a9866703e2) (q (ReplayFast.packedGroup 6 0x131411c82bf110a10bc5d983fd039e2722206c561165a221468c8836877f10343db8291077e09c422688e9116620bc11a80ff0336092c31586a70c321272226c40d05220efc138844d0993167c418444d874e1324226859f11d5113607f82630899132645488d3033603fc3038e40877f03d43db840d052209c41df88d8893b31ec4d643bf893a0efa15fc147057d12761d38573073a1c6c262842f17660ff420f82390b3e22d44db81cf83ce39b413982950c8a073c3408a0e883f167c49141cf80321dfc217825304ae156c11d823d1c2e073c01a817702de030419d85fd188510363db80f5052223642b08b2d077f0efc205c59f11050efe0a3859f124620c415fc2390c9a332a148c59f12b5081e1038e5e851f27247af89c48447166c3c84207840e1aaa07ac0f51365055600c8177018103d64d082f902aa03d43f282fb05420e9c03086830cfa1aec68a84ed1d86102a07ac2f901ea05544cf898f18f627242ca89c282ab29047bf80f502aa15e411187f105420a444d789c9139a0e9c229828f0b021a243668197046208d412888ec851f0bec150828e8523268c07a87f10522134c7ba429185420a4417d879f057e14dc3c342918b36272a147c5b11d5a0afa111c95f12ba25644b08963074e134c76341558fe20a8414789af139227344e283a7099103d64d987e513420be4150822305220efc2b9815502860e9c030867d1a2a10342198e190a5a34ac01880f505aa0fdc1fe43bf8ae615847af8461082e385c2af429184460a4429484610af2166420b8d2b1c2e00c42af8c8d0b12140a148ca411efe000c3f8828f054226bc24e89c4851f2704150861b18aa268a111c9b30446156414782910b1a142404685030a5a260a148c22305220a3c20f854f038a13ec70c81f507c600bc1df44fb89f6163a148c2230aba15642aa854f052214a4293854b07ea130c3568bf307e627fa2a5c555082a1662293cf650a96335c1fa429194820a447bf428f8aaa0a3c20a8ae28523088c00187dd07461fc41508291139a27142b484511a7a08e449242238f6e31ec4d987b70446149c4cd899d0ed6255c4cb85730b1616344c1852d1d32141c70c8f47088e248447389950472192c1d582f291cf141c28181e50ab6361479288e68a4f1edc17c82a10a4e26bc4e280610d061a9c73086e88a4f23643db852705f1260e00c80c1103b05dc21847b7852219c63c889cc8523167c2cd89ba8447088c17b84030ac215cc74c83110522157c1188c7b0ce2261c4c1898b131a0e9c228858f09f23864219891f1cba102a362c19b0202108a338c7e505ee1edc4d589af135a207430d86a90ce21b144d447b785ee0e9c17c82a10f6e271422886cd0ade24923dbc2a100c21a0c353866f0c361edc4da49c18b36271a2cacc550c35088e2ca8223083e26ce4c8859f1311107e20f89a1935e23662cf89a8883f107c17c85270fcb26842cf89988a4f15cc1508527138a018434186a71be21ba2293c0610d061a9c30d859f1369127662a86e885f326fc138c59f1365088e2ca8a41083e0adc4e0800309ce1fc47bf84e9074e0a8462b88d917f6329c17c87dd04e2165c2858caf089e119c1118d3d18ee328c24e85271e891f764b1859d12b5149e72585268b2b1f942c485111e8e15e42b98cd90b2a1f74520c9930b3626423eec7dd138326bc4d1c59b13611f7600182b711b21f744d1859b1341268e15087f091b332b4653840917f51fc64e0859b137d1f9615b87f103ea06540c985970a5213fc2b087e48fe3071415b858f0a9a140c2cb85290fcb000c2738a4d1482293c5258409135620744cb47dd934623644e044fd8ae60ebc2b28e190cb6149427e8c5f0abd1ede4e286c513191d7e00c8c088e9f0064775474b884e371a356c52908e916ae2138988894300640878f0685972a2454181db1a6a330c54342279e1204d2092c2cb14c101c61708c3480df1154113406d84f60a92035ca731536297c5658acf183a2b4a00cc0190b3e1d3c2ce87f10ae60494219875f0472386428d871b098a1d2c038806f00da01ac63d81db09ca1f940cb87dd0ade114476886a10d5a16ac25083a305860fdc3db43df825608cc1ef4a51884a37ea522c08701062e7251cc51517ed28be0558076945b044c7ad8a2b8aba094a509cd27028e2ae42f84a0f81f2347230dc451098e11c201bc6a10d56190430d862f006d27fe2bc803d0a5211d46e584c28f2316744dc42e38f22226205fc2e315de02fc65a47918b3e227a171c79105c62ba24ebc59f130127564bd89d18b3625e24dec239046a235a489c31f0c2924264c084d512c5240604580c090d314ec0678c22840f186c10341ff83fe2c923f3c51316ad1f7e503806113d51f1e477859b11d91ec62cd89c4887b10f408086028f3b2d3c6588321193d105620a8375051d19d629d80cf0ce91e662ce8a1a8eeb0c7400246dd8d4e1b721caccc507ad0b2673c82c916320c8c5f1435d86ba14ec1ca476d98763e5c2474325853a0c923aac51108d207cc282474d82ea2a921c1c37707051d160418a448e7f248c4a282c312751cee6028b290402302a376cd870b0513262648e6c8753159451b40f381e21fec0808814812b0104063820101c205641d4405784a608f4099809504ae06b402b409584ae06b46348e37168e2e0c37682411896) (ReplayFast.packedGroup 6 0x2a045488049026310243e641259026033403c85b50ca204945e2813f16b90496152806d04fa2f72056c0f5005610b47458177000a15942c78f5b068e05bc1438573081a030422284f91c2e157c63d846a801328ac1ca4005801210cc1cb802b01ea0fe40028cf71ada067c0bb811301f20f5452e80ab01823a64222809f130a261c48f88e5075615c413183de813f0b24053813d004b027c012831f063a2d02012cc8106462d12004c397005603d421683f9000a33dc6b6819f18ba05dc089810b01f215942c78e190e360f541e781310156067400485190a5a181a004c71b098a03d432d85730aca07f40e287a71d36084c2908197031608fc2af81d5089e00241648025027a029e0928aeb063a0c8c5324025969205d4012809f968e32441908c82804b319c552821d0436306a004c98b12aa108c472400581ea00ac21681a907660ebc27c807f079a0ec42ac83971d160fe42b2858f078205dc09a8d2b01823a640558063000a165c0048519014e142c00f81f48013055c0fe809f0422083c01a817b004a002409e813b14de29fc5388a7909d635ba004c0ad15ae2a6c5678abb158205c400440ad819a012c5c08b7516f202b45c34025804a07a45448a9115062a5c4348a8683d3033409f8b6116b22d6c5b380ad89d63762012cbc9177e2f445d18869176d001607a807f072e018c74c8355085a3a2c1fc85650b1e055c1e08e1906f614b4297819d0a3207f404f8211041e00d40bd8025000a04f409d8a7514fa29ac53c877514ed02ae2648836800b001405580cb019a31a2055c04b170207ac5ba8b8516f22e0c0438dd903d21d32002cad115a62b345678acb063a001454d404b81be00ec03c81390ba900960ce8a450ba202ac0128b5d16b22d545b28b6314d22d6c5a9804b02e6086c21c4025804a0b2a055c0ad01562f0c5498a95154a2a22165cb93172e2a045ca824302fd00960ce80e105962a545f08bd9007609ec01242cb82e60b2c09f8831105a10d441745d1977e2f345e58ba317322edc06781731a6906a67ad8f3b085a3a2c2b28177035205bc1438d2b088a17fa143c5730aca38640608e990a5a14bc309846b0d1d06a60bb85730b1e01645d782bb050e095c6d4402b81ea06a42e883cf0055181e1ce80c0805703d40d485d10802159408981770c0e042c1ea802b088e375c1a5808f0181181e07a81a90ba210b42b2877d1a5d00ae2bd8d450055174621685650b1e143c74585d11eb610041a383350af605bc3e881771a56385c2af846b01820b7e2bd844705bd174621685650b1e0ebc1d984f9068e321a27ccd2b02dd06a607a842d0aca163c0d4851909f2042c0888401075a18c43af8d5d02ee0304223852d0ba113e6200842d0aca163c1d68f5b1e7e3ad469587d109f23e2a0d4cee101ea181c1e78607035210040bb80f5021615946a2802b088e0554318c7d50f0900ae1fb85fd051a3e74060802b047d181e77086068c271494695460781ea10b42b2858f0a22184c07a842d0c62181c1eb463181ea10b4318816f1e7634aa318c1a901ea159404f8602835303d421685650b1e14443188ee1035118c60898613885a10043e88f8b06ee1d820d4c0f5022610b4309816f1a56385c0d4876e8c2703d4089842d0aca163c10882568c0f0eb420046039e720aea1cace670226351c2c9825587e2094a0dcc5590aba1a5a0d4ce67022610b42b28b2d037206a47658018845b08b412a401980320e522ffc019120112ee00c84ba834700640d140b3803202ca2d8c019146916ae00c8ee4826300640984595803229b22c5c0191bcd162600c87c48b03006478941ab803206aa1f8c01907e1153e00c8ede8a9700647114527803236c227dc0191a85134e00c87e8818300640604035803200d21dec01919890e862338ebe871b05441de86308543110c293428f8af617fa07ac7e501ea0a3c3db857309a613ec4df838d1392114c38d8427093a22dc4e481e7124a08e415082730a96269a1c6c30b06c6143c209866d134e0e341d089c5074a23b414a84510ada3c1227dc0f50f6e0a3c27d84d30e361314138859f0a9d0e86287830b084e32dc1d0454f884e127445a888305f20c2c287866d071a26d447584510d8913ee07a87b7051e103427d871b054213dc4d3454b874a15c452444fb8f6e03d41478427093a103426982710b3e0be2150c4270ae60a8217cc8b5136e114c0f389230472071c28e853685430ed422184411f16313429884ab1b1d0a3e3f287b701ea0a3c22182f90e3613144d982a109f6269c68186830d4e1ba463d89c489f70a842cf84fb0d061a9c30d853798f626d2147c7b701ea0ff4293854b051e16ac2cf8990851f03d43db83fd0a4e0be4150871b098a14dc2cf8837110a03f40a483cb0a8a1a0c353828e8a6f20c444180fd0292114c22885368a970ed470c85610c25149e1da8e190ae610a471f85270fa114de4da8f5f136d149e5b7813309f235f41fb428f9d8e1ba414744fb9a0613b62cf89a489a70a444b0449d8a2e2dba226c3a701fe180c72043bf84d2099440b41cf88c23c7a07ac7e50f6e03d41df81cf137d10362178bb2839f26bc4b0840d116e15cc41b81cf11da08d407f819b0b0e092c262862508461904227845308a227244e2850f0a5204ba0e7c83712c226bc20688b7074e1e0c2b9871b124a))))) (q (q (q (ReplayFast.packedGroup 6 0xa7c6db87a08ebf167c500474f8256252a1b8c3710bdd1d2e1c289e48cb3196416e8aca8933323c618849919391be666d80670b311b96519859f144d19d633a82568d8731ec28086c30b3e27b2361c0050d86167c50c46c3853e167c42c8895143e03f430dcdb70c35111e5e88bcb0a762efa1efcc5305620f7a183c3af0d860a0c210414f888e3134183814f00691b3e06680768d9b114c69e46c5883e2eb20a2c14504a51b0e1d78f0d0cb506ae5168e67055e06aa360cc9b1bea1a66088810b0b151a5e13d81f081e711ac6ae40f181e603c442444ef842a08646618f2c881737d4629840b1935010e02184ee851b164c14641458aba05121aec0cf06b912e606284b88bfb098c73245938af617f227ec45d09f90ec61d885928d1f05a41e9811a8943101465241f185ca07c2037c56d00dd06ae0d584a08ceb01741c0463199ee3c8c09a457d8db606b42be83810aa318c42a8455589c23a9a29fc4e10a7d06e62aa81b8813b145c04e457d80aa013c30e81da8aa31b6c0d68f01022a154430e80d30149130e2be855b09860fc22a8cf25035a076c03f85510df1179e17c831302420cea14cc299035a159c36d82510c62179c0cf86f88bf30a7c14e883a874b0a7c49442cb874a3b1a115c56704563b645234299893e1c64165823d026607dc2cd86750b3a17e442d88c9144a25244bc812b04ce0a6233ac5790e320b2c11e81330476153c0fb859b059e0e342218e1b0cea1674147885b119228944a489791412051c1338bee89870b3c261454f850e153c12b4675875a044c7ad842d1cce095401880210506164c751864d8fa234aa0a2c23b050e05141f842cb8af20ecc2b3825104a6157c0d982ca876715741d983b10e9d18c628b8567035a3c942f3821486e30dbc1b88474851f166c14746138a2e28da303c36f06e216622efc233123517567cd81e08ba303ec790452f9122231450c8a051caa285a26cc56b11b50f7e2ac83df0b15135e62f812104a5095625081b3034a0952268c3b51c7e32a2250c25104ae043c1f8425589420952266c7a3103108b611d822c809708e40254395872a0852152c1011bd1002e152800b0f6213343c842a58016134426c82a48447034c10b400b8016088a246c5170751053622c848c8017135c005814c841723741348822829b135c24f820b14b605346fb8d2d055e08ec143420b898a135c24f8459091a13642bf820b0b3a3a44148852f032e3a9c200842d08b215941d682df1aba3a24223811d1c2e3ad2105c4c509ae127c22c848d09b216744648949144a27744bc8e910522216c44b81e71cca024c3158d0d0c2e050c0a3820b1412065c1d784251aad04962b2812485db0bb43c08ad905d22b922d8c05d023114fe0da87e68a6f1674485452f9292232451289791c4a142e0f38c5a89af136426b879889fb0ab424444eb8afe0ffa264c6fd188a128e2968310893f15fc201448d85621222223c44318e105360da814c88730ecc20fc1b7034e00d20a6ca5b098a12340a6840b88ba117c14343df82163d6a1cacddf042d0ad615a858a871b0eb41fb433b8cb60dd417c4195832a141a17cc3af084a174c073842085e73bfc6318f8e85b7013c1eb4287822a0a1a165c10d0b610ace26b8004854b16745104291921609a442d428f8b3a225a143c10d006909c629780c08033042c00c42118b361e620f5c3b70b5507a65f986e481eb10942f184008097079c360400583d203d43db80050422221441b804b11da05041fc89a6809703d43db8211106e001444289b90f0607a42b9856512c21c6c1fc8137134e07ac09589af075e10947ae804b088a165c0608c7b1c16034c13887a7071a108437c88b70a320acc1dd83350a9e04341eb427198f627143a581c5132222dc7a3809305662c7c58b81d5093e2c3a108c4c901ea1edc1fc827103d208442cf88eb02822692138c1e901ea1edc00285650e360fe409b827104220a4414383af084a012c22284c90b3e15cc4d2812b051e22d417c8bb3072e26240498527162614fc58d428f838a1e9c29386f8850f0fe42cf8239134a26a40a383ab04ea192c179853684230014205404b875e15cc2b28e1909fa196c025838c83d7051c74141e9883e24920d4c6990d9d062e35086b71da504c628783a8824b0eb42d5404b98be128a015c443051d002622380c0800b002401580f5085a001424e83d5081a05dc62e8dd30096375c52e80b5869602b674c80c08097386432d8d910c0e0dc41a5400981ea00ac2b98005001210b41fc849d081a0c6c2b2858f02ae0f040bb80ad074615641d783b3079a3c5c11384f903ee181c19d834300fe1c6c1aa84c50316018c0988cfb0b2e0674092804b035204ec5358a71016a29fa0d4ca9b15822b5c05ac08302e202d2025c0cd009604f45c38b7916fa2e0429d85de824b04945468a8f15122a4454b8a8704fe19d2098c0f500560014206842d093a0fe42b98009015a0e8c1d7871b098a062c1d984f900fe15942c78343067605dc3038559044e3c5c1e683b10636055c1e08e190a5e0b6c098418b906620344168817106a3b5c3ff413180c6062c0f481a902622b2c09d8a74835329f409d8ad2826304c45358a77035229e2098c13b00922a6c0988ace83d30334025813d17022e145b48b7f035310241ed86c2831704945348a8d152a) (q (ReplayFast.packedGroup 6 0x15dc2c3402b986a1c345eb401780120fda006c151002e015c0068427005500360188501006205441fc80570aee161c2628017001a01ac14a87990cea08ac0cb81a50462183c6798531000a16642198095015202e408681150b3e25f208ac59f0d1225c2054c0a912ed025604a811504e61914352868108ee04942cf894d141a27cc332889a824b1f7c50d8a190a3a14ba04ac0950d8e0494094859f118504a6344886f1d49049636188ce822b079c086c6c30fd102e62cf896c8153209c4b9887f0ed625aa04ac805115a22f446082bf10d9003624e81ad0a2e086404e800c80d7054401885770b0e015c2bf80170f0233cc6d7852703aa0d2c701812880af31ec018c4030062005c0a883ad0ace1c6415583ed190e043403580570976093c5f9406b859e02e2018c0170062015c0da861e80af0944205823b0ba500c600b87190556321c086811502a20eb42b382410a7e16ac05c84630476093c14983090afa0a640fc800506e234bc0bf87d4802f02a4092822d02a20fa41f785770b0e0fe42bf83970ace09042808c7b035a06cc0ea82b71c0637e467982d5006209e45f9811918be38dc2cc80050a6213a400b805700d60b141518e3a802f005c04a8063013e0d5c17f866b0c4616dc175813f027a2d7204ac63f012908b60a883e90aee161c1fc8257070200843bc8598824b049405481510aee161c1fc857f072e14040d681d5056e37e4094c52102a20f641208e3709ae001425880710f0e09ac12c826d0c6e176c6a587eb1b4a2a62092c0a902a20fe411688168173118c2e4823d0476153a054c40302a202a412b8df7034a174c12b81b30e32094c1f882cf047a155c05c81d50252165c099838c8173094c1f8823d02660eca054c1510ace049411d824f03b607441e980b9015215440f7c5110b1d02e62ad81150e320fc416783ad0aae0f5462180bb061a317c19d84f08153049412781db022a078c38c83f10ab605441cb84e1059e12b400283d518860904664811501520f540bf84b101823e2c061831509d207bc05c82c504ce22bc2cf88ac83df31cc19481ef182a1f14310c2e1182d049608681150e3205441288d2d024a187e0d285d389ce0bb2168c79905a101ae03580568a43351437144f199f200c418b44cd9c062f0427841c383862e341708b8e89870bac1728c6e8383070453d444997223e645c5441388c217220bfca5708260bac1728c6f18a205fc609441394ae31cc194817f0e750ef61a48e03017d0eee01882bc8767155c26182cf0b2e0e320a8c15107660ff473382ab14590ece0a8840107fa399c2168113145a20bc78081ab1e7616147268177175e13e436d8771082603020a2ce6702260512143c9cd13260e244dd426f906e20ac1c4883082a30ff40a880d70cb108863cc808f05060a1a0a8c4010e360544200419d8b3e254a0a8c3bd07fa05441ea825682a30ef43cc850107fa0eec7b582bb04f23cec00d83b3181a160463d8ef109d206b40ea80a90c62067479d857f0ace09041ea83d10b0a0e5c6798f4702a2174c2908449000a09bc02b880d099a0b945698ac114be2a2c55d8221105913366328c8b178e311c5a1821d10590b163c8885b070e20f2137c0170c76025403185b70f060c7c30f8620812b09bc31c86370cce176c162809506ae0c7c17f43bd88020ef4128823b102d0ef61fe83bb1ed6140463d81ad036606940ea839d01520ef4318828708ce15fc2b382410b0a0e5c679855f05b2093c0fa800509621e1c266863b02760704031482f8b0e155c1ea8252899b1e1c038826b04b213343d8480d901a2aba3ffc2590f0f3bd43c387fe905b08043a643bb8776094411d881708011ffe5f38a8e84d701c43d0826a877738f40da81b3034a0ff420087ff19e605e429880b7050e38642248f5d077614623ffc55107f90a1e1f882868f230e141c588408c7b10ac1a8460f856e0af4141850f08ce07d4284426b84de18f42dc826b0f22183c3ff43f58a220862186c0c1061a0fd240bcc7b06cd204e0e485811889203661382e51855083656f820d15cd0e961d2892c8fff00fc12c8b148fe3017415e478184a208ec1b3426b9b2609ac31e85b90c1e2cd41758b3880e301c43c047e990ce22744a889f512fe0afc50847e78b36167451247e5908e217c4288ec9107d08be257822e8fbb02fc00247d591a2167c46547cd9f1221aa3e2caa9155a0b745534781956e2ac416e8ab28c7f09bc31f878080e301c417582e5186501c60388c36800300ec01c80008f63298453382dd14c51e8e56182dd15890bb60e881e0817f0bb405f47a1827a1e1c77a479184de18f42dc80750c1e03345a782e116991e1e17582e117bd18ee3c885b90c7a09bc3d080628b6f16dc3c1461f9ae618ec3c8826f0f06018c06485b70c3e199c2e087a314f20d5c3c347a3827601047bd8a808f0f29e453e8e2914d516de3c3813b150e16dc54447a1827e04f47a0479980ba017c12b4791967e1e0437a813d1e82018a3c3ca6f0b6e29c23c1ca530276000204acac9153e2afc04a8a7a858b294c52c82c514a91e0659f860f0dea00023b8c3d5055637dc28c46599aa2337c08a8256896312c432c877115a10aae1ea8145855605123bfc513075111962cf894488c7156c2318465050f0a1c12947759c1638e470c476f870e12523b5c0fd0ec3) (ReplayFast.packedGroup 6 0x34c595407981b630ac616835b0956030c06b8aaf184200e403c8b310b7a0c8c33d8c2506ba1acc61880af185d12be557803901b630ac1ad8f770957036c61584ab185e0bbc2e944ab8b92036c05d84af0956035c2a644af8b9202ec2e785df184a334c25785988bbf036c61582eb0ba7035c55745cf81b630ac2e480bb1b9a0fa461282d305d600846708aae8b93036c06b880c8b6f142460d45ab87d62ea22a6caaf185620341758cd31849125e11a819b1cbe079c350864104e5110663d89ea831b145c3be8e5702ee1534118818c86c70d8c22084430981124628a8563036216ac24b84908b5713943bf8402892f163c1a2821882bf03ec0af85fc8833125c09f814886431064646422584fa0c841128edd012d15f648584c712090af61e682bc8acf007c7aa45598b1612221dfc53f0ab20efc49382631071156629f800d0f8d155628b84ee8aa314fc338454f98b635ea2a1c3a70d9914fe2b98537000913b627689a68a6f13942c3453185ca0006000807686fb06241be452f804a112409d82c88a432b3c5698409153514260c3800d0379141e2558e388a03031c365435786ae0c7436b43658c9e1b22198c5db0cae0f6c1b28f951ad50cbe197833089e7200c40082fb100d0eee00e83ba89c3382c71c859889b7326c02544d783aa0fd416844d3984e0d9461644d197062df416e8b7e85b7337c37382da89870d34194446b8ac611aa260c5311c310836576820d05ca0bac650422384460e52256c427093912a60d182128947158459644a18a2a158c2c742b583b2123a135c2b504d511ae2178dbe82bf342c0af443b828633d21b4c87101f6202a10ac14719e9070e28881c306d2065c10c8215012207940af8ddd1b09070e312862d0c8217d46c2815f03ca024421d41c183860702233cddb0c31118e113846b02690ec609383b0870304441c0446183361cea1dec59f10c90ece14e84a90d6900de0cd803687531144211432b9826305417287c482130424514874b1399045621581150c790c16217816e817f139c05f42df9b0614aa115c5290d5a0fa40e74023801a08ac011428f88da0012011c257004506a61d781a8829f15ec1d6814e835311141824023804606a4217849f0aca1df414742b389ce0ef212fc34b02ce097a147c02302ee127c2b281a9073a04c423680c10a6a15ec0048593071a04cc07782df01e506a6757823b0f6a16742cd8c410db20cac31386a3004615fc6fe88c913e21eac2168bf704661444512845303521e7a011c00d04ae008c115c46d0565043e294810e80470034011822b0a2e0ea4147422b9d5e08ac0cd859d07650a3e757857f051e0a4c4f8402388da0034011823b8b3a08ea01bc0371cbd008e159825700450ffe02d8a3b022d0fc611a85de876f30347044023800a09b40cb829d0dba008a136c04b0422012c159859d001a0edc743826d18810ede0068e948767166c4bc87b504ae1bb21c0c05314a1082e10582671e7a082a151c46d05450dc63f386e4860f1094183433b8aca3a3a032c0650e990c5621285e2861b003451e430986361282168c1d50c390b3e2bd8eda855739a439442a3853a0012137cda90f7d09ae2ac86991eb504f6216801d022213e2025c00d04ae1eac025851504d62fdc137404b84d604f4151826f085a15ac00682530ac63abc2cd859d0fce27744bc8a0911920bec0f3858f03ee0aac2aa8a2108aa012c27987b91a2d0aae740848118c10a8e135813d0afe05160a2840084df094c0068eaf0b3615fc137859d1d5227c209ec50d04d6158c34e8bf7027908ae2cd822a853323dc47888eb053606ea149c1010a8619fc2c14291870e3a744754287824e179a137c23304ca09bc12342778b3614dc3d5826518821b64147862704ca15fc79489f084df3494620426b801a094c1358257188109ae14786d90c4e0034135426d8db2189c147826b8b3a166c3d5885b0bfa242a12bc59d0b360a4209ec50d0392116c74f8d0104a204f40fa881284ab07ec10a4253898a31e4005425183ea1bf2127c5290df909067018bc10a0d08f604988d08477166c4ee418b8316397a118c52d018105162bd87d108860512116c94d0b3e250a115c59d1191088613b8dc303ca0bdc62241eb9446167c51841b58b3e246a0d9c9d712f506b62e789de835731cc26187a2834b0ed46ae419585862f1a0bfc0930eed05b671b850882a3128c284414f80123c3a0a2cd7d09a103ce1dc80f2827b008400f852d03ea0c4428440a3858a09ba007cd4d00aa003c051834901763442094c57b07fd0496728814e822b003c1a4410f8af211847108cc9098100c6233816d0061043625887ff00e1042665e82868173136c09940a99782380c0ca40958af614b476d403186122c8a00bc213043214443d3400d801a36ec0068d6d04ad003638c8017001a09540d680331e02025200bc0170a0200c2035c38b125d00c600680170356100a00bc00d002e094c08981510062003400b8253021e044c0848251073a05442b3806b0aee291c0bb816902ce1be45b784d3076e1f3c2af834b08ce1462035c56709ce07ac12a401780d6155c2ae839d001a054412a840302ee148405482d1002d02a62ad855d01823a642c98292812b205c201406b847608f40068151085a044c5168221028a193475a40579036167c41140318806))) (q (ReplayFast.packedGroup 6 0x10242ee8667060207ec390418980720174597828108d60ae2036c03900ba2cbc04580e70b160a0415c851300da10bc0b286c5069d01b602e8b2f05020ae4289806c82df039c0b0806d801a1db201cc039063601b201cc03918560f5461281390782005403c86e1155e00fc7bc85b50ca20a3c154413980f20bac3708aae80db00e46158015014500e61cb831b078200545f483d5155e309401f8039184e1c9403686550b7a02de03b80998196308201cc36d0bdd005603c817902ae04e40b0816917d605bc61280b7165606245578039018a0054615807919b60e7c616836b013105be00683d505820474201851316dd04e60c48aaf16e204e45d48015185602dc03c80ed82de0e5c0768304831302dc00a8c2b00f22fa40c3cccf003a05e40b7ccdb073e0e5c1b5842f02de34ac2928eff07f902de00a8c2b016e0d0c022816b1486163a05bc015072e30aa00ac015008b01e40bc4015808a309c1ac8069002a059c0b1816b16e22fac05b8aaf02722ea40c380c3184a09ec01d813707b207c20c3c173060630b2061caaf019a290c2c78079175e0d1c5fe8e47041e308469a8c1a816f01fc00a4045802a01fc00a837f00f2290c5578045016e2dc40cf8d2f0a2e030c19c858e818734bc0cf86d31b7102de05b8aae808b0054521804516e202de09c8ba907de04da022c19f068a358200ac015184a3754022404f819235fc04b4045802a30940f081db090a017c5578045165601e4027831b063e062415d404f8072384c2da85c10192370404b404586fe01e45218eef0dce2abc40681db0502197c1e683d516e204e45d481e907de011200acb2b019201e4191801505ba0bac1748c27155e30bc0ec8cdf17fa008461082050f161de42e28c310c46087c1144015802a2abc6108b2b0b920c8c2e186690cee18543c585a903fa08045fe8c311836061c25981f9185213a421b4045894a0b5a00acb2b016e0084028804f17fa2dc40618c2f08de0c8c02281930bf6194c37880150551064e2e18733026b055c671411f826a2ea2061c323008a30843c585c30b8e3594329867b0b5230c43bc8c2700da168c1e084f6816f01e466f4015802a03fc0d040af86460d8204cc225185101e605780bb0a4e2cac610822f0a9a170c05d85271656035c557803900f2036c61580c318b2244c04c8c2518520c6c3fe4079880a01e40c98beb01a62cac0ac8b7101ae02dc02d81da816f02bc202807903262fac0698b2b02b22dc407480b70cb6047a0c9c0af00f2055c62f4079816e02bc25580d31656035c5578079039a309c0c981e91752089c7a6821b17d5089e2e485ec8437308406b8aaf015e12ac62f82fd02c21b5409c8b7083d303bc6aa4193816e07346138c2d02e605d45f58e11175101e606b80d3165602dc6168079095e309c10d8c2883130a0c61440b783d202bc2ad85571486035c55782df184a02dc1138ba902722dc41ea83fc816f0b7c61280b7017630842938b2b01ae2abc05785570aba12ac06d8c2b148614cc2d98d7503120c6c18f8c2905060c847588beb09d20bf436a815916e203a402e80350976064c5fe8e151835062625585330b6a17040578e490f1607f40c442df8176149c59580d7155e3084057822f05bd06261008bfd183606240fa42df81b630ac19182de85fb02bc117c5570aba290c0fe8201045d07a606b83d903d2309406d8c2b155e0fa4613803f0d2d08be7a38c1a83d30f6405780db18560fa41f58c27175207a406b8aaf0fa633c40718e1d17d507a606b80af155e04e45b880e900ba0f540bb8118823f055c006811e815f035c0698b2b03d2309c55780af01b630ac1ac84ab018608bc29542d987b2168a117c7350b7902be0698aaf165612ac2e480db185630842558677015e07b61c48550815f0c6c0698b2b01b630ac057831f185210542558a4306ba30c43de859083d3308405780db1856290c05d81e9185e12ac29e855083d30fa41178e0a815f036c61580bb148630b41ad80af01ae149c5578b2b1842073461381ed05fa07a428382d9037212920f4c3ed07ca07a217ec4ab01b630ac0618c2f0a5614f471341ed815e073461380bb01b630ac2938b2b14860c6c18f8323185230946be8d990e02380a0e6c0bb01b630ac61685271656035c5578039184212ac17e8c290a020e240f68c31043e07346158323184a30840fe820504022ff460d805f0b9d140617e8c290176036c61585271656035c5578c2106b614040fe820504022ff460d84b31ba230c4274821f0a761b7c30486788a0302ec2938b2b01ae2abc16fc4ab05be185217ec0db1856308405d85271656035c557835b095609fc18f85011226170c2df8d650c9e1dcc21a82fc8a03036c615831f095607f4102820117fa306c6e884e905fe172433440af985a02bc61380d31656035c10d84af1851086e06b8aaf0072178c06d8c2b06b612ac59881ed9842035c557808100d2036c615835b0956030c05d831b0646179c6128c1b0506086c18984e903da354c30885cb0fb605cc2ef41ed8402086c03481ed1c2a05ec5fe85950b9214040b9817517d603b45d445e786360c8c1c182831849178e6188c21010201a406d8c2b06b612ac061821f06ba19cc34f874502ea177e5f585d398ea2ea22e7cab50a1117266b9852a8a9b35cc25580d3165614ac2e940af80f2) (q (ReplayFast.packedGroup 6 0x2bc3b940498082001c5b88aaf00d22ea406f80011852309c13f835f010e005440680671862014c61681751ad617742f286670cc20bfc166851f0132182a020c041155e01a45d48c2707b20f6c61680491bae2032024c00716e200ec0008c29184e09fc1af8015009230ac06680770b6616f432b864f0cf63d142d382ff01660e42024cc27000230a400a8ce5016210141a085a7165619a46b985328083001c5b88aaf007601a45d480df000230a4613835f002a30943928041009230b41ec80b71856339420285a70cd235cc03d40b7800230a41af80151ef203342d985bd0c0a193c33d85a50d923acc059c51d080a3b0461840b180f23c0a024c049052e02be32e866119e216f45178f1080d32ea40348c2b06360e5a034c31b000230a418f831d1656309402c84bd020e05ac5f58171000230a4613835f00d2375406140a5985a014e03c8cda80730de41cf400180f20004595803906d60ccc1cc40399856029401c8052812f101418c4039814a02bc05280b1002a00e46128097155e3de42d985db016502c60038b7101ba037c08f40a58072309400a80a50b663de404b8aae814b0f6401c8c250cae176c2d18c2707d205cc61640978002013e03f8b2a8003000402781350025013e1b585ee8003013c048800716e201e455780c5012e05645f5800106e617fa000caaf07b200e4612800716e200546138725000216cc32b85db052e02c42698f110b55025e55780c5000e2dc401c8c250092005403c801306d6025c3928da7016d025e009804f000e2dc401c8c25009212fc1f4831b185a025c6998172809f024401c800716e201e40278beb02b2004c0c380a519d61c92052c079000e00e40488b71009e2fac0ac8013030e2abc6128049002a02dc18d81de809f16247078ba9032230b40038b7101be00e461280151856013c029cceb184d013e16e8359008335ac1ed85e50cc20a5a01cc00716e200540208b2b007233ac61381cd1856004c064815917d63754557880d000216cc7078ba906620644616404180b201e419b80a51c8e0a0c15c8a39096d004e02781e11842013c557801300a6017c0038b71008203845f580df1752005424280e90daa07f410085b681d304647074053809e05ba020cc2b0192001c5b88041002a013c557805318522ffc7154053809e2abc0098c2b0192001c5b880410122005401c8ceb184e203429880b70b66176c0f68053185a35ac057c1371751014e00380150192024401c8ceb184e14c42de867b06b20a0c0c481910271013e07480139856024400a8c250e462abc00982dd184e014c675834b0589004e6158c250e66170c2eb8d65002a1c8c557800716e2010400983c1078602bc081804f184e014c1fe404f8e66170c3298d650b7e0c8c0408069009e09ec2d1817d054e16842b68199098e08dc6b440af800e2dc406f80e117522fac7088e0f05b2309a009c7330b86175c0648041015e004c0824139880a04e45f5404f86b2013a029c0c9000e2dc4020801507d20fbc6168ba902e6037c2ee85c11a7e1ccc04b8105184a0c6c1e080531879013e19182dd009d05ce0038b71002a0f641f78f87175105be5578bfd002a1c5c610403987b2001c5b8801500f205cc01c8f6907de30b45d481751e2233c42dc853302dd05ce0b98c2b039b0cb40e6417382e603a45574173819207c46138359000e2dc402083d9002a1f4c03b85d91a9e16cc2da86570b820b1c00981f917520fac616820517d605cc0ac878d0fee025c36a83c1080a0c6c0fe8e811d3e0adc35e8250840b0f6461381f1019200540038b71008201dc1ac85b30cae0b1c00985d303f300543e98cf1016701e46b580b3185907c61bf80790dce203201cc07903e21b9c01c41f186e6052a0f4c3ef1751052e03c85fe80732abc7b48ceb07b2001c5b8803b002a2fac0a5831b065a0cdc6158119165603245d481590072025a0a5ce03050633ac03c8cd70cb6381465c82b9056e1634615805f09be012c0844139800e2dc40ac80e10b6616d42f485c10272052a0efc00716e22fac0ac8aaf002a01e4612872318560dac1cc4139800e2dc40ac807902e630b41ba854b027107361b580790735068620487f683273de46c6835683130dd46468b1d06362cac064838e82df1b9c5574139983612e4610411987de2032074c0790dcd02de29980c5166d00fe05b8aae807334cc07140078072005403c8007184a1b8455783fd07b200fc6158f790b66195c2ed85a3184e0fbc5d480e317d605840bc403f81d200e41fe83d9000e309403c86e1155e00fc5218cd1184e02dc2d98657052e1dcc1aa8c29065e0e6205bc015016d03a603c86e1000e309403c81390e4a01b66688c2a800f00e41fe80790dce001c00a8397014630aa003c0e900722abc0038c2b067e01743c78f14800f00540368c2707b21f4c67880cd05ca0d64074805d0072001c08c866102ce16f42998b2a800f0c6c074806d184e017401c80150ee60b1c6148279000e380419a85810fe201dc595845f0b6a05bc2e08beb012e038c0ab8cdd175103a607480390776100c03c8a430aee1b84075847b08fe077a074c03907f901b602e803914862cbc14082b9063601b45f581890b6200bc07480e51752064c22c8c0101d615d41fd41938502005470182d705aa31dc22b84cd18520f641aa8c2d01c6) (ReplayFast.packedGroup 6 0x31ec4a289490c321aa433186a10d6e131c2288749013a248c0e58423128e04d443b8177081a03044958095053a03b449d413581f6206a096c385020a0e141c5812d18f62782096c00d07160e14479806903363b44355862f1cfe0b12067cb3f019e031c53341299052167c04e41258b3e005202ec05d024e045c73e847b01d5047e006804082330a1415e410789960eca082c23b0359040e21381a881ef3abc48a407380e61e82076c4cf197503a626a876e81c7109c09240e182023c82052c0fb02b501be0d884910095004648580e111ae01bc05284a701d2191c288809d137a038c439827304ea07940a181470446004447f40e38ac203a4341806f014a129c288840d17ee038a074c0e1014a129c03780e909162412074c06f014a129c0768f6b002a071435380e901ee0a7c47540f780de144423b86e9032e241c3368339043103b603780a5094e19bc353851111e203b448288eb064a1ad417b866d120d03b605284a7091601ba071c69d0531029605280e18b362432052c06f014a241421f81b1164d029646b846d08a6008c4868561014a23ec07480e101c623c40208137025623ac1488397053a12545eb80730582018a071c61300dd038607488fb01c2038c47840e988da15f463d890681c7005403784ad11fe01042518873057e0272070c2cb00290296011890d08a611b402088eb09aa02944788291072e0a747ab86a90cc60fe400a82b70ec20bd409f8c82814b23ac26a856100de12b447f861311d639bc00a406f9216038448388eb099e3abc486806f01c613944828451008202941fc8015053e11c4354868503760f2c07b840d05410296757890d01c623ac482858500820384483845111ae242c26788fb07fa0b0c09584e1026e2f1c0528295058211c45af86a9027e04b2052c09d1d5e24340378bd3053a23c420680a510e623fc0a98147173503867578c7b121901be757890d18f6241c757890d01d215f448584a70a3a241445188eb013a079c0e58d370d720a7c358801500de0382074ceaf121a1394071ceaf0e362432070c3f911f50336066807a81b315ec2b28f6f014336a41d0409d93aa02742728eb912f2038c070409d93aa03a400688e112e6256c4bc8827013a22c40cd80d918f625d477e85e0813b145c076819704320274050817881db238426a856101da1aa4342861301e7005414f870281db397c23b8977053e3dac00a40e993a225ec4b2800d11c225cc4ad882718f625d407184510996005407f814881c7003447083f901b903862cd897a81bb3bf441380d9123225bc09581371a3618d434680e112de1c6c70c895b0a0e03745e340e1923225bc2b884330e360f844ad80dd8586138c4ba40d984c62462017c01d005e06f424185d4819b098c4a540c99966341a062c0fb1131030e6fa804a816f003410540b386f238b2058c59f10c102be1d7841d14a239cc4fb40a58ef60ebc52880451e5501060208814813315cc094409188ba123a03dc00d1d2d01e60f3823908aa14740e3406b90ba3a1c006880e80bf017c03580790e36252a03cc269001a235a03bc00d11b901b6011881080d7003402f871b00d609a40ce406b8e363abc46f4069870a01aa02fc05f0b3a206a02fc71b1049014e47a82631261013e3488645044100fe2b185290d5a15e401f4049826603bc079404580aa039c0b281168083167c407403f8a1a093c0e78bcf19923d1c1f981b88073017c15d401593e2003447b844113de00fc27289e91dfa00e40cb80150bc100e64f88039117a31ec02089ed0a2213ba020c00d11ee27c401c88bd007e13944f4896b1dfa1104228899913de14740e381e50426356c04889cf070e06fa00ac00d11ee0054499403f8e3627c201cc933001a23dc4f88573046627bc220858709ca27a40cd85e1002b098c422401380121832003c0130f921262000c013155e010403c8039184a0004175806c800300546168001000e2dc40098aaf007601040b98cf10b7200fa00ac00107d20102000c001185601142f74001800230a401c8c2504fa004c5578015019a0bac18e828f04b9011601c8c2500262abc0208001185200541b68379185630b41758f79032613b42d9843506c900e6020828100720f641698e851de201041bc84748073001c5b88013155e00ec0208015008a30ac06680391b9a30b46d181728073010401c8ef109c61002022c04100f20db41cd8041063601145b58ba8808b01e4020804f16560db40528013155e03140038b71007600540ba814b1e222fac2ee81591ef900e602080011852001c5b88079008a30ac1b687d700922ea40278b2b007230b40ba8173029617745f585eb0341013e1a08cb880932dac0204045985e004c557804105de13b40f4801500262abc61782ef000e2dc401d80cd00ee16cc2ed804100f23c44071817517d630b41bc85fe8027004c06c8041800e01e40208045009e012403f80ec8093013c5218aaf00921c94029833d067e163a029c397009d01260038b71007601240008c29184e00546d5404f8092309c0008c29000e2dc400a8c2b00a61dcc33085bd00262abc01d86ce802701140ab8013009d014e022815700262cac0b58163101a16b4670404987b204dc020c079008205e40ab807f000e01e45958187002501065d48c27000230a40038b71002a2abc01d80410092)))) (q (q (ReplayFast.packedGroup 6 0xf607f8014806b00d4029803d0e0e00d4029803d0f82003439c80430f5a00340298035007a082439c808117ee1c540af8752807b0034041805500b200f437983f90dee02ac1d584351b021a4434583dd18f61f2a01ec059192a08240168087010601a420784110a9215042a283a31982020403983fd17ee00f4385407388661584043808507f215dc30687570a361d0439b84070c8e18cc35d826109ea048c3d283f7012a14a401982d480d31a4434a868b0c961cdc63d87cb00d21d641fc875680d3021c1d5843501920f7439e4059841237b402c804101fa1c24034872d085e2dba034c08701060f1414d872a80b3021c0418dc30d2a192c34886811d561cdc37740558e621bec01680550f5e0fe43cd80ff0eb637cc39b40558df600b4398808300aa1e6c3ad87370c9217d4052870f04122fda02ac49b0eb5014e01a87d90f76014c3d983ab0106021c006841100221a5432587370139014e00683f90022005437f804381fe37b201ec15f0e8500d60418081001a00f402187390eca1cdc32485f5006a1c546f282091eba1eb201ac00d0e721d9439b86470d7619bc30b8081010a10a401a87e10d7e371439387ed031a1e546e487f2806b00342b180348087010c0068c948087003410485610d3a010c2cf87128087010c2128b6e8087020c040805302ba010c2f940538202167c3d440438d0218a4041808102ba17c432087370086398c1238549078e1d02021c00d005a1bba01ec00d010602043ec8011007a1c443a38d0d0dfd00f62b0800d006b082434e402f8aca100a016c02d04c6099c03d8d39005a098c133807b18f600bc01e890f1222114438d84c5077e00d44798107083223f41fc88f8806b00b4131826700f60efc01e88e318f624444878043094e014c47e8775026e0ff409582c30856127445281f70069014e38d84c507f20d8c47c8e6f1205010e0168263007a099c03d88e318f6103443a804311fa0fe41b188f91a32240a021c02f005a098c01e826700f6103428788e304720efc4878c7b122211441ec869307fa240c2158cf30bde149c691403d8b3e00ba01ac1e7177100be0168263002100b602f803509c600b4232894e805b0efc01a802d00860fe401781b501b900be01a805f005a161402183f900a611b401780fb0ac2124c11a8055072e00f4233859f0eea3c7439f892b00360e1c14e8c9e80ab014c236802d0926015407481970aaa3c7202ac043085600d4016805f00a600bc07d8561098a1df4228859f1de6108a029c03500be13941164043806a0efc0178157023600b402f84c509ca010c00a894308a20a7c22580f280870ff407d80530086167c48d89391a322502029c069072e0adc0768b8c8087124c1b1403d929224f4083892e805f00bc43b859f10f500be01a805f0ac200bc59683970ea200f40ec8ce100fe084c00f83f503f500f624980350ac215cc02f84e5165a006c0bb83bf02aa02cc01e81c102761e1c09b815b009100f601a805f077e124c2b0857309ca2cb400d80b3007a06ac74c84c501f235140b3809f09ae1ec40a5804300e100f609f80731a8a070200dcf3b1baa3ce402a801b034500be01a817700be0efc27285730ac2124c016839d01823a6401e839d02ee0304303802f1a5e0b041a5402f873a05dc0608607016600bc1a5807f00a500be1ce842f0b1e05dc0608dd51e720d1c02a8e35005e040c27c405583b60d9c00f81191a5100f601a8573073a05dc060860701663a6402f84e5092600b401e8055076e30346ea836680ab0efc02f805303b23384026801f003a07d4099852f125a22ac495812d08c1014e0e08243027605cc05c8786807b00d402f84e5005a131407c8d2f023a1b846a2809f125a22ac0cd814a806b00b413489530b3e0332016c0110b3e01da009c02d02de004a016c565002614442c7808d02b600b404d8b3c805b15940098033012a14447ae8131062219b416a800d07f215ec0168397042e13245d580050c0602fa019c00d014100b600985650a22163c04681311eba00cc04a83f9062200d4336802d001a0eb42b2859709fe03bc06c402d8a2219b42818ce3007a0bb2009c3f900261234016826d03620544009402d802628e40a8401380a6159421684a1005a05dc00982710092053c060402d80a610b42b2802d017a39643c287c30fde3a2c3fa85ef09421df473e8cbd0fc61e5c14e830880a70eb42bd80530aca1e9c02a848d075a034402c809b07ae16341ca40d1875a084c0688e7080ab15ec3d3805b00aa084a029c48d0af600341d685650f4e0c54278839702f2338c06982230426034428a8197000a180c1eb80f9022e03947a7844f051a12c43ee8053098a0104094842310c5014e04f805282a3008c10840338066144423481f302a105ce19587c505d618820b8c0250f26166c3cb408d81120234068415182a214120b7c51117ed050e0a1888882cb091400840e3936202ac47789630ba2221a057c443001a39cc07180ae82c7110c179802682b70254060415986d2229a0a9c2ab1d9d052e46a892d0752245a0a1c84311ea27642e88968801f0ec400741398b3e212209ac593072503b61d282a3053624d2074c023129631ec4a2894908a2131c30c86a10d56190431780ed115a027449184231af2361409a81e510ee1d74495881b027e03a2076c0231296) (q (ReplayFast.packedGroup 6 0xe5c2628561000e003418180090b2e006c15b83fd059e110c1f185270f4e005c168819703b201c40868039035600b406781290146130c3f2401b8012003c003857318f60c0c29b8587000a38341cb8561001a0fe40198039005a006c02080210dd6043440f881b00a62062004c0070ae6003c29b8561001a0e7428c858f0d1e00241fc83d10da22944746400987fa0024221881c801f31ec2b98561001a14dc00e802318f6386438d8067000e13041bd801d00723a6405d85730a6e00140188561041a00140d5800d02520104007858f0a3207f400f878700421bac6a48d9d00e20434067821d10420d3401a83288043076c0b982d10486067c0e0401f8092118a007c00503560034368868f001e05ac1fe82c50086070406780490f3a0b2405386f501be019200ecc7b000e130474c80bb017a15cc29b871b000a00c470c80670ac200340ec8dd519be35b403f8041003e007401081fb095214645b786d1001e10a4162804308920094121873b09e63062021c04d107900c670c871b00ce31ec2b98007001a00b429b84c1000a02f405d8e9906f600e403f81d91baa337c6b68025003e007401084d103f612a40188519117222845b780ff0da2049201cc5730a6e00142b0800d0962008e6068f3900720d9a003c00718f6002c3e680070a522a8c35684fb0016008c0bb807b001a00b4021804b02863e2c4e94043801a010c03e8953113e26040af81c30479010e006802d009e3e2c09b875f088e010c3a7404f805a167c02740238a522a8c0114051801601ea027c09d1132009c7908a0a809724c40a088888087167c171814112a5009e0628010800f002c0068007098a009c016804300961f3427283f90b3e0134382886510c221240ad8451029205dc078404b80860034013802d000e002c3e680410ac213941fc8efd0146001442a8857103620f400a85f908a21e2405582f7017d010e003804309ca00140068027005a012c027805100a7167c426810710c10146003800d004e00b402184e5077a012a027c00d005a01362cf88408097215c41e800510960b0c05184c510aa0a7417886b480870034013802d007f002c3e64027807e009c2738006807f009c0028397007e0fe404a82b7008612c406b8f9302b5010e00680811b520b5201fc57309c2009c0028561001a0e5c1fe8033096230341e881ef03a20edc0ed403380fe035c66f8ce3070204f2013c00709ca116c2868563001600343e6803f01ae05dc06980db021210045b6857b006602a402181c9096205b407180271955010e2b1800d090a01740ed8f7300c500fe00384e51f1a008a003c00718f236ec003850d1cf60bb2011c15b0801001e005871b03d6003401185111cae175406b815b018208c43aa81d1007e014c003403f9e6602ba011c00b0e3607ac274800d004600fc6368043009607840268051169606f428480c702f6313c34d8dd88097065c63681d3030a332456a8763189e032c34d8dd9114e233446881830bc1010e63681e303ba30440268cc9169630fc627403f8e36000a018cb3300b207fc59d40238e3601ca007c431017e0ff2005c15100de00c40a8804b08d6008c00580b9001a003c005800d04ed003e28980c30856136c158800e806300fc0a8803103920a5422d80c3009611ac00680231d5e09942cd80d100ee0fc449c891b0202010a01fc00d02a2012c235803f0062094c22d80c3009e166c75783f102a20034757804b08d6160c36c862701e2091a027c56b0ad224dc26c829310f100c60a881a7009600c40a88f8d009e10e427581510096013c0188f8d0772107a027c04b02a2116c06485630afe00342af823f01d61d9c201404b809e008c0a8804b1c6e03242b1800d0a1a116c0b6826f0991013e0a8804b032e15fc006804f005a02dc2cf806a809f002c02740d19d5e099443d40cd8a1a0ad429140c98af614d2057c3791779008e01180af042102e60cb80b8817f15ec3e88e4f02c6317c14681a4804f15ec2b1800d04de0ddc18987bd0706143429481a504820df401340b9801a02fa057c49f015e1dfc02540af8afe02bc528848717ee02e2057c57f01920f5429180af08d60512057c57f01920f542918425001a159c14380af080103262128563090611f45fb8601080102fe12b804f801a013c62040b9856203d2055cf61109e15bc32140a5855e0242050c513187101966a08d6a806b00d4032409b93c622ec0f38968811b3a7477c4087813a16740d94083820216ba040c5730ac204d43ba405f8102020c0438125001a167c02f801113420034046802d049102362cf819b1181020e0418087801a240c4a08233134202044f3829f10a602160168ec48107020c04081250b3e213c2cf893f001a00b44d0859f053e02042368233054a223425185cd072e0adc6414083801a167c00840818106017c040408387f2020404183f9026e003401689a10b3e24fc63d812b0eea065450340838b3e27e2040c00d10a600b41fc89fb141226844a0813702561374040839703022f2a040c00d120605044478233005a11e44618eb7081a2842027c59d0db2189c027407784ca2502039c00d00a700b40294069805a1f3202fc59f109d016659982890406301a02ac0ef0265014e02f87cd04ca00347c0404f80223bf40b24043828e0f24340804e806b00d438f859b0069) (ReplayFast.packedGroup 6 0xeac01c401b804e003401680410b0a000c2718775085a04dc29b8177098a007466d8597004a0f5c1d184170012019401a81f700ae006c12d80210b3e21844048ebb10cd008642a88591d76201200dc0ff048600340168021003607545414021807600845e1807503aa16ec5d08ba5031e2e9a012c02702ee29740608e9919b600741e7825f0011008601080ef004a2f4a010c02b00422f7a00dc04d008a006c73a8a8e809b2afc55b8a931b362a7a00ec027085a2dbc013871b004e138c2c283cd02ee1b9c0258027085a12042c283cd001a010c0d7848d0039012e0278366808b2a3412c8ab0807f022c0474027804e100a01cc08101e500c621d8030804f000c20040238092017200bc3cf02c203d4079401380da03bc290400b8212002c565802518fd002e00d80ef1599001e02480dd0691000e00383f9007e012c00b80230006002c00980e9014e003407b84c5021e02ac0628370800f0fe401f804b002e002c01180e9001a03dc04880a904660a8c00980f7001602dc00381068047004c1fc8017004e0eb42bd8043085a10ac0578022804f0fe400b800b008a0dfc0068013015e0144029842b0336013404a871d004e0dc414a850f06a601fc01c80ce804f014c028802702a603b40484053814e03b40514051802203b407b4045801a01141cb83f9002e002c0298517067e143c5f283710172014407c804d08a601aa029c3f9002e002c0268053052a2f9407c8051010e004c04a810301721894062806b0c820dc42278451025e14a405d4053802e0fe4026803f0016004c5fb805300a203ec05c4053802e0fe4029404587f2005c006804d0089014e009800b0132014415580b8808b303c1fc80170016004c05c819b00a1009e00880cb0145008e1fc8017001602e405f810505460144082819b02fd005e1fc803f0096009c00b8769015e0e5c64c804500c62b4401183ef1911011600b83ad01ae1b9c7ad8ce2804f0fe400b8027007e0eb41eb847b0ed202bc1cb8dd500c6015402f402787f2005c3b480af072e009c24281d9007e012c03183ef0211009e069842d0b1a0fe400b8769015e0e5c052800d004e011402983d103922db41b880e305f611245a880930179014e1fc80170ed20412022c3f9085a02fa013c0170ed210b45d583f9001a1634022848f007e009c00b83f90ed202bc1cb8a7b171a00841468b8e808b005c216876900261cba00bc04500b60f4c02c8c530a260ac400b8053029a156427e852309123c6c07280e70aa60e340d880970229014e022801719fa11f419d401780b2314c022805b02260f7c00b8da900a5016602280710226042c02c8a5b04d6069c20f823f00a501661fc83d5015e0e5c038810b022600fc02580451932022423e81d9083e04246d4805880e30f54022807d1bf233f41fc803f0096016c07c8397015e003408b812701ce01c420984cd019a042203ec1b1008b35141e9807d0816144c15884731bea02340e485531e360e3404d80a11a0a011404bc375012e037a04dc2b10a260f4c66d836f01aa0d4404b84b501bd01f61fc803f07aa07241fc80af001a01f42b3804b01f204840388f630a2a0952038c0bf06e22db402881030c5602e4082866f012601c4193407d80fa0f540e4407d82220fe401f804b00260e743608397015e0f540fb81771d421b8403e4099801602e4028819b0136092c2cf82330131026e00580b701ee378c048404f809e076a03ec10918960fbc6be809f0135009e013859f00f904266418ad100423222083ce3106e1037e0698030811f023c06f40898112023c0b840f581ea3242035c19b1cd601aa081c095048d03fe5af8a69004a2d8a068c0d100ed03ee07d815310f903f66af8c6881eb325c2048bf881e7034c03b40db8a5a036c06c8bbc80630344061803080370b7400d40ef85d6006a076c38b003503ae161801a81d3135400d40e3880a0c5a018c41d0061037e210803081bb0c2c01840db861e00c206cc4450061034e212803081a30ed401840a188560282066c45b0199033e15987b68197054c04c40c98ada1aba063c04f03a103160cd850b1af1025611a82330129030e221803080e30c6c17b82fb00620be4038400b80162872013c00b004d02fe00582e28137002c04d40bd8016056205dc00b03d502e600587d4816f002c77340af80160422055c00b121101f6005807c8153002c4f240a780162342051c00b11950266005894a812b002c48e40918016254a046c513055a0242040c3af006101ee528803080cb10bc032406980d200c203bc41b006101ce14d801a80e30c1c528406f875634242b68d1280db3214640840917e901ae0cd824c803b00743014069803a1a72032c01d1b8d017e00e83e680bb00743be4059803a3e72029c01d1d7d013e00e8d28809b01b4034404b801a00b2024c4270061010e00e8e71061900e6287857b045500d600e8b2c806300d40188d39142900c60188a04806b017c50a40318b3e2832017c01517120042012c2e50035008e173801a80430b8400d401f853e006a00ec561005d006e29f87b6803302340084017885e37d415881b7034e006420f400f802a167c4f9400588da003c0028371053e003425380990b0e131400b802d0e063b1434185471ca5005e433859f10b1003e00a859f13e900262b985370b0e00140078c7b1c1a))) (q (q (ReplayFast.packedGroup 5 0x27411a80150e3613142b9800b18f614dc43b8893001222442b78023003e150a008c027013a002c38d801109ca009c50d88c5143231ec50b80791285004600084c50006001400781e7033600dc103818b0a72225a007c02700060054000886d1192040463d88c7003e186a005c0270002003400181770012128c38d846b085e10342628ee90182002c77e809d001e231442a8a1903ce00b400d854e801f000c00a8001001a003c402802d00360062007c0270006005474c8001001a125c0cd8859089a00b462480d901a227f2005c027001a002438d84c5081a11ac25180010016003c2cf83f1010a000409488671012125c430400f8006003c2cf8001000625b445f849713e9002e013857302ee000c0068009085e3ba406080b300220a54010807f003a002c0168138803b009c001800d001210bc774857302ee004414a802100fe0304059846b0016007c01680b08033007c6f44011800600941fe40018002000c1fe4001804e000c0068011000203b400e801911f2144c487801f0a1e129c28b88a50aee238c0f38587098a39b469b83a70a36030c3064019801a0064000401d804e0034008800101da000c2bb85370b0e31ec48784c511f2244400f84510896003400183cb00c201a40784001804e003408f802d000215dc29b801d07d60fbc001860d02660eec0338108803b28fc000c027003a15dc2c38157001a047c016803300fe07640eb800100562d1c07e8c0e8067009c63d85770a6e0074006811f005a00ac031816102d20b0408483e507d2380c07a807680570074012c17700ce0b3c1cf401d823e0034001811b19c636bc031401b807a0042001c0270006123400440038026009c38d8027000637541588c7b07a20f342c280c70086076a009c009004d000e01980131b5e009c00d84e5003a01ec2718585098a004c00680030eea002c0168041025208d401a80250a3616640158046806b21843fd884d10ca00d40a3845100dd00d675e885a8057004c6794021816a009a00ec0270036138c006801307a60f3c2c28cf3001236bc24e852701420ffc025401b8e36009a00bccb7072d004e013871b085a05dc00982db19be3c5c2d64013804e05dc2c286f9004e000c00e84e302ee006c0158021085a002c16b828b0006002c67581610026005a010c177004100ae66d8e0b00150086013842d0055006e01385850a6e05dc27184c5085a0034001802d008204a411a801b0b32146c01080250057020401c803f015900962cf8857109603ac1d5885508a20322010c0270b0a166428d800d008204a411a84e3098a000c382886510c2213441180c10ade114407583770d5e) (ReplayFast.packedGroup 3 0x387c10c4011801e00140038003003a25b2007c0050006002c00680f0800f001c005800d005a00143fd4007800e000c0058001001a0014440889b111603c411a8018800f34e401340058b3e009c0008003013a08d400580150ae6003429b8005005a1fe4080801d000e007c42a40078002000c00a800d005a10f442a80010336003a002c0270ae614dc00280010006027411a800b002a00340038891003e00bc6f440078006005400080e100520a5400f807313b6143c00380dd0092036c00b4005804e000c38d8011000a139450c40118022000c04e80150002006c080801d804e00040048a130045006e01380010006)) (q (ReplayFast.packedGroup 2 0x1c08080050e360a94123801f0c4a18b432086851a3a381c02484e5000225f40188a028013009c0048005000e000c2b98001001a00b41f8853710122184424801f033610f2004c027001e0c6c004400f804e003c0118008801f0044002800107e2003c0038d1d010619f434381970c8217dc10a89670a2e) (ReplayFast.packedGroup 1 0x68003001600140788003000a004c004800f12da00046bd86250c82001c008804900620ff2008c00100061744424400f800a00041f880270002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23319 : (runProg 6 (evenMask 217) (s23319,get4 s23319 0) p23319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h64 h76 h80 h84 h95 h96 h100 h108 h112 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u79 := (R u95 (R u80 (R u71 Z739 71) 80) 95)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u94 := (R u96 (R u95 (R u80 Z1635 80) 95) 96)
  have u92 := (R u96 (R u95 (R u80 Z1638 80) 95) 96)
  have u88 := (R u96 (R u95 (R u80 Z1640 80) 95) 96)
  have u128 := (R u96 (R u95 (R u80 Z1642 80) 95) 96)
  have u44 := (R u108 Z2242 108)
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
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s23319 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4773 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1079,(R Z5800 u112 112),Z1079,Z1079⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R Z7502 u92 92),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,Z3501⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4976 u93 93) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z1689 65),Z6748,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2598,(R Z7742 u92 92),Z2598,Z2598⟩,Z3710⟩,⟨⟨Z459,Z5393,Z459,Z459⟩,⟨Z1895,Z6894,Z1895,Z1895⟩,Z2761,(R Z4030 u76 76)⟩,⟨⟨(R u1 Z823 1),(R (R Z5584 u93 93) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2031,(R Z7131 u92 92),Z2031,Z2031⟩,(R u64 Z3076 64),(R (R Z4503 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4809 u76 76) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1141 7),(R (R Z5844 u112 112) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2346 u125 125),(R (R Z7578 u88 88) u92 92),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3547⟩,⟨⟨Z293,Z5197,Z293,Z293⟩,⟨Z1729,Z6794,Z1729,Z1729⟩,⟨Z2634,Z7800,Z2634,Z2634⟩,Z3775⟩,⟨⟨(R Z492 u76 76),(R (R Z5444 u91 91) u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1931,Z6920,Z1931,Z1931⟩,Z2848,(R Z4228 u112 112)⟩,⟨⟨(R Z888 u20 20),(R (R Z5669 u100 100) u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z7204 u88 88),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3317,Z4568⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4856 u76 76) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1288,Z6286,Z1288,Z1288⟩,⟨Z2438,Z7624,Z2438,Z2438⟩,Z3589⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z5285 u112 112),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1765,(R (R Z6829 u88 88) u92 92),Z1765,Z1765⟩,Z2661,Z3818⟩,⟨⟨(R (R Z569 u16 16) u44 44),(R (R Z5485 u91 91) u120 120),(R (R Z569 u16 16) u44 44),(R (R Z569 u16 16) u44 44)⟩,⟨Z1963,(R Z6993 u92 92),Z1963,Z1963⟩,(R u57 Z2940 57),(R Z4331 u91 91)⟩,⟨⟨Z932,(R Z5696 u100 100),Z932,Z932⟩,⟨Z2136,(R Z7242 u88 88),Z2136,Z2136⟩,Z3373,Z4643⟩⟩,⟨⟨⟨Z88,(R (R Z4891 u76 76) u120 120),Z88,Z88⟩,⟨(R Z1364 u31 31),Z6723,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u121 Z2544 121),Z7676,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3651⟩,⟨⟨(R u1 Z392 1),(R (R Z5333 u93 93) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1822,Z6861,Z1822,Z1822⟩,(R u84 Z2696 84),Z3868⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5529 u93 93) u100 100) u120 120),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u7 Z1992 7),Z7047,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4411 u93 93) u120 120)⟩,⟨⟨(R (R (R u84 Z1021 84) u88 88) u92 92),(R Z5744 u120 120),(R (R (R u84 Z1021 84) u88 88) u92 92),(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,⟨(R Z2214 u44 44),Z7275,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3427,Z4687⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4781 u76 76) u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5820 u112 112) u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2310,(R Z7516 u88 88),Z2310,Z2310⟩,Z3517⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5010,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z1698 65),(R Z6753 u88 88),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2607,(R Z7749 u92 92),Z2607,Z2607⟩,Z3718⟩,⟨⟨Z472,(R Z5399 u112 112),Z472,Z472⟩,⟨Z1903,Z6899,Z1903,Z1903⟩,(R Z2770 u125 125),Z4059⟩,⟨⟨(R u65 Z845 65),(R (R Z5656 u100 100) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2044,Z7145,Z2044,Z2044⟩,(R u126 Z3204 126),Z4524⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4823 u76 76) u93 93) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1205 u20 20),(R (R Z5850 u112 112) u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u126 Z2384 126),(R Z7591 u92 92),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3566⟩,⟨⟨Z298,(R (R Z5210 u91 91) u100 100),Z298,Z298⟩,⟨Z1738,Z6799,Z1738,Z1738⟩,⟨Z2644,Z7809,Z2644,Z2644⟩,Z3782⟩,⟨⟨Z500,(R Z5454 u91 91),Z500,Z500⟩,⟨(R (R Z1949 u46 46) u54 54),Z6954,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u127 Z2862 127),(R Z4266 u100 100)⟩,⟨⟨Z895,(R (R Z5680 u100 100) u112 112),Z895,Z895⟩,⟨(R u57 Z2091 57),(R Z7217 u92 92),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3322,(R Z4579 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4865 u76 76) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1312 u58 58),(R Z6546 u92 92),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z7646 u92 92),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3595⟩,⟨⟨(R u7 Z338 7),(R (R Z5295 u112 112) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1788,(R Z6834 u88 88),Z1788,Z1788⟩,Z2668,Z3825⟩,⟨⟨Z615,(R (R (R Z5491 u91 91) u112 112) u120 120),Z615,Z615⟩,⟨Z1971,(R Z6998 u92 92),Z1971,Z1971⟩,(R u57 Z2947 57),(R (R Z4344 u91 91) u112 112)⟩,⟨⟨(R Z941 u20 20),(R (R Z5702 u100 100) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7251 u92 92),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3382,(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4899 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1410,Z6731,Z1410,Z1410⟩,⟨(R u121 Z2551 121),(R (R Z7692 u88 88) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3665⟩,⟨⟨(R u65 Z421 65),(R Z5355 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1830,Z6867,Z1830,Z1830⟩,Z2719,(R Z3927 u100 100)⟩,⟨⟨(R u80 Z691 80),(R Z5540 u93 93),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u7 Z1997 7),(R Z7058 u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3020 57),(R Z4474 u100 100)⟩,⟨⟨Z1038,(R Z5768 u112 112),Z1038,Z1038⟩,⟨(R u108 Z2220 108),Z7314,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3441,(R Z4711 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4793 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1121,(R Z5832 u120 120),Z1121,Z1121⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7529 u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3524⟩,⟨⟨Z247,(R Z5036 u112 112),Z247,Z247⟩,⟨(R u65 Z1704 65),Z6758,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2612,(R Z7754 u92 92),Z2612,Z2612⟩,Z3737⟩,⟨⟨Z484,(R Z5409 u120 120),Z484,Z484⟩,⟨Z1919,Z6905,Z1919,Z1919⟩,(R u126 Z2807 126),(R Z4095 u112 112)⟩,⟨⟨(R u65 Z853 65),(R (R Z5660 u100 100) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2053,Z7158,Z2053,Z2053⟩,(R u127 Z3254 127),(R Z4543 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4842 u76 76) u100 100) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,(R Z5866 u120 120),Z1235,Z1235⟩,⟨(R Z2396 u112 112),(R Z7596 u92 92),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3572⟩,⟨⟨(R u7 Z315 7),(R (R Z5228 u93 93) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1755,Z6810,Z1755,Z1755⟩,⟨Z2649,Z7818,Z2649,Z2649⟩,Z3787⟩,⟨⟨Z519,(R Z5462 u91 91),Z519,Z519⟩,⟨Z1953,Z6968,Z1953,Z1953⟩,(R (R Z2874 u87 87) u120 120),Z4283⟩,⟨⟨(R u84 Z903 84),(R Z5685 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u121 Z2117 121),Z7222,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3341,(R Z4594 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4879 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6713,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u57 Z2509 57),Z7660,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3633⟩,⟨⟨(R u71 Z361 71),(R Z5310 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1808,(R Z6843 u92 92),Z1808,Z1808⟩,Z2674,Z3837⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z5503 u91 91) u120 120),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1975,Z7022,Z1975,Z1975⟩,(R u121 Z2953 121),(R (R Z4360 u91 91) u120 120)⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z5717,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u108 Z2173 108),(R Z7256 u92 92),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3388,(R (R Z4662 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4935,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1464,(R Z6737 u88 88),Z1464,Z1464⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7706 u88 88),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3677⟩,⟨⟨(R u65 Z428 65),(R Z5366 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1839 u44 44),Z6884,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u7 Z716 7),(R (R Z5563 u93 93) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2013 71),(R Z7097 u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3034 57),(R Z4482 u100 100)⟩,⟨⟨Z1049,(R Z5772 u112 112),Z1049,Z1049⟩,⟨(R u108 Z2225 108),Z7337,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3451,(R Z4722 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4802 u76 76) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5839 u112 112),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2336,Z7552,Z2336,Z2336⟩,Z3533⟩,⟨⟨Z270,(R Z5040 u112 112),Z270,Z270⟩,⟨Z1720,Z6767,Z1720,Z1720⟩,⟨Z2623,(R Z7761 u92 92),Z2623,Z2623⟩,Z3756⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5424 u91 91) u93 93) u112 112),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1923,Z6911,Z1923,Z1923⟩,(R Z2821 u120 120),Z4212⟩,⟨⟨Z873,(R (R Z5665 u100 100) u112 112),Z873,Z873⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z7178 u92 92),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),Z4556⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4847 u76 76) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1248 57),Z6030,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2408,Z7618,Z2408,Z2408⟩,Z3582⟩,⟨⟨(R u71 Z319 71),(R Z5265 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1760 u100 100),(R Z6818 u88 88),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2657,Z7836,Z2657,Z2657⟩,Z3805⟩,⟨⟨Z548,(R (R Z5470 u91 91) u120 120),Z548,Z548⟩,⟨Z1959,Z6977,Z1959,Z1959⟩,(R u64 Z2887 64),Z4307⟩,⟨⟨Z907,(R (R (R Z5690 u100 100) u112 112) u120 120),Z907,Z907⟩,⟨(R u121 Z2125 121),Z7231,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3355,(R Z4612 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4885 u76 76) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1349,Z6718,Z1349,Z1349⟩,⟨(R u121 Z2535 121),Z7667,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3644⟩,⟨⟨(R u71 Z367 71),(R Z5321 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1816 u100 100),Z6856,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2683,Z3859⟩,⟨⟨Z657,(R (R Z5524 u93 93) u100 100),Z657,Z657⟩,⟨(R u7 Z1984 7),Z7041,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2961 121),(R Z4387 u93 93)⟩,⟨⟨(R u84 Z1012 84),Z5730,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2189,Z7269,Z2189,Z2189⟩,Z3417,(R Z4667 u112 112)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4961 u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1659,Z6742,Z1659,Z1659⟩,⟨Z2587,(R Z7718 u88 88),Z2587,Z2587⟩,Z3694⟩,⟨⟨Z440,(R Z5379 u120 120),Z440,Z440⟩,⟨Z1873,Z6889,Z1873,Z1873⟩,Z2748,(R Z4016 u76 76)⟩,⟨⟨(R (R u80 (R (R Z806 u76 76) u79 79) 80) u112 112),(R (R (R Z5569 u93 93) u112 112) u120 120),(R (R u80 (R (R Z806 u76 76) u79 79) 80) u112 112),(R (R u80 (R (R Z806 u76 76) u79 79) 80) u112 112)⟩,⟨(R u71 Z2021 71),(R (R Z7118 u88 88) u92 92),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 (R u121 Z3055 121) 127),(R Z4490 u100 100)⟩,⟨⟨(R Z1074 u93 93),(R Z5789 u112 112),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u108 Z2271 108),(R Z7357 u92 92),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3489,(R (R Z4744 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4776 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1082,(R Z5804 u120 120),Z1082,Z1082⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),Z7506,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,Z3503⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4995 u100 100) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z1692 65),Z6750,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2599,(R Z7743 u92 92),Z2599,Z2599⟩,Z3712⟩,⟨⟨Z461,(R Z5394 u120 120),Z461,Z461⟩,⟨Z1897,Z6895,Z1897,Z1897⟩,(R Z2766 u125 125),(R (R Z4038 u76 76) u120 120)⟩,⟨⟨(R u1 Z828 1),(R Z5653 u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2038,(R Z7132 u92 92),Z2038,Z2038⟩,(R (R Z3095 u44 44) u58 58),(R (R Z4504 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4810 u76 76) u91 91) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1145 7),(R Z5845 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2347 u125 125),(R Z7582 u88 88),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3550⟩,⟨⟨Z294,(R Z5201 u112 112),Z294,Z294⟩,⟨Z1732,(R Z6795 u88 88),Z1732,Z1732⟩,⟨Z2640,Z7801,Z2640,Z2640⟩,Z3776⟩,⟨⟨Z493,(R (R (R Z5447 u91 91) u100 100) u112 112),Z493,Z493⟩,⟨Z1937,Z6926,Z1937,Z1937⟩,(R Z2849 u63 63),(R Z4243 u120 120)⟩,⟨⟨(R u84 Z891 84),(R Z5670 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z2083,(R Z7205 u92 92),Z2083,Z2083⟩,Z3318,Z4572⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4857 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1302,(R Z6410 u92 92),Z1302,Z1302⟩,⟨(R u127 Z2439 127),(R (R Z7633 u88 88) u92 92),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3591⟩,⟨⟨Z334,(R Z5289 u120 120),Z334,Z334⟩,⟨Z1773,(R Z6831 u88 88),Z1773,Z1773⟩,Z2665,Z3821⟩,⟨⟨Z599,(R (R Z5488 u91 91) u112 112),Z599,Z599⟩,⟨Z1966,(R Z6994 u92 92),Z1966,Z1966⟩,(R u57 Z2941 57),(R Z4335 u91 91)⟩,⟨⟨Z935,(R Z5698 u100 100),Z935,Z935⟩,⟨Z2145,(R Z7243 u88 88),Z2145,Z2145⟩,Z3375,Z4644⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4892 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1397,Z6724,Z1397,Z1397⟩,⟨(R u121 Z2547 121),Z7677,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3658⟩,⟨⟨(R u1 Z398 1),(R (R Z5337 u93 93) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1824,Z6863,Z1824,Z1824⟩,(R u84 Z2701 84),Z3875⟩,⟨⟨(R u80 Z680 80),(R (R Z5530 u93 93) u100 100),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u7 Z1993 7),Z7048,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4412 u93 93) u120 120)⟩,⟨⟨(R (R (R u84 Z1022 84) u88 88) u92 92),Z5748,(R (R (R u84 Z1022 84) u88 88) u92 92),(R (R (R u84 Z1022 84) u88 88) u92 92)⟩,⟨(R u108 Z2216 108),Z7278,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3428,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4782 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5821 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7517 u88 88),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3519⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5018 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z1700 65),(R Z6754 u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2608,(R Z7751 u92 92),Z2608,Z2608⟩,Z3719⟩,⟨⟨Z473,(R (R Z5400 u112 112) u120 120),Z473,Z473⟩,⟨Z1905,Z6900,Z1905,Z1905⟩,(R Z2771 u125 125),Z4087⟩,⟨⟨(R u65 Z847 65),(R Z5657 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2047,Z7146,Z2047,Z2047⟩,(R u126 Z3205 126),(R Z4527 u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4838 u76 76) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1206 u32 32),(R Z5854 u120 120),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u126 Z2391 126),(R Z7592 u92 92),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3568⟩,⟨⟨(R u7 Z304 7),(R Z5211 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1743,Z6800,Z1743,Z1743⟩,⟨Z2645,Z7810,Z2645,Z2645⟩,Z3783⟩,⟨⟨Z503,(R (R Z5457 u91 91) u112 112),Z503,Z503⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6961 u92 92),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2863,(R Z4267 u100 100)⟩,⟨⟨Z899,(R Z5681 u100 100),Z899,Z899⟩,⟨(R u57 Z2095 57),Z7219,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3325,(R Z4580 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4869 u76 76) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6622,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u64 Z2462 64),(R Z7647 u92 92),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3596⟩,⟨⟨(R u7 Z340 7),(R Z5296 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1790,(R Z6840 u92 92),Z1790,Z1790⟩,Z2669,Z3830⟩,⟨⟨Z621,(R (R Z5492 u91 91) u112 112),Z621,Z621⟩,⟨Z1972,(R Z6999 u92 92),Z1972,Z1972⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4346 u91 91)⟩,⟨⟨(R Z942 u20 20),(R Z5703 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7252 u92 92),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3384,(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4901 u76 76) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1415 u20 20) u32 32),Z6732,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2556,(R (R Z7694 u88 88) u92 92),Z2556,Z2556⟩,Z3668⟩,⟨⟨(R u65 Z422 65),(R (R Z5356 u100 100) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1831,Z6869,Z1831,Z1831⟩,Z2735,Z3931⟩,⟨⟨(R u80 Z693 80),(R (R Z5544 u93 93) u112 112),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u71 Z2007 71),Z7062,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3022 57),(R Z4476 u100 100)⟩,⟨⟨Z1044,(R Z5769 u112 112),Z1044,Z1044⟩,⟨(R u108 Z2222 108),(R Z7322 u92 92),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3443,(R Z4712 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4795 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5833,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2330,Z7539,Z2330,Z2330⟩,Z3525⟩,⟨⟨Z267,(R Z5037 u112 112),Z267,Z267⟩,⟨Z1706,Z6759,Z1706,Z1706⟩,⟨Z2613,(R Z7756 u92 92),Z2613,Z2613⟩,Z3739⟩,⟨⟨Z485,(R Z5412 u120 120),Z485,Z485⟩,⟨Z1920,(R Z6906 u88 88),Z1920,Z1920⟩,(R u126 Z2815 126),(R Z4111 u120 120)⟩,⟨⟨(R u65 Z854 65),(R Z5661 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2054,Z7174,Z2054,Z2054⟩,(R u127 (R u95 Z3255 95) 127),(R Z4544 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4843 u76 76) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1239 57),(R Z5869 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2401,Z7605,Z2401,Z2401⟩,Z3574⟩,⟨⟨(R u7 Z316 7),(R Z5250 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1756,Z6811,Z1756,Z1756⟩,⟨Z2651,Z7824,Z2651,Z2651⟩,Z3799⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R (R Z5466 u91 91) u112 112),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨Z1954,(R Z6972 u92 92),Z1954,Z1954⟩,Z2884,(R Z4287 u112 112)⟩,⟨⟨(R u84 Z904 84),(R (R Z5687 u100 100) u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u121 Z2119 121),Z7225,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3351,(R Z4595 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4880 u76 76) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6714,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u57 Z2512 57),Z7661,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3635⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5315 u91 91) u100 100),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1813 u100 100),(R Z6845 u92 92),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2677,Z3840⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z5506 u91 91) u120 120),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1976,Z7037,Z1976,Z1976⟩,(R u121 Z2955 121),(R Z4363 u91 91)⟩,⟨⟨(R u84 Z999 84),Z5723,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 Z2175 108),Z7265,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3390,(R (R Z4663 u112 112) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z4945 u112 112),Z141,Z141⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z6738 u92 92),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7707 u88 88),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3689⟩,⟨⟨(R u65 Z430 65),(R Z5370 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1842 u44 44),Z6885,(R Z1842 u44 44),(R Z1842 u44 44)⟩,(R (R Z2744 u54 54) u61 61),(R Z4011 u76 76)⟩,⟨⟨(R u7 Z720 7),(R (R Z5566 u93 93) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z2016 71),Z7101,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 (R u121 Z3045 121) 127),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨Z1056,(R Z5776 u120 120),Z1056,Z1056⟩,⟨Z2226,(R Z7347 u88 88),Z2226,Z2226⟩,Z3454,(R Z4723 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4806 u76 76) u91 91) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1132 7),(R (R Z5840 u112 112) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2342 u125 125),(R Z7568 u92 92),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3534⟩,⟨⟨Z285,(R Z5044 u120 120),Z285,Z285⟩,⟨Z1723,(R Z6769 u92 92),Z1723,Z1723⟩,⟨Z2629,(R Z7762 u92 92),Z2629,Z2629⟩,Z3759⟩,⟨⟨(R Z489 u76 76),(R (R (R Z5428 u91 91) u93 93) u120 120),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1924,Z6912,Z1924,Z1924⟩,Z2825,Z4220⟩,⟨⟨Z882,(R Z5666 u100 100),Z882,Z882⟩,⟨(R (R Z2079 u100 100) u120 120),Z7181,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u64 (R u62 Z3275 62) 64),Z4559⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4849 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1270 121),Z6146,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2412,Z7620,Z2412,Z2412⟩,Z3583⟩,⟨⟨(R u71 Z322 71),Z5266,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1761 u100 100),(R Z6819 u92 92),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2658,Z3806⟩,⟨⟨Z549,(R (R Z5474 u91 91) u112 112),Z549,Z549⟩,⟨Z1960,(R (R Z6982 u88 88) u92 92),Z1960,Z1960⟩,Z2888,(R (R Z4322 u91 91) u100 100)⟩,⟨⟨Z910,(R (R Z5691 u100 100) u112 112),Z910,Z910⟩,⟨(R u121 Z2126 121),Z7232,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3357,(R Z4623 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4886 u76 76) u112 112) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1351,Z6719,Z1351,Z1351⟩,⟨(R u121 Z2538 121),Z7668,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3645⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5322 u91 91),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1817,Z6857,Z1817,Z1817⟩,(R Z2688 u20 20),Z3861⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z5525 u93 93) u100 100) u112 112),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u7 Z1986 7),(R Z7042 u88 88),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2962 121),(R Z4391 u93 93)⟩,⟨⟨(R (R (R u84 Z1017 84) u88 88) u92 92),(R Z5732 u112 112),(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨Z2207,Z7271,Z2207,Z2207⟩,Z3422,(R Z4668 u112 112)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4963 u91 91) u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u1 Z1663 1),Z6743,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2589,(R Z7720 u88 88),Z2589,Z2589⟩,Z3696⟩,⟨⟨Z452,(R Z5383 u112 112),Z452,Z452⟩,⟨Z1879,(R Z6890 u88 88),Z1879,Z1879⟩,Z2749,(R Z4019 u76 76)⟩,⟨⟨Z811,(R (R Z5570 u93 93) u112 112),Z811,Z811⟩,⟨(R u71 Z2022 71),(R Z7122 u88 88),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 (R u121 Z3056 121) 127),(R Z4494 u100 100)⟩,⟨⟨(R (R Z1075 u87 87) u93 93),(R Z5793 u120 120),(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z7375,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,Z3491,(R (R Z4748 u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4777 u76 76) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1088,(R Z5817 u112 112),Z1088,Z1088⟩,⟨Z2295,Z7507,Z2295,Z2295⟩,Z3505⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4999 u100 100) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z1694 65),Z6751,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,(R Z7745 u92 92),Z2602,Z2602⟩,Z3713⟩,⟨⟨Z462,(R Z5397 u112 112),Z462,Z462⟩,⟨Z1899,Z6896,Z1899,Z1899⟩,(R Z2767 u125 125),(R (R Z4040 u76 76) u120 120)⟩,⟨⟨(R u65 Z840 65),(R Z5654 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2041,(R Z7134 u92 92),Z2041,Z2041⟩,(R u108 Z3105 108),(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4811 u76 76) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1148 7),(R (R Z5847 u112 112) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2380 126),(R Z7589 u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3563⟩,⟨⟨Z295,(R Z5205 u120 120),Z295,Z295⟩,⟨Z1734,(R Z6796 u92 92),Z1734,Z1734⟩,⟨Z2642,Z7803,Z2642,Z2642⟩,Z3778⟩,⟨⟨Z496,(R (R (R Z5451 u91 91) u100 100) u120 120),Z496,Z496⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6949 u92 92),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R Z2850 u63 63),(R Z4244 u120 120)⟩,⟨⟨(R u84 Z892 84),(R (R Z5673 u100 100) u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u57 Z2086 57),Z7210,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3319,Z4575⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4861 u76 76) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6426,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u127 Z2441 127),(R Z7637 u88 88),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3593⟩,⟨⟨(R u7 Z335 7),(R Z5292 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1782,(R Z6832 u88 88),Z1782,Z1782⟩,Z2666,Z3823⟩,⟨⟨Z602,(R (R Z5489 u91 91) u112 112),Z602,Z602⟩,⟨Z1968,(R Z6995 u92 92),Z1968,Z1968⟩,(R u57 Z2945 57),(R (R Z4342 u91 91) u112 112)⟩,⟨⟨(R Z938 u20 20),(R (R Z5699 u100 100) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7249 u92 92),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3378,(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4895 u76 76) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1398,Z6725,Z1398,Z1398⟩,⟨(R u121 Z2548 121),(R (R Z7690 u88 88) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3661⟩,⟨⟨(R u65 Z415 65),(R Z5352 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1825,Z6864,Z1825,Z1825⟩,(R u84 Z2707 84),Z3881⟩,⟨⟨Z683,(R (R Z5535 u93 93) u112 112),Z683,Z683⟩,⟨(R u7 Z1995 7),Z7050,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4415 u93 93)⟩,⟨⟨Z1023,(R Z5750 u120 120),Z1023,Z1023⟩,⟨(R u108 Z2217 108),Z7284,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3430,(R Z4698 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4787 u76 76) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1108,(R Z5825 u120 120),Z1108,Z1108⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7525 u92 92),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3521⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5029 u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z1701 65),Z6756,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2610,(R Z7752 u92 92),Z2610,Z2610⟩,Z3722⟩,⟨⟨Z476,(R Z5401 u112 112),Z476,Z476⟩,⟨Z1909,Z6903,Z1909,Z1909⟩,(R u126 Z2803 126),Z4088⟩,⟨⟨(R u65 Z849 65),(R Z5658 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2050,Z7147,Z2050,Z2050⟩,(R u126 Z3207 126),(R Z4528 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4840 u76 76) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5855,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u126 Z2393 126),(R Z7594 u92 92),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3569⟩,⟨⟨(R u7 Z305 7),(R (R Z5215 u91 91) u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1744,Z6801,Z1744,Z1744⟩,⟨Z2646,Z7815,Z2646,Z2646⟩,Z3784⟩,⟨⟨Z514,(R Z5458 u91 91),Z514,Z514⟩,⟨Z1951,Z6963,Z1951,Z1951⟩,(R u127 Z2865 127),Z4271⟩,⟨⟨(R u84 Z901 84),(R Z5682 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u121 Z2112 121),Z7220,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3326,Z4583⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4873 u76 76) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6666,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R (R Z2476 u16 16) u44 44) u46 46),(R Z7649 u92 92),(R (R (R Z2476 u16 16) u44 44) u46 46),(R (R (R Z2476 u16 16) u44 44) u46 46)⟩,Z3613⟩,⟨⟨(R u7 Z341 7),Z5301,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1791,(R Z6841 u92 92),Z1791,Z1791⟩,Z2671,Z3833⟩,⟨⟨Z625,(R (R Z5496 u91 91) u120 120),Z625,Z625⟩,⟨Z1973,Z7011,Z1973,Z1973⟩,(R u121 Z2951 121),(R Z4350 u91 91)⟩,⟨⟨Z943,(R (R Z5705 u100 100) u120 120),Z943,Z943⟩,⟨(R u108 Z2164 108),(R Z7254 u92 92),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3385,(R Z4659 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4930 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1416 u20 20) u32 32),Z6735,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨Z2560,(R (R Z7695 u88 88) u92 92),Z2560,Z2560⟩,Z3670⟩,⟨⟨(R u65 Z424 65),(R (R Z5360 u100 100) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1834,Z6875,Z1834,Z1834⟩,(R (R Z2740 u54 54) u61 61),(R (R Z3990 u76 76) u91 91)⟩,⟨⟨Z696,(R (R Z5548 u93 93) u120 120),Z696,Z696⟩,⟨(R u71 Z2010 71),(R Z7085 u92 92),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3032 57),(R Z4478 u100 100)⟩,⟨⟨Z1046,(R Z5770 u112 112),Z1046,Z1046⟩,⟨(R u108 Z2223 108),Z7326,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3445,Z4715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4796 u76 76) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5835 u120 120),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2332,Z7541,Z2332,Z2332⟩,Z3527⟩,⟨⟨Z268,(R Z5038 u112 112),Z268,Z268⟩,⟨Z1712,Z6761,Z1712,Z1712⟩,⟨Z2619,(R Z7757 u92 92),Z2619,Z2619⟩,Z3741⟩,⟨⟨Z486,(R Z5415 u120 120),Z486,Z486⟩,⟨Z1921,Z6909,Z1921,Z1921⟩,(R u126 Z2816 126),Z4115⟩,⟨⟨(R u65 Z856 65),(R Z5663 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2055,Z7176,Z2055,Z2055⟩,(R u127 (R u95 Z3256 95) 127),Z4547⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4845 u76 76) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1242 57),(R Z5990 u92 92),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2402,Z7607,Z2402,Z2402⟩,Z3578⟩,⟨⟨(R u7 Z317 7),(R (R Z5251 u100 100) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1758,Z6812,Z1758,Z1758⟩,⟨Z2652,Z7825,Z2652,Z2652⟩,Z3800⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z5467 u91 91),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1956,Z6974,Z1956,Z1956⟩,Z2885,Z4294⟩,⟨⟨(R u84 Z905 84),(R (R Z5688 u100 100) u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u121 Z2121 121),(R Z7227 u88 88),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3352,(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4883 u76 76) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1339 u94 94),Z6715,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u57 Z2518 57),Z7662,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3641⟩,⟨⟨(R u71 Z364 71),(R Z5316 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1814 u100 100),(R Z6846 u92 92),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2678,Z3841⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z5521 u93 93) u100 100),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1977,Z7039,Z1977,Z1977⟩,(R u121 Z2956 121),(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R u84 Z1000 84),(R Z5725 u112 112),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u108 Z2177 108),Z7266,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3413,(R (R Z4664 u112 112) u120 120)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4949 u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z6740,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7712 u88 88),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3690⟩,⟨⟨(R u65 Z431 65),Z5371,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1844 u44 44),Z6887,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R Z2745 u61 61),(R Z4014 u76 76)⟩,⟨⟨(R u7 Z723 7),(R (R Z5567 u93 93) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2018 71),(R Z7108 u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3046 121),(R (R Z4487 u100 100) u112 112)⟩,⟨⟨(R (R Z1070 u87 87) u93 93),(R Z5783 u120 120),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2233,(R Z7354 u92 92),Z2233,Z2233⟩,Z3456,(R Z4724 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4807 u76 76) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1135 7),(R Z5841 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2344 u125 125),Z7572,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3545⟩,⟨⟨Z289,(R Z5051 u120 120),Z289,Z289⟩,⟨Z1724,Z6773,Z1724,Z1724⟩,⟨Z2630,(R Z7768 u92 92),Z2630,Z2630⟩,Z3760⟩,⟨⟨(R Z490 u76 76),(R (R Z5429 u91 91) u93 93),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1925,Z6914,Z1925,Z1925⟩,Z2826,Z4224⟩,⟨⟨(R Z885 u20 20),(R Z5667 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z2080 u112 112) u120 120),Z7182,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R u64 (R u62 Z3276 62) 64),(R Z4562 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4852 u76 76) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1271 121),Z6210,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2425 u63 63),Z7621,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3585⟩,⟨⟨(R u71 Z326 71),(R Z5270 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1762 u100 100),Z6823,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2659,Z3808⟩,⟨⟨Z554,(R (R Z5478 u91 91) u120 120),Z554,Z554⟩,⟨Z1961,(R Z6986 u88 88),Z1961,Z1961⟩,Z2897,(R (R Z4323 u91 91) u100 100)⟩,⟨⟨Z915,(R Z5693 u100 100),Z915,Z915⟩,⟨(R u121 Z2128 121),Z7233,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3359,(R Z4624 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4887 u76 76) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1355,(R Z6720 u88 88),Z1355,Z1355⟩,⟨(R u121 Z2541 121),Z7673,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3647⟩,⟨⟨Z387,(R (R Z5324 u91 91) u120 120),Z387,Z387⟩,⟨Z1819,Z6858,Z1819,Z1819⟩,(R Z2689 u20 20),Z3862⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5526 u93 93) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u7 Z1987 7),Z7045,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2963 121),(R (R Z4396 u93 93) u112 112)⟩,⟨⟨(R (R (R u84 Z1018 84) u88 88) u92 92),(R (R Z5735 u112 112) u120 120),(R (R (R u84 Z1018 84) u88 88) u92 92),(R (R (R u84 Z1018 84) u88 88) u92 92)⟩,⟨(R Z2210 u44 44),Z7272,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3424,(R Z4682 u120 120)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4964 u91 91),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u1 Z1666 1),Z6745,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2590,(R Z7722 u88 88),Z2590,Z2590⟩,Z3707⟩,⟨⟨Z453,(R Z5387 u120 120),Z453,Z453⟩,⟨Z1893,(R Z6891 u92 92),Z1893,Z1893⟩,Z2757,(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R u1 Z814 1),(R (R Z5574 u93 93) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2023 71),(R Z7129 u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3058 121),(R Z4498 u100 100)⟩,⟨⟨Z1076,(R Z5798 u112 112),Z1076,Z1076⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R Z7491 u92 92),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,Z3498,(R (R Z4769 u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4780 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5818 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2308,(R (R Z7512 u88 88) u92 92),Z2308,Z2308⟩,Z3506⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5000 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z1695 65),Z6752,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2605,(R Z7746 u92 92),Z2605,Z2605⟩,Z3715⟩,⟨⟨Z464,(R Z5398 u112 112),Z464,Z464⟩,⟨Z1902,Z6898,Z1902,Z1902⟩,(R Z2769 u125 125),(R Z4043 u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z5655 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2042,(R Z7136 u92 92),Z2042,Z2042⟩,(R (R Z3119 u92 92) u128 128),Z4520⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4819 u76 76) u93 93) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5848 u112 112),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u126 Z2382 126),(R Z7590 u92 92),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3564⟩,⟨⟨Z296,Z5206,Z296,Z296⟩,⟨Z1735,Z6798,Z1735,Z1735⟩,⟨Z2643,Z7806,Z2643,Z2643⟩,Z3780⟩,⟨⟨Z499,(R (R Z5452 u91 91) u100 100),Z499,Z499⟩,⟨(R (R Z1948 u46 46) u54 54),Z6953,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R Z2851 u63 63),Z4247⟩,⟨⟨(R u84 Z894 84),(R (R Z5677 u100 100) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u57 Z2089 57),Z7214,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3321,(R Z4578 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4864 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6470,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u127 Z2444 127),(R Z7645 u92 92),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3594⟩,⟨⟨(R u7 Z337 7),(R Z5293 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1787,(R Z6833 u88 88),Z1787,Z1787⟩,Z2667,Z3824⟩,⟨⟨Z609,(R (R Z5490 u91 91) u112 112),Z609,Z609⟩,⟨Z1969,(R Z6996 u92 92),Z1969,Z1969⟩,(R u57 Z2946 57),(R (R Z4343 u91 91) u112 112)⟩,⟨⟨(R Z940 u20 20),(R Z5700 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7250 u92 92),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3380,(R Z4651 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4898 u76 76) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1404,Z6726,Z1404,Z1404⟩,⟨(R u121 Z2550 121),(R (R Z7691 u88 88) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3663⟩,⟨⟨(R u65 Z418 65),(R Z5353 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1828,Z6866,Z1828,Z1828⟩,(R (R Z2713 u100 100) u120 120),(R Z3895 u76 76)⟩,⟨⟨(R u80 Z689 80),(R (R Z5539 u93 93) u120 120),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u7 Z1996 7),Z7052,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4470 u100 100)⟩,⟨⟨Z1032,(R Z5765 u120 120),Z1032,Z1032⟩,⟨(R u108 Z2219 108),Z7286,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3433,(R Z4699 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4792 u76 76) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1112,(R Z5829 u120 120),Z1112,Z1112⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7526 u92 92),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3522⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5033 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z1703 65),Z6757,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,(R Z7753 u92 92),Z2611,Z2611⟩,Z3733⟩,⟨⟨Z483,(R Z5405 u120 120),Z483,Z483⟩,⟨Z1911,Z6904,Z1911,Z1911⟩,(R u126 Z2806 126),Z4091⟩,⟨⟨(R u65 Z851 65),(R Z5659 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2052,Z7153,Z2052,Z2052⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z4530⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4841 u76 76) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5860 u120 120),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u126 Z2394 126),(R Z7595 u92 92),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3570⟩,⟨⟨(R u7 Z306 7),(R (R Z5219 u91 91) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1746,(R Z6808 u92 92),Z1746,Z1746⟩,⟨Z2647,Z7817,Z2647,Z2647⟩,Z3786⟩,⟨⟨Z515,(R (R Z5461 u91 91) u120 120),Z515,Z515⟩,⟨Z1952,Z6965,Z1952,Z1952⟩,(R u127 Z2868 127),Z4280⟩,⟨⟨(R u84 Z902 84),(R (R Z5684 u100 100) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u121 Z2115 121),Z7221,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3337,Z4591⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4876 u76 76) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1322,Z6702,Z1322,Z1322⟩,⟨Z2507,(R Z7650 u92 92),Z2507,Z2507⟩,Z3620⟩,⟨⟨(R u7 Z344 7),(R Z5307 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1805,(R Z6842 u92 92),Z1805,Z1805⟩,Z2672,Z3835⟩,⟨⟨Z632,(R (R Z5500 u91 91) u120 120),Z632,Z632⟩,⟨Z1974,Z7017,Z1974,Z1974⟩,(R u121 Z2952 121),(R (R Z4358 u91 91) u120 120)⟩,⟨⟨(R u84 Z947 84),(R Z5710 u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u108 Z2166 108),(R Z7255 u92 92),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3386,(R Z4660 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4931,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1420 u20 20) u32 32),Z6736,(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨Z2576,(R Z7705 u88 88),Z2576,Z2576⟩,Z3675⟩,⟨⟨(R u65 Z427 65),(R Z5361 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1837,Z6876,Z1837,Z1837⟩,(R (R Z2741 u54 54) u61 61),(R (R Z3995 u76 76) u93 93)⟩,⟨⟨(R Z703 u94 94),(R (R Z5552 u93 93) u112 112),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u71 Z2012 71),Z7089,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3033 57),(R Z4480 u100 100)⟩,⟨⟨Z1047,(R (R Z5771 u112 112) u120 120),Z1047,Z1047⟩,⟨(R u108 Z2224 108),(R Z7333 u92 92),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3446,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4801 u76 76) u91 91) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5838 u112 112),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2334,Z7547,Z2334,Z2334⟩,Z3531⟩,⟨⟨Z269,(R (R Z5039 u112 112) u120 120),Z269,Z269⟩,⟨Z1717,Z6763,Z1717,Z1717⟩,⟨Z2620,(R Z7760 u92 92),Z2620,Z2620⟩,Z3754⟩,⟨⟨(R Z487 u76 76),(R (R Z5420 u91 91) u93 93),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1922,Z6910,Z1922,Z1922⟩,(R u126 Z2818 126),(R Z4206 u100 100)⟩,⟨⟨Z864,(R Z5664 u100 100),Z864,Z864⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z7177 u88 88),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,(R u127 (R u95 Z3257 95) 127),Z4548⟩⟩,⟨⟨⟨Z35,(R (R (R Z4846 u76 76) u100 100) u120 120),Z35,Z35⟩,⟨(R u57 Z1244 57),Z6006,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2405,Z7613,Z2405,Z2405⟩,Z3581⟩,⟨⟨(R u71 Z318 71),(R (R Z5255 u100 100) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1759 u100 100),Z6813,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2655,Z7835,Z2655,Z2655⟩,Z3801⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R Z5468 u91 91),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨Z1957,Z6976,Z1957,Z1957⟩,(R u64 Z2886 64),(R Z4303 u120 120)⟩,⟨⟨(R u84 Z906 84),(R (R Z5689 u100 100) u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u121 Z2123 121),(R Z7228 u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3353,(R Z4610 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4884 u76 76) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6717,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u57 Z2521 57),Z7665,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3642⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5320 u91 91) u112 112),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1815 u100 100),(R Z6847 u92 92),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2680,Z3854⟩,⟨⟨Z652,(R (R Z5522 u93 93) u100 100),Z652,Z652⟩,⟨(R u7 Z1981 7),Z7040,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2957 121),(R Z4383 u93 93)⟩,⟨⟨(R u84 Z1006 84),(R Z5729 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2187,Z7267,Z2187,Z2187⟩,Z3415,(R Z4666 u112 112)⟩⟩,⟨⟨⟨Z163,(R (R Z4959 u91 91) u112 112),Z163,Z163⟩,⟨(R (R Z1472 u30 30) u61 61),Z6741,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7713 u88 88),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3691⟩,⟨⟨Z436,(R Z5375 u112 112),Z436,Z436⟩,⟨Z1871,Z6888,Z1871,Z1871⟩,Z2746,(R Z4015 u76 76)⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R (R Z5568 u93 93) u112 112),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R u71 Z2019 71),Z7112,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3047 121),(R (R Z4488 u100 100) u112 112)⟩,⟨⟨(R (R Z1073 u87 87) u93 93),(R Z5786 u120 120),(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨Z2241,(R Z7356 u92 92),Z2241,Z2241⟩,Z3458,(R (R Z4736 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4808 u76 76) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1139 7),(R Z5843 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2345 u125 125),Z7573,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3546⟩,⟨⟨Z290,(R Z5054 u120 120),Z290,Z290⟩,⟨Z1726,Z6774,Z1726,Z1726⟩,⟨Z2632,Z7798,Z2632,Z2632⟩,Z3763⟩,⟨⟨Z491,(R (R Z5443 u91 91) u100 100),Z491,Z491⟩,⟨Z1928,Z6916,Z1928,Z1928⟩,Z2838,(R Z4227 u112 112)⟩,⟨⟨(R Z887 u20 20),(R Z5668 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z7203,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,(R u64 (R u62 Z3278 62) 64),(R Z4564 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4855 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1282 u91 91) u93 93),Z6270,(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨(R Z2427 u63 63),Z7622,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3586⟩,⟨⟨(R u71 Z329 71),(R Z5274 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1764 u100 100),Z6824,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2660,Z3809⟩,⟨⟨Z560,(R (R Z5481 u91 91) u112 112),Z560,Z560⟩,⟨Z1962,(R Z6987 u88 88),Z1962,Z1962⟩,(R u64 Z2898 64),(R Z4330 u91 91)⟩,⟨⟨Z917,(R (R Z5695 u100 100) u120 120),Z917,Z917⟩,⟨Z2131,(R (R Z7238 u88 88) u92 92),Z2131,Z2131⟩,Z3372,(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4890 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1361,(R Z6721 u92 92),Z1361,Z1361⟩,⟨(R u121 Z2542 121),Z7675,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3649⟩,⟨⟨(R u1 Z389 1),(R Z5325 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1821,Z6860,Z1821,Z1821⟩,Z2694,Z3866⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z5528 u93 93) u100 100),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u7 Z1990 7),Z7046,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4410 u93 93) u120 120)⟩,⟨⟨(R (R u84 Z1020 84) u92 92),(R Z5736 u112 112),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z2212 u44 44),Z7273,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3425,(R Z4683 u120 120)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4972 u93 93) u112 112),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u1 Z1672 1),Z6747,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,(R Z7741 u92 92),Z2596,Z2596⟩,Z3708⟩,⟨⟨Z456,(R Z5390 u112 112),Z456,Z456⟩,⟨Z1894,Z6893,Z1894,Z1894⟩,Z2758,(R (R Z4023 u76 76) u112 112)⟩,⟨⟨(R u1 Z817 1),(R (R Z5581 u93 93) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2030,(R Z7130 u92 92),Z2030,Z2030⟩,Z3071,(R (R Z4502 u100 100) u120 120)⟩,⟨⟨Z1077,(R (R Z5799 u112 112) u120 120),Z1077,Z1077⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z7495,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3500,(R (R Z4772 u76 76) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23319 ok23319)
