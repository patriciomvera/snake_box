import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s21129 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 7084369478396991160372) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 792728653582860428) (lf 630578719991365640) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15369789605) (lf 8781695123058330501190) (lf 15369789605) (lf 15369789605)) (lf 3252619)) (node (node (lf 112711552868493) (lf 8412580088802280210486) (lf 112711552868493) (lf 112711552868493)) (node (lf 101167217803412) (lf 6789068428839538032652) (lf 101167217803412) (lf 101167217803412)) (lf 1925349) (lf 98965107179572)) (node (node (lf 12416360585) (lf 918839882200711232) (lf 12416360585) (lf 12416360585)) (node (lf 4362592305) (lf 8560181045397803286550) (lf 4362592305) (lf 4362592305)) (lf 1958079) (lf 9060679764)) (node (node (lf 1026919682161262724) (lf 1053967664244621384) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128656485138570) (lf 6789194543922755797030) (lf 128656485138570) (lf 128656485138570)) (lf 3522875) (lf 1080949679992668188))) (node (node (node (lf 7158066364012550996100) (lf 864790089333997620) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819226795) (lf 6789140484234552836104) (lf 12819226795) (lf 12819226795)) (lf 135805324288199) (lf 9060679691)) (node (node (lf 95667176423558) (lf 1053942375477051446) (lf 95667176423558) (lf 95667176423558)) (node (lf 9076653869361651826838) (lf 7453223273088327909388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16175194347) (lf 102263910105146)) (node (node (lf 18143888236557) (lf 105559156752448) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 7231952423892539605018) (lf 15235326147) (lf 15235326147)) (lf 3260681) (lf 1035953265466703883)) (node (node (lf 2617548809) (lf 1026932873280389196) (lf 2617548809) (lf 2617548809)) (node (lf 5302214727) (lf 8560181054193896308774) (lf 5302214727) (lf 5302214727)) (lf 3178833) (lf 6862999537914772619308))) (node (node (node (lf 11074183301) (lf 8633995059783214399540) (lf 11074183301) (lf 11074183301)) (node (lf 132504104607889) (lf 6494019600652427411464) (lf 132504104607889) (lf 132504104607889)) (lf 66527500755017) (lf 819749699241558060)) (node (node (lf 1812111379) (lf 8855491097756464660534) (lf 1812111379) (lf 1812111379)) (node (lf 12953526453) (lf 882782498147827724) (lf 12953526453) (lf 12953526453)) (lf 13577312605488242360368) (lf 112159246352456)) (node (node (lf 4228112407) (lf 8855464081656258527296) (lf 4228112407) (lf 4228112407)) (node (lf 1026932878448541828) (lf 127550328799264) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 3277079) (lf 128652189565034)) (node (node (lf 7046832137) (lf 131948912263254) (lf 7046832137) (lf 7046832137)) (node (lf 186922681647172) (lf 7453313364872084783152) (lf 186922681647172) (lf 186922681647172)) (lf 3391835) (lf 864785692092792876))) (node (node (node (lf 106507) (lf 8634103146174271488052) (lf 106507) (lf 106507)) (node (lf 12282388627) (lf 8560117987306438590472) (lf 12282388627) (lf 12282388627)) (lf 15638249700) (lf 1080958476085461003)) (node (node (lf 10182981046450943836164) (lf 918836584202731578) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 102816283967642) (lf 6494019607249497178132) (lf 102816283967642) (lf 102816283967642)) (lf 1728691) (lf 112159246417996)) (node (node (lf 15235080355) (lf 6040485960) (lf 15235080355) (lf 15235080355)) (node (lf 57729259986953) (lf 7453277329477995986980) (lf 57729259986953) (lf 57729259986953)) (lf 3457325) (lf 819740899725983772)) (node (node (lf 26941055131685) (lf 131949449314394) (lf 26941055131685) (lf 26941055131685)) (node (lf 15369789635) (lf 8560199078488010473528) (lf 15369789635) (lf 15369789635)) (lf 3391851) (lf 1053936877918912556)))) (node (node (node (node (lf 1335429) (lf 819754093999734836) (lf 1335429) (lf 1335429)) (node (lf 4228259887) (lf 8559955857719852957704) (lf 4228259887) (lf 4228259887)) (lf 128108474179749) (lf 3449251)) (node (node (lf 6346382602072256233604) (lf 864791192066850870) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638307581975) (lf 6272586616372495335436) (lf 34638307581975) (lf 34638307581975)) (lf 1974477) (lf 864791193073483830)) (node (node (lf 101165137297544) (lf 1026926274868215872) (lf 101165137297544) (lf 101165137297544)) (node (lf 106115624272048) (lf 891797393312579610) (lf 106115624272048) (lf 106115624272048)) (lf 925761) (lf 131950455947350)) (node (node (lf 6912532515) (lf 1080990361923141704) (lf 6912532515) (lf 6912532515)) (node (lf 42336231399437) (lf 8560081975002093977638) (lf 42336231399437) (lf 42336231399437)) (lf 3195205) (lf 1080949679992766492))) (node (node (node (lf 4630585349) (lf 864790090541957172) (lf 4630585349) (lf 4630585349)) (node (lf 16040583343) (lf 738665111048454152) (lf 16040583343) (lf 16040583343)) (lf 9076870068535266394278) (lf 837755301926486044)) (node (node (lf 3288473613) (lf 1035927976699150390) (lf 3288473613) (lf 3288473613)) (node (lf 3825655861) (lf 7305658327697637818380) (lf 3825655861) (lf 3825655861)) (lf 16040943791) (lf 1026922978950807610)) (node (node (lf 1279038238836817932) (lf 1080969471202066496) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161633475) (lf 8560172040397571784730) (lf 14161633475) (lf 14161633475)) (lf 3244301) (lf 1080989264223535204)) (node (node (lf 7046832167) (lf 1053954471044661324) (lf 7046832167) (lf 7046832167)) (node (lf 62127843418185) (lf 6789194546121779052586) (lf 62127843418185) (lf 62127843418185)) (lf 3342673) (lf 810742496966901804))) (node (node (node (lf 73735) (lf 1053941275965423668) (lf 73735) (lf 73735)) (node (lf 1080969475564880016) (lf 765686708812726280) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 62129454227529) (lf 94567328710700)) (node (node (lf 10403094675) (lf 8633941019886220738618) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 6051225691885624573972) (lf 34638576050203) (lf 34638576050203)) (lf 132507124957360) (lf 9060401224)) (node (node (lf 1297071879269629968) (lf 8855491103254022799424) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1630279) (lf 7231871364596804927524) (lf 1630279) (lf 1630279)) (lf 3522845) (lf 7084324429206577840156)) (node (node (lf 1400875) (lf 125352379449430) (lf 1400875) (lf 1400875)) (node (lf 47834326425623) (lf 882802289357127728) (lf 47834326425623) (lf 47834326425623)) (lf 3539291) (lf 8633941012189639344172))) (node (node (node (lf 1155211) (lf 1035926878395613236) (lf 1155211) (lf 1155211)) (node (lf 1482805) (lf 7305793433487435923464) (lf 1482805) (lf 1482805)) (lf 61030076604459) (lf 819754097288069172)) (node (node (lf 12147990677) (lf 1080966172667183162) (lf 12147990677) (lf 12147990677)) (node (lf 11732417495893935505438) (lf 891794095449096212) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 8121147479) (lf 1026932871938015243)) (node (node (lf 1351717) (lf 131948912214088) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 7453313358275015016484) (lf 57729796874249) (lf 57729796874249)) (lf 3375413) (lf 819740902141902876)) (node (node (lf 1351106279510458404) (lf 1053967665184194660) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15504007331) (lf 7305793463174249873470) (lf 15504007331) (lf 15504007331)) (lf 3539307) (lf 1035922479141011500)))) (node (node (node (node (lf 1335431) (lf 8855256909476329340980) (lf 1335431) (lf 1335431)) (node (lf 4228243495) (lf 7231817306008113594376) (lf 4228243495) (lf 4228243495)) (lf 65428391796839) (lf 3187075)) (node (node (lf 7527046286980775231620) (lf 1026920777310076982) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015642841255) (lf 8559982881516640485388) (lf 105015642841255) (lf 105015642841255)) (lf 1679533) (lf 100064618512438)) (node (node (lf 85231410240267290920763402) (lf 918839882737614912) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953518256) (lf 6789140494130157486106) (lf 12953518256) (lf 12953518256)) (lf 3227907) (lf 125351037190155)) (node (node (lf 127005875364007) (lf 131949449314376) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495237412451287052) (lf 7453313359374526644262) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3457353) (lf 85769960767516))) (node (node (node (lf 4630683653) (lf 8855301945472603127860) (lf 4630683653) (lf 4630683653)) (node (lf 3288702993) (lf 6494001586253917896712) (lf 3288702993) (lf 3288702993)) (lf 9076870067985174806694) (lf 1026906486276390940)) (node (node (lf 3288604689) (lf 1053942375477100598) (lf 3288604689) (lf 3288604689)) (node (lf 8120639543) (lf 6789167508031340363788) (lf 8120639543) (lf 8120639543)) (lf 7584211049) (lf 102263642062906)) (node (node (lf 10537353364) (lf 1035933474257289280) (lf 10537353364) (lf 10537353364)) (node (lf 46734143692867) (lf 828753594659684384) (lf 46734143692867) (lf 46734143692867)) (lf 3211535) (lf 1080990361923141643)) (node (node (lf 3825606693) (lf 131948912263252) (lf 3825606693) (lf 3825606693)) (node (lf 12396716465226540187664) (lf 7453313361573549899818) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3473749) (lf 7084369473998944649260))) (node (node (node (lf 1237127) (lf 1035926877187522612) (lf 1237127) (lf 1237127)) (node (lf 3959857203) (lf 7305703361494888349704) (lf 3959857203) (lf 3959857203)) (lf 7047258185) (lf 94567328825388)) (node (node (lf 12013723795) (lf 102260219117626) (lf 12013723795) (lf 12013723795)) (node (lf 1414162721943142426) (lf 765693303332274196) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 811091) (lf 128651921014856)) (node (node (lf 2886000675) (lf 112155958018120) (lf 2886000675) (lf 2886000675)) (node (lf 13356253318) (lf 8560036937906308562980) (lf 13356253318) (lf 13356253318)) (lf 3277089) (lf 774704905868115996)) (node (node (lf 129205167038635) (lf 1080992560946430038) (lf 129205167038635) (lf 129205167038635)) (node (lf 190221619183642) (lf 1044931877553176624) (lf 190221619183642) (lf 190221619183642)) (lf 3391845) (lf 94563637723180))) (node (node (node (lf 1155085) (lf 837769591886659638) (lf 1155085) (lf 1155085)) (node (lf 1387137825643986964) (lf 8560181037701221892104) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1630361895557480490) (lf 918833285130780683)) (node (node (lf 10256632915856606773254) (lf 102262635151418) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953575607) (lf 6272586621870053474326) (lf 12953575607) (lf 12953575607)) (lf 7986667575) (lf 1053954472319729740)) (node (node (lf 55528894341157) (lf 131948912230472) (lf 55528894341157) (lf 55528894341157)) (node (lf 50033081294923) (lf 7305766427282834440228) (lf 50033081294923) (lf 50033081294923)) (lf 3506485) (lf 864776895194464284)) (node (node (lf 97318390292645) (lf 1080992561483350122) (lf 97318390292645) (lf 97318390292645)) (node (lf 55531981545509) (lf 891820483728162884) (lf 55531981545509) (lf 55531981545509)) (lf 3441009) (lf 94566053789740)))) (node (node (node (node (lf 1597579) (lf 837768492777685044) (lf 1597579) (lf 1597579)) (node (lf 11879702695) (lf 74772159660040) (lf 11879702695) (lf 11879702695)) (lf 108203214782563847118798918) (lf 102263909990407)) (node (node (lf 1187975) (lf 8633995060882726027318) (lf 1187975) (lf 1187975)) (node (lf 7010591510958326464662) (lf 891789696731185164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 62129856897103) (lf 1080963975187660854)) (node (node (lf 837755303000948874) (lf 8633995066380284166208) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 5033746499) (lf 7305658335394219212826) (lf 5033746499) (lf 5033746499)) (lf 3383707) (lf 131948912263179)) (node (node (lf 1035927981531652230) (lf 112158239801420) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713499443340) (lf 7305793449980110340134) (lf 112713499443340) (lf 112713499443340)) (lf 3440973) (lf 8855491083462813499420))) (node (node (node (lf 13221568645) (lf 1080962874132201524) (lf 13221568645) (lf 13221568645)) (node (lf 106114751783085) (lf 7453232278088559411208) (lf 106114751783085) (lf 106114751783085)) (lf 57731273498697) (lf 85770967646236)) (node (node (lf 11879456909) (lf 8634103147273783115830) (lf 11879456909) (lf 11879456909)) (node (lf 8120705081) (lf 7231952416195958210572) (lf 8120705081) (lf 8120705081)) (lf 62129856716849) (lf 918839882200645643)) (node (node (lf 2214846487) (lf 1053947873035239488) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 891820483057057824) (lf 55531042086981) (lf 55531042086981)) (lf 3195157) (lf 1080992560946429963)) (node (node (lf 7046897701) (lf 126451891093588) (lf 7046897701) (lf 7046897701)) (node (lf 6107619411) (lf 7453367404769078444074) (lf 6107619411) (lf 6107619411)) (lf 3408215) (lf 7084387488397454164012))) (node (node (node (lf 4899086345) (lf 1026919677798596660) (lf 4899086345) (lf 4899086345)) (node (lf 12148170915) (lf 7231952413996934955016) (lf 12148170915) (lf 12148170915)) (lf 8121032777) (lf 1026915282369413164)) (node (node (lf 46732801122323) (lf 1035930175722291258) (lf 46732801122323) (lf 46732801122323)) (node (lf 102816351084699) (lf 8560027921910960783380) (lf 102816351084699) (lf 102816351084699)) (lf 2023651) (lf 131950724382792)) (node (node (lf 12013838499) (lf 1053954470104891464) (lf 12013838499) (lf 12013838499)) (node (lf 57729259987013) (lf 7453250307880231714852) (lf 57729259987013) (lf 57729259987013)) (lf 3522857) (lf 8412526031313100505116)) (node (node (lf 8633859947400709554314) (lf 125352379449434) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6913040483) (lf 8560172056890246201400) (lf 6913040483) (lf 6913040483)) (lf 3539301) (lf 918828887621337132))) (node (node (node (lf 81000834017446539126980612) (lf 7527136373262611120182) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973625493) (lf 1071931485487497224) (lf 101716973625493) (lf 101716973625493)) (lf 131407411962027) (lf 1053941275965161483)) (node (node (lf 12416376981) (lf 1035930176930496570) (lf 12416376981) (lf 12416376981)) (node (lf 12819292335) (lf 8560036930209727168534) (lf 12819292335) (lf 12819292335)) (lf 8121032761) (lf 112159515148364)) (node (node (lf 125906229436549) (lf 128649974726728) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291179273090748661770) (lf 6789167522324991524902) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3359035) (lf 8855301932278463594524)) (node (node (lf 97318390243469) (lf 6789032397843495747592) (lf 97318390243469) (lf 97318390243469)) (node (lf 13134550210374361710628) (lf 1044942872669454404) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3424627) (lf 8855491092258906521644))))) (node (node (node (node (node (lf 1106053) (lf 819754093060210740) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 7231790284410349322248) (lf 1433647) (lf 1433647)) (lf 125909316706469) (lf 3375481)) (node (node (lf 95118293049477) (lf 8486367065097252634678) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 5682272791614206427148) (lf 1499191) (lf 1499191)) (lf 1925325) (lf 98964099989515)) (node (node (lf 1220745) (lf 105558754000960) (lf 1220745) (lf 1220745)) (node (lf 4362592289) (lf 738675003700281370) (lf 4362592289) (lf 4362592289)) (lf 16510730430) (lf 9329115220)) (node (node (lf 8412526040113556504708) (lf 1080989262411497544) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 7305703377987562766374) (lf 1679437) (lf 1679437)) (lf 3162431) (lf 85769960620060))) (node (node (node (lf 872488965) (lf 7527136372163099492404) (lf 872488965) (lf 872488965)) (node (lf 16040452267) (lf 7231862342004387381256) (lf 16040452267) (lf 16040452267)) (lf 131407143526599) (lf 774704907143184412)) (node (node (lf 1187857) (lf 1080963973643927606) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 6494001588452941152268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16175194343) (lf 918836583665713163)) (node (node (lf 15944730714125) (lf 1026926274868314176) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 7453313352777456877594) (lf 13624729795) (lf 13624729795)) (lf 3326217) (lf 1053967664244621323)) (node (node (lf 7046750245) (lf 8855473095452583051340) (lf 7046750245) (lf 7046750245)) (node (lf 7449731147) (lf 8560199068592405823526) (lf 7449731147) (lf 7449731147)) (lf 3211601) (lf 7084360466799689891884))) (node (node (node (lf 13221666949) (lf 8855355988668131672116) (lf 13221666949) (lf 13221666949)) (node (lf 864788446912544912) (lf 6789167505832317108232) (lf 864788446912544912) (lf 864788446912544912)) (lf 8121032807) (lf 819749699509993516)) (node (node (lf 3422724115) (lf 1053942376416755766) (lf 3422724115) (lf 3422724115)) (node (lf 105565532897460) (lf 8560172032700990390284) (lf 105565532897460) (lf 105565532897460)) (lf 16175194289) (lf 112155286896651)) (node (node (lf 10625612834976808796176) (lf 1026926276210622528) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125357547602052) (lf 6272640672762163413028) (lf 125357547602052) (lf 125357547602052)) (lf 3162395) (lf 131950456012912)) (node (node (lf 7046897673) (lf 8053801046) (lf 7046897673) (lf 7046897673)) (node (lf 186922681647124) (lf 8560118009296671146032) (lf 186922681647124) (lf 186922681647124)) (lf 3440987) (lf 864785692227010604))) (node (node (node (lf 221195) (lf 8855464075059188760628) (lf 221195) (lf 221195)) (node (lf 12550824099) (lf 8781478916191355863048) (lf 12550824099) (lf 12550824099)) (lf 16108036326) (lf 1080958477897957420)) (node (node (lf 12147925139) (lf 8855355991966666555450) (lf 12147925139) (lf 12147925139)) (node (lf 855786745484361882) (lf 7305793440084505690132) (lf 855786745484361882) (lf 855786745484361882)) (lf 135255098540210) (lf 112156226453515)) (node (node (lf 12013887651) (lf 125351037141064) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874309) (lf 792723699739787300) (lf 57729796874309) (lf 57729796874309)) (lf 3506477) (lf 819740899860201500)) (node (node (lf 26941055131661) (lf 8855473108646722584676) (lf 26941055131661) (lf 26941055131661)) (node (lf 15369789603) (lf 1044936275599687736) (lf 15369789603) (lf 15369789603)) (lf 3441003) (lf 1080958476085788716)))) (node (node (node (node (lf 1597573) (lf 819754094268170292) (lf 1597573) (lf 1597573)) (node (lf 7449485359) (lf 7231799291609604079624) (lf 7449485359) (lf 7449485359)) (lf 15369543845) (lf 3473785)) (node (node (lf 7526974222789667537028) (lf 918834384642572342) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 65424633159703) (lf 6493947545257412608012) (lf 65424633159703) (lf 65424633159703)) (lf 1974445) (lf 100064618414134)) (node (node (lf 1269787) (lf 1053947873035092032) (lf 1269787) (lf 1269787)) (node (lf 12953567416) (lf 6125057707475405668378) (lf 12953567416) (lf 12953567416)) (lf 3162371) (lf 131950724382806)) (node (node (lf 3691372583) (lf 126451891093576) (lf 3691372583) (lf 3691372583)) (node (lf 44535388872717) (lf 7010591501604692099110) (lf 44535388872717) (lf 44535388872717)) (lf 3162439) (lf 85769960718364))) (node (node (node (lf 1409392645) (lf 8412580087702768582708) (lf 1409392645) (lf 1409392645)) (node (lf 1450033) (lf 8560027915313891016712) (lf 1450033) (lf 1450033)) (lf 8781695141208057757862) (lf 85770967253020)) (node (node (lf 5435957261) (lf 1053942375477067830) (lf 5435957261) (lf 5435957261)) (node (lf 66524279136309) (lf 7453232280287582666764) (lf 66524279136309) (lf 66524279136309)) (lf 16040911023) (lf 1035930178205564986)) (node (node (lf 1279039888305586188) (lf 105561170018368) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15235375299) (lf 747687700647411744) (lf 15235375299) (lf 15235375299)) (lf 3260685) (lf 125352379449351)) (node (node (lf 3825524745) (lf 1080976068808933452) (lf 3825524745) (lf 3825524745)) (node (lf 12396576851988690042896) (lf 7453277332776530870314) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3375445) (lf 8412526040109193527340))) (node (node (node (lf 188423) (lf 1080962874132299828) (lf 188423) (lf 188423)) (node (lf 1080969475564863632) (lf 8560054936911655288840) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 7584161893) (lf 918828887084204043)) (node (node (lf 12013707411) (lf 8855301948771138011194) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 6272586620770541846548) (lf 32439015923739) (lf 32439015923739)) (lf 974947) (lf 125353386082376)) (node (node (lf 1297071879269613584) (lf 1053947873974894656) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 47834058006599) (lf 7305658340891777351716) (lf 47834058006599) (lf 47834058006599)) (lf 3178785) (lf 8412490002516081475612)) (node (node (lf 58827831877675) (lf 1053968763756265558) (lf 58827831877675) (lf 58827831877675)) (node (lf 1540295949585891398) (lf 8560172052492199690288) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3318163) (lf 8855301941074556616748))) (node (node (node (lf 1269899) (lf 8855491096656953032756) (lf 1269899) (lf 1269899)) (node (lf 1387139475112869924) (lf 882780299124572168) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 1630363545429098570) (lf 864790093561856052)) (node (node (lf 12147925125) (lf 102262635135034) (lf 12147925125) (lf 12147925125)) (node (lf 106115691405495) (lf 8560181044298291658772) (lf 106115691405495) (lf 106115691405495)) (lf 8121147447) (lf 1026932874555457612)) (node (node (lf 3557138469) (lf 8053751880) (lf 3557138469) (lf 3557138469)) (node (lf 12101532530700077023300) (lf 828752496758816804) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 3391797) (lf 7084387479601361141788)) (node (node (lf 1351106279510458380) (lf 1080989262948466788) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15772442819) (lf 8560172060188781084734) (lf 15772442819) (lf 15772442819)) (lf 3285391) (lf 1080958476085805100)))) (node (node (node (node (lf 1597575) (lf 819754096281436212) (lf 1597575) (lf 1597575)) (node (lf 7449468967) (lf 693629114774667272) (lf 7449468967) (lf 7449468967)) (lf 61029808365639) (lf 3219847)) (node (node (lf 253969) (lf 1053942375476953142) (lf 253969) (lf 253969)) (node (lf 105015642841239) (lf 738667307118886924) (lf 105015642841239) (lf 105015642841239)) (lf 1080992568731861164) (lf 100064886997046)) (node (node (lf 102814874558611) (lf 918839883140268096) (lf 102814874558611) (lf 102814874558611)) (node (lf 1597507) (lf 8560027925209495666714) (lf 1597507) (lf 1597507)) (lf 3260675) (lf 125353654517850)) (node (node (lf 819750800901554310) (lf 1080976068271833164) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1495239061920055308) (lf 828753596270444582) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3162443) (lf 8855464061865049227292))) (node (node (node (lf 9463472261) (lf 864790092555223092) (lf 9463472261) (lf 9463472261)) (node (lf 7583703085) (lf 6789149491433807593480) (lf 7583703085) (lf 7583703085)) (lf 1908841) (lf 1053928084040663068)) (node (node (lf 5436088337) (lf 1080963973643976758) (lf 5436088337) (lf 5436088337)) (node (lf 4362543157) (lf 7453250294686092181516) (lf 4362543157) (lf 4362543157)) (lf 62129856913489) (lf 102263910498362)) (node (node (lf 10537353356) (lf 1080969471202082880) (lf 10537353356) (lf 10537353356)) (node (lf 46734412161093) (lf 891803990382395424) (lf 46734412161093) (lf 46734412161093)) (lf 3244303) (lf 1080990363735162982)) (node (node (lf 3288637449) (lf 8053801044) (lf 3288637449) (lf 3288637449)) (node (lf 1728595) (lf 828755795293700138) (lf 1728595) (lf 1728595)) (lf 3490133) (lf 8412535047308448284716))) (node (node (node (lf 1368199) (lf 1053941275965440052) (lf 1368199) (lf 1368199)) (node (lf 3959873587) (lf 7453277314084833198088) (lf 3959873587) (lf 3959873587)) (lf 66528037642313) (lf 94564040146955)) (node (node (lf 12013756563) (lf 102260353335354) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 828743699054985236) (lf 105015911276715) (lf 105015911276715)) (lf 811059) (lf 128649974579211)) (node (node (lf 6644097059) (lf 112156226453576) (lf 6644097059) (lf 6644097059)) (node (lf 15436669062) (lf 8781397866791225835556) (lf 15436669062) (lf 15436669062)) (lf 3293473) (lf 6715425576528734748700)) (node (node (lf 102816082649251) (lf 128650914381910) (lf 102816082649251) (lf 102816082649251)) (node (lf 190221619118106) (lf 7305793459875714990136) (lf 190221619118106) (lf 190221619118106)) (lf 3424613) (lf 1053936877918814252))) (node (node (node (lf 42334217805837) (lf 8855274924974350483510) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387139475112755220) (lf 909801896888844296) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 16040943819) (lf 1026919677798285323)) (node (node (lf 10256777031044682629126) (lf 102262635184186) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953575599) (lf 6789140491931134230550) (lf 12953575599) (lf 12953575599)) (lf 2023655) (lf 1080976068271767563)) (node (node (lf 125906229436579) (lf 8053768264) (lf 125906229436579) (lf 125906229436579)) (node (lf 50032947060803) (lf 8560145024297365651492) (lf 50032947060803) (lf 50032947060803)) (lf 3522869) (lf 7527136358968959959068)) (node (node (lf 97318390292621) (lf 6051162634893771505672) (lf 97318390292621) (lf 97318390292621)) (node (lf 57731139018789) (lf 8560181070686570725444) (lf 57731139018789) (lf 57731139018789)) (lf 3482023) (lf 8855464070661142249516)))) (node (node (node (node (lf 1335443) (lf 8412553066105004310580) (lf 1335443) (lf 1335443)) (node (lf 12819243183) (lf 6125057697579801018376) (lf 12819243183) (lf 12819243183)) (lf 108203214782563847118798886) (lf 112159246352395)) (node (node (lf 1433745) (lf 8855355989767643299894) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651925158) (lf 6125057699778824273932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 61030076833871) (lf 1080963975456096310)) (node (node (lf 102264984453258) (lf 8855355995265201438784) (lf 102264984453258) (lf 102264984453258)) (node (lf 13356277955) (lf 6494019610548032061466) (lf 13356277955) (lf 13356277955)) (lf 3178761) (lf 131950724382810)) (node (node (lf 8486322024707295297670) (lf 1080976068271882316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465227) (lf 882796791798988838) (lf 5436465227) (lf 5436465227)) (lf 3457357) (lf 1053928082765594652))) (node (node (node (lf 10000375941) (lf 98964100153396) (lf 10000375941) (lf 10000375941)) (node (lf 132504104607919) (lf 747672310303211528) (lf 132504104607919) (lf 132504104607919)) (lf 7047274597) (lf 85771236081692)) (node (node (lf 11879456905) (lf 8855464076158700388406) (lf 11879456905) (lf 11879456905)) (node (lf 106115288719541) (lf 7453313345080875483148) (lf 106115288719541) (lf 106115288719541)) (lf 7584161873) (lf 1026926277485690944)) (node (node (lf 4228128799) (lf 1080969471202115648) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 1044942872669356064) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 3227925) (lf 1080992562758418538)) (node (node (lf 7046733833) (lf 1080992560946430036) (lf 7046733833) (lf 7046733833)) (node (lf 5839151171) (lf 8560172049193664806954) (lf 5839151171) (lf 5839151171)) (lf 3424599) (lf 8855274919476792344620))) (node (node (node (lf 9740205138888510980100) (lf 1080962874132348980) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148170899) (lf 7305739390291907379208) (lf 12148170899) (lf 12148170899)) (lf 132506789404901) (lf 1035922481624170540)) (node (node (lf 46732801187861) (lf 1053944574500208698) (lf 46732801187861) (lf 46732801187861)) (node (lf 104466155454634) (lf 6789149498030877360148) (lf 104466155454634) (lf 104466155454634)) (lf 2023635) (lf 9060679752)) (node (node (lf 15235063971) (lf 1080976068271767624) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 6789194542823244169252) (lf 40136939708425) (lf 40136939708425)) (lf 3309867) (lf 8855247889082935050268)) (node (node (lf 8633913991695816810634) (lf 126451891093594) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7181475939) (lf 891813886658396216) (lf 7181475939) (lf 7181475939)) (lf 3408231) (lf 8855355984270085161004))) (node (node (node (lf 86321394720901) (lf 864791189650931766) (lf 86321394720901) (lf 86321394720901)) (node (lf 101167217918116) (lf 8781695088973470040072) (lf 101167217918116) (lf 101167217918116)) (lf 131407411765419) (lf 1053941278180196404)) (node (node (lf 1237141) (lf 8855491099955487916090) (lf 1237141) (lf 1237141)) (node (lf 864796144299327662) (lf 7453250300183650320406) (lf 864796144299327662) (lf 864796144299327662)) (lf 1693419988264484920) (lf 125353386082388)) (node (node (lf 810742502000967812) (lf 131948912263240) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 112163810721930) (lf 7010528451209908797478) (lf 112163810721930) (lf 112163810721930)) (lf 3391803) (lf 864776898415689756)) (node (node (lf 11879686309) (lf 7231754255613330292744) (lf 11879686309) (lf 11879686309)) (node (lf 1603336999258325028) (lf 8781695121958818873412) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473779) (lf 1053936878858616876))))) (node (node (node (node (node (lf 1138821) (lf 7527091336166825705524) (lf 1138821) (lf 1138821)) (node (lf 3288719403) (lf 7305577260705321746440) (lf 3288719403) (lf 3288719403)) (lf 15638241477) (lf 3408249)) (node (node (lf 112710479093893) (lf 8633941017687197483062) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772698647) (lf 6051225687487578062860) (lf 31339772698647) (lf 31339772698647)) (lf 1925293) (lf 98965375615028)) (node (node (lf 1515669) (lf 105558888218688) (lf 1515669) (lf 1515669)) (node (lf 4362477601) (lf 765696601867157530) (lf 4362477601) (lf 4362477601)) (lf 991345) (lf 125351037157387)) (node (node (lf 1026919682631049348) (lf 125352379449416) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535388921925) (lf 7453277330577507614758) (lf 44535388921925) (lf 44535388921925)) (lf 3350935) (lf 8855355975473992138780))) (node (node (node (lf 1409359877) (lf 864790090139303988) (lf 1409359877) (lf 1409359877)) (node (lf 12819226791) (lf 7305649318299359805448) (lf 12819226791) (lf 12819226791)) (lf 135805726941383) (lf 819740903148535836)) (node (node (lf 1140957193) (lf 100063611879478) (lf 1140957193) (lf 1140957193)) (node (lf 1515577) (lf 6789149493632830849036) (lf 1515577) (lf 1515577)) (lf 16175194287) (lf 918836587893719098)) (node (node (lf 18143888187405) (lf 1035933474257272896) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 828746999200677914) (lf 14161600707) (lf 14161600707)) (lf 3178765) (lf 1053967666459263076)) (node (node (lf 3825606695) (lf 1035940072535146572) (lf 3825606695) (lf 3825606695)) (node (lf 7449731143) (lf 1044926379995037734) (lf 7449731143) (lf 7449731143)) (lf 3244369) (lf 7527082324569524437036))) (node (node (node (lf 13221798021) (lf 918833288083767348) (lf 13221798021) (lf 13221798021)) (node (lf 1080969475564880044) (lf 7231889363602151653384) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 7047274569) (lf 837764098019508268)) (node (node (lf 5570207763) (lf 1080963974181027894) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 891789697402585100) (lf 1531963) (lf 1531963)) (lf 132507192074417) (lf 9060384840)) (node (node (lf 1297054836638056464) (lf 8855473088855513284672) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1026932878448541828) (lf 6494001601647080685604) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 3473693) (lf 131950724448368)) (node (node (lf 10920940896786848202788) (lf 1035953265466703958) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1531270608053633044) (lf 8781478938181588418608) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3473755) (lf 864785692495446060))) (node (node (node (lf 352267) (lf 1026919679140855860) (lf 352267) (lf 352267)) (node (lf 12550824083) (lf 7231979435594699227144) (lf 12550824083) (lf 12550824083)) (lf 16108036324) (lf 94566053412875)) (node (node (lf 99516339626131) (lf 918836586618650682) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564735) (lf 882786896194338836) (lf 1564735) (lf 1564735)) (lf 2023543) (lf 112159514902604)) (node (node (lf 15235113123) (lf 126450682986568) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 8560081973902582349860) (lf 44535120437257) (lf 44535120437257)) (lf 3522861) (lf 8412535038512355262492)) (node (node (lf 24741897609229) (lf 1035953266674679908) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772475619) (lf 1071957873766563896) (lf 15772475619) (lf 15772475619)) (lf 3457387) (lf 94566053740588)))) (node (node (node (node (lf 1138823) (lf 8412535051706494795828) (lf 1138823) (lf 1138823)) (node (lf 4228243499) (lf 7305586267904576503816) (lf 4228243499) (lf 4228243499)) (lf 1044961022799544484) (lf 3506553)) (node (node (lf 7527046280383705464964) (lf 100061195862070) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93696104730989123407855654) (lf 6789095450437302304780) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1876173) (lf 918834388602028086)) (node (node (lf 32437673631771) (lf 1080969471201968192) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953567408) (lf 6272631660065350516762) (lf 12953567408) (lf 12953567408)) (lf 3187075) (lf 9060679766)) (node (node (lf 6912598055) (lf 1080992560946430024) (lf 6912598055) (lf 6912598055)) (node (lf 1495239061920104516) (lf 7231952430489609371686) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3293511) (lf 1080949679992782876))) (node (node (node (lf 2483134469) (lf 8486367063997741006900) (lf 2483134469) (lf 2483134469)) (node (lf 3288719405) (lf 8781388844198808289288) (lf 3288719405) (lf 3288719405)) (lf 9076843046387410583718) (lf 918820095219302428)) (node (node (lf 2214731785) (lf 1080963973643943990) (lf 2214731785) (lf 2214731785)) (node (lf 4362543159) (lf 8560036924712169029644) (lf 4362543159) (lf 4362543159)) (lf 1080995317913796782) (lf 1053944576715079738)) (node (node (lf 86322065875085) (lf 105559156768832) (lf 86322065875085) (lf 86322065875085)) (node (lf 8338874188302428700867) (lf 891802890870751264) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 3326221) (lf 125353654681700)) (node (node (lf 7046897703) (lf 131948912230484) (lf 7046897703) (lf 7046897703)) (node (lf 101553901283135817486237712) (lf 792726998274670634) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3391829) (lf 8855247897879028072492))) (node (node (node (lf 581639) (lf 98964100251700) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 6789194527430081380360) (lf 1466419) (lf 1466419)) (lf 66527500738633) (lf 918828891312324652)) (node (node (lf 14161191059) (lf 864793391090106426) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814629418) (lf 6789095454835348815892) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 974931) (lf 125351037042699)) (node (node (lf 1335331) (lf 1080969471739166784) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 7453232293481722200100) (lf 56630687899719) (lf 56630687899719)) (lf 3211553) (lf 8633850931400998748188)) (node (node (lf 90067113590792198824411146) (lf 1080990361923141718) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1540295949585891350) (lf 891809488611885104) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3514795) (lf 864785694508711980))) (node (node (node (lf 1400971) (lf 1053941276905127988) (lf 1400971) (lf 1400971)) (node (lf 1387139475112869908) (lf 8560172030501967134728) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1630363545429098538) (lf 98965106786356)) (node (node (lf 99516339626117) (lf 1035930175722405946) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115691405487) (lf 1044916484390387732) (lf 106115691405487) (lf 106115691405487)) (lf 7986798679) (lf 1035940073541779532)) (node (node (lf 6778363941) (lf 6040502344) (lf 6778363941) (lf 6778363941)) (node (lf 12101532526851584983048) (lf 8560118002699601379364) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 3424565) (lf 8412553052910864777244)) (node (node (lf 1351104630041640972) (lf 1053968764695822438) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1876069) (lf 891817185193279550) (lf 1876069) (lf 1876069)) (lf 3309935) (lf 94566053756972)))) (node (node (node (node (lf 1204363) (lf 7084387492795500675124) (lf 1204363) (lf 1204363)) (node (lf 7449600047) (lf 882780298318970888) (lf 7449600047) (lf 7449600047)) (lf 65428391780423) (lf 3416479)) (node (node (lf 81605370723245044590002182) (lf 1080963973643829302) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642742935) (lf 765688905285763084) (lf 105015642742935) (lf 105015642742935)) (lf 1957999) (lf 1053942377423388726)) (node (node (lf 85772310036618) (lf 8412634137495366893632) (lf 85772310036618) (lf 85772310036618)) (node (lf 4765294659) (lf 6272640667264605274138) (lf 4765294659) (lf 4765294659)) (lf 3285391) (lf 126450683035659)) (node (node (lf 1035923583015338118) (lf 112158239785036) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980237) (lf 8560118003799113007142) (lf 13758980237) (lf 13758980237)) (lf 3195211) (lf 1026906485001322524))) (node (node (node (lf 10000343173) (lf 918833285130944564) (lf 10000343173) (lf 10000343173)) (node (lf 7583834161) (lf 7231871349203642138632) (lf 7583834161) (lf 7583834161)) (lf 62129454243941) (lf 1080949681804935196)) (node (node (lf 5436219409) (lf 100063611928630) (lf 5436219409) (lf 5436219409)) (node (lf 66524816023605) (lf 6789194529629104635916) (lf 66524816023605) (lf 66524816023605)) (lf 7584211025) (lf 105562176553024)) (node (node (lf 10537304204) (lf 105561170034752) (lf 10537304204) (lf 10537304204)) (node (lf 55530505183301) (lf 91264834125856) (lf 55530505183301) (lf 55530505183301)) (lf 3260687) (lf 126451891093515)) (node (node (lf 7046832165) (lf 1080989262411497556) (lf 7046832165) (lf 7046832165)) (node (lf 5839167571) (lf 8560118005998136262698) (lf 5839167571) (lf 5839167571)) (lf 3539285) (lf 8855256905078282829868))) (node (node (node (lf 1630343) (lf 1080962874132316212) (lf 1630343) (lf 1630343)) (node (lf 12282405043) (lf 792708306576998408) (lf 12282405043) (lf 12282405043)) (lf 8121098345) (lf 94567328858156)) (node (node (lf 14161240211) (lf 102260621770810) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 7305649324896429572116) (lf 105015911276699) (lf 105015911276699)) (lf 679987) (lf 131950455947336)) (node (node (lf 11208532131) (lf 1026932871938015304) (lf 11208532131) (lf 11208532131)) (node (lf 126457193447558) (lf 6494019616045590200356) (lf 126457193447558) (lf 126457193447558)) (lf 3424553) (lf 7084360458003596869660)) (node (node (lf 129205167022243) (lf 131949449314390) (lf 129205167022243) (lf 129205167022243)) (node (lf 1558295504352788506) (lf 7453367412465659838520) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3457381) (lf 1080958476085690412))) (node (node (node (lf 80999653353768227677749252) (lf 837769594302578742) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716973740197) (lf 8560199052099731406856) (lf 101716973740197) (lf 101716973740197)) (lf 16040943787) (lf 1026919680415924276)) (node (node (lf 100065692762246) (lf 8855464078357723643962) (lf 100065692762246) (lf 100065692762246)) (node (lf 12819325111) (lf 8560027923010472411158) (lf 12819325111) (lf 12819325111)) (lf 2023607) (lf 1080976070084001868)) (node (node (lf 99517413499013) (lf 125351037190216) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979623499) (lf 8560172045895129923620) (lf 58829979623499) (lf 58829979623499)) (lf 3408183) (lf 8412580074508629049372)) (node (node (lf 95119232770189) (lf 6272523563778688778248) (lf 95119232770189) (lf 95119232770189)) (node (lf 1603338648727339076) (lf 909834882237677636) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3359091) (lf 1026915281094344748)))) (node (node (node (node (lf 1597587) (lf 8855274923874838855732) (lf 1597587) (lf 1597587)) (node (lf 16040468655) (lf 6272631650169745866760) (lf 16040468655) (lf 16040468655)) (lf 131407277777095) (lf 9060384779)) (node (node (lf 1433739) (lf 918834387595395126) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651925142) (lf 6493992581253686394892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 13503521126143398363182) (lf 100064618807350)) (node (node (lf 1286173) (lf 918839885153534016) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 6789167515727921758234) (lf 13624713411) (lf 13624713411)) (lf 3211529) (lf 9060679770)) (node (node (lf 3288653861) (lf 112158239834188) (lf 3288653861) (lf 3288653861)) (node (lf 5436465223) (lf 8560172046994641551398) (lf 5436465223) (lf 5436465223)) (lf 3490125) (lf 1080949680529866780))) (node (node (node (lf 11074117765) (lf 918833285667848244) (lf 11074117765) (lf 11074117765)) (node (lf 106114751766673) (lf 8560036922513145774088) (lf 106114751766673) (lf 106114751766673)) (lf 62129454243913) (lf 810742494416699403)) (node (node (lf 96766755176584) (lf 1026920778652483638) (lf 96766755176584) (lf 96766755176584)) (node (lf 12416639157) (lf 828739302619283468) (lf 12416639157) (lf 12416639157)) (lf 62129454063665) (lf 105562176946240)) (node (node (lf 2080595991) (lf 105561170067520) (lf 2080595991) (lf 2080595991)) (node (lf 125358017388738) (lf 108857020432416) (lf 125358017388738) (lf 125358017388738)) (lf 3211543) (lf 128651921129578)) (node (node (lf 3825606665) (lf 128650914381908) (lf 3825606665) (lf 3825606665)) (node (lf 5839151123) (lf 8560181056392919564330) (lf 5839151123) (lf 5839151123)) (lf 3490135) (lf 837764096744439852))) (node (node (node (lf 79174032212100) (lf 98964100300852) (lf 79174032212100) (lf 79174032212100)) (node (lf 12550856883) (lf 7453313342881852227592) (lf 12550856883) (lf 12550856883)) (lf 131957033582820) (lf 1053936877918584843)) (node (node (lf 46732801122309) (lf 1080966172667084858) (lf 46732801122309) (lf 46732801122309)) (node (lf 104466155454618) (lf 7305658332095684329492) (lf 104466155454618) (lf 104466155454618)) (lf 2023603) (lf 8053653515)) (node (node (lf 11476983971) (lf 112158239719496) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 7231916400593078714404) (lf 57729796874311) (lf 57729796874311)) (lf 3375405) (lf 810733702887145500)) (node (node (lf 8633913991695749628042) (lf 1080992560946430042) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7181492323) (lf 8560181064089500958776) (lf 7181492323) (lf 7181492323)) (lf 3457383) (lf 918828890037256236))) (node (node (node (lf 95118293082253) (lf 864791189785149494) (lf 95118293082253) (lf 95118293082253)) (node (lf 101167217918100) (lf 6051198665889813790732) (lf 101167217918100) (lf 101167217918100)) (lf 1071985919098699946) (lf 1080962874132037643)) (node (node (lf 1237129) (lf 1053944575440011322) (lf 1237129) (lf 1237129)) (node (lf 1581121) (lf 882787995705966614) (lf 1581121) (lf 1581121)) (lf 2023663) (lf 126452897726548)) (node (node (lf 1026919682631049378) (lf 8053801032) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128656552321162) (lf 7453250308979743342630) (lf 128656552321162) (lf 128656552321162)) (lf 3440955) (lf 1026906483658915868)) (node (node (lf 11879686285) (lf 7305541231908302716936) (lf 11879686285) (lf 11879686285)) (node (lf 1603338648727093284) (lf 8560199086184591867974) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3506547) (lf 1080958476622889004))))) (node (node (node (node (node (lf 1204357) (lf 819754093865517108) (lf 1204357) (lf 1204357)) (node (lf 3288719399) (lf 666607517010395144) (lf 3288719399) (lf 3288719399)) (lf 15638241445) (lf 3424633)) (node (node (lf 112711552966797) (lf 8855301946572114755638) (lf 112711552966797) (lf 112711552966797)) (node (lf 30239992635415) (lf 6125012663782550487052) (lf 30239992635415) (lf 30239992635415)) (lf 1974501) (lf 837769595577647158)) (node (node (lf 1515657) (lf 105559156654144) (lf 1515657) (lf 1515657)) (node (lf 106115691389105) (lf 828746997589868570) (lf 106115691389105) (lf 106115691389105)) (lf 991297) (lf 128649974693899)) (node (node (lf 1368103) (lf 1053968763756265544) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 792724799251415078) (lf 44535388921869) (lf 44535388921869)) (lf 3547567) (lf 918820093944234012))) (node (node (node (lf 2483101701) (lf 864790090273521716) (lf 2483101701) (lf 2483101701)) (node (lf 16040452263) (lf 7453223270889304653832) (lf 16040452263) (lf 16040452263)) (lf 9076870068535266394310) (lf 819740903416971292)) (node (node (lf 2214731789) (lf 1026920777310191670) (lf 2214731789) (lf 2214731789)) (node (lf 35737953558581) (lf 7231871351402665394188) (lf 35737953558581) (lf 35737953558581)) (lf 16040943847) (lf 102263910252602)) (node (node (lf 1279039888305635348) (lf 1053947873035190336) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235342531) (lf 7305793443383040573466) (lf 15235342531) (lf 15235342531)) (lf 3195149) (lf 1080989262411497483)) (node (node (lf 3288653833) (lf 8855491109851092566092) (lf 3288653833) (lf 3288653833)) (node (lf 44535523156041) (lf 8781695105466144456742) (lf 44535523156041) (lf 44535523156041)) (lf 3260753) (lf 810742496698466348))) (node (node (node (lf 1105927) (lf 1026919677798547508) (lf 1105927) (lf 1105927)) (node (lf 1080961229026328720) (lf 7453250292487068925960) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 66528037642341) (lf 94567060275244)) (node (node (lf 1812127763) (lf 864793388674187322) (lf 1812127763) (lf 1812127763)) (node (lf 34638576115739) (lf 8560199054298754662412) (lf 34638576115739) (lf 34638576115739)) (lf 16175145137) (lf 5637734411)) (node (node (lf 1297071879269629980) (lf 1035933475465379904) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 125358017388676) (lf 6789149506826970382372) (lf 125358017388676) (lf 125358017388676)) (lf 3490077) (lf 6641602571436743295004)) (node (node (lf 10920940896786848186376) (lf 1080989262411497558) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 186922681532436) (lf 7305793455477668479024) (lf 186922681532436) (lf 186922681532436)) (lf 3490139) (lf 8412580083304722071596))) (node (node (node (lf 614411) (lf 8855473082258443518004) (lf 614411) (lf 614411)) (node (lf 6863008549520194945170) (lf 855758701360300040) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1925227) (lf 94567329103916)) (node (node (lf 10537312389) (lf 1026922976333430842) (lf 10537312389) (lf 10537312389)) (node (lf 35738356244535) (lf 8560172037099036901396) (lf 35738356244535) (lf 35738356244535)) (lf 8121147495) (lf 1026932874287022156)) (node (node (lf 8338730055520019054755) (lf 128649974677576) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259970569) (lf 7305739405685070168100) (lf 57729259970569) (lf 57729259970569)) (lf 3309873) (lf 8855256896282189807644)) (node (node (lf 26941055082509) (lf 8855491123045232099428) (lf 26941055082509) (lf 26941055082509)) (node (lf 15504007363) (lf 8781695115361749106744) (lf 15504007363) (lf 15504007363)) (lf 3506539) (lf 1026915279752052780)))) (node (node (node (node (lf 1204359) (lf 8633895980591412068404) (lf 1204359) (lf 1204359)) (node (lf 7449468971) (lf 675614716265152520) (lf 7449468971) (lf 7449468971)) (lf 1892455) (lf 3539321)) (node (node (lf 7527046286980976582794) (lf 100061598515254) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015777091751) (lf 7305604284502109274124) (lf 105015777091751) (lf 105015777091751)) (lf 1876141) (lf 918834388870463542)) (node (node (lf 50031738724379) (lf 105561169920064) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115624272048) (lf 6493992588950267789338) (lf 106115624272048) (lf 106115624272048)) (lf 3195139) (lf 9329115222)) (node (node (lf 6912663591) (lf 128650914381896) (lf 6912663591) (lf 6912663591)) (node (lf 1495239061920104460) (lf 7305739406784581795878) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3408201) (lf 85769960734748))) (node (node (node (lf 4630618117) (lf 8633941016587685855284) (lf 4630618117) (lf 4630618117)) (node (lf 4362477613) (lf 6272640657369000624136) (lf 4362477613) (lf 4362477613)) (lf 9076870068535266164902) (lf 85771235835932)) (node (node (lf 5435957257) (lf 100063611895862) (lf 5435957257) (lf 5435957257)) (node (lf 66524816023607) (lf 6494019602851450667020) (lf 66524816023607) (lf 66524816023607)) (lf 1974385) (lf 1080966174479351866)) (node (node (lf 86321998758028) (lf 1026926274868330560) (lf 86321998758028) (lf 86321998758028)) (node (lf 1613893) (lf 1044925280483049504) (lf 1613893) (lf 1613893)) (lf 3162383) (lf 1053968763756265483)) (node (node (lf 7046750217) (lf 8053768276) (lf 7046750217) (lf 7046750217)) (node (lf 12396716465226540220432) (lf 7231952432688632627242) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3424597) (lf 810742498980167724))) (node (node (node (lf 1122439) (lf 1026919677798563892) (lf 1122439) (lf 1122439)) (node (lf 3691421747) (lf 7231916385199915925512) (lf 3691421747) (lf 3691421747)) (lf 8121032805) (lf 94567328809004)) (node (node (lf 10403111059) (lf 918836583665827898) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814629402) (lf 738671705165398036) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 974899) (lf 126452897726536)) (node (node (lf 2617548835) (lf 112155823800392) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 747687703466000420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3244321) (lf 8855211860285916020764)) (node (node (lf 102815948431523) (lf 126451891093590) (lf 102815948431523) (lf 102815948431523)) (node (lf 190221619183690) (lf 8560181059691454447664) (lf 190221619183690) (lf 190221619183690)) (lf 3375461) (lf 918828887084433452))) (node (node (node (lf 1663115) (lf 1080962874669400116) (lf 1663115) (lf 1663115)) (node (lf 11363446580124630417428) (lf 891787498379329544) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1630363545428901930) (lf 98960878764043)) (node (node (lf 810733704834072708) (lf 1080966172667199546) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953575611) (lf 6051225692985136201750) (lf 12953575611) (lf 12953575611)) (lf 7986798647) (lf 1053954470104891403)) (node (node (lf 6778429477) (lf 128649974693960) (lf 6778429477) (lf 6778429477)) (node (lf 1663051) (lf 8781478931584518651940) (lf 1663051) (lf 1663051)) (lf 3473717) (lf 837755300651417628)) (node (node (lf 1351106279510409228) (lf 1080990362460094566) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 57731139264581) (lf 8560181067388035842110) (lf 57731139264581) (lf 57731139264581)) (lf 3408241) (lf 1080958476085837868)))) (node (node (node (node (lf 1335435) (lf 7527109350565335220276) (lf 1335435) (lf 1335435)) (node (lf 11879702699) (lf 891787497707929608) (lf 11879702699) (lf 11879702699)) (lf 61029808136231) (lf 3383707)) (node (node (lf 1187979) (lf 100063611781174) (lf 1187979) (lf 1187979)) (node (lf 135802505322647) (lf 828739301008474124) (lf 135802505322647) (lf 135802505322647)) (lf 62129856929895) (lf 1053942377691824182)) (node (node (lf 102265051635850) (lf 8486421113790339317824) (lf 102265051635850) (lf 102265051635850)) (node (lf 5033730115) (lf 6789149501329412243482) (lf 5033730115) (lf 5033730115)) (lf 3318163) (lf 128652189450330)) (node (node (lf 1035927981061849222) (lf 1080976068271849548) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758931085) (lf 8781478932684030279718) (lf 13758931085) (lf 13758931085)) (lf 3375437) (lf 1035913684256079900))) (node (node (node (lf 11074084997) (lf 98961684234292) (lf 11074084997) (lf 11074084997)) (node (lf 91882494649641645491191824) (lf 7305658325498614562824) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 66527500755045) (lf 85769960259591)) (node (node (lf 9731940489) (lf 8486529194683838267446) (lf 9731940489) (lf 9731940489)) (node (lf 8120639541) (lf 7453277316283856453644) (lf 8120639541) (lf 8120639541)) (lf 7584210993) (lf 105557948629003)) (node (node (lf 2214846491) (lf 1026926274868363328) (lf 2214846491) (lf 2214846491)) (node (lf 55531042054213) (lf 101160438923296) (lf 55531042054213) (lf 55531042054213)) (lf 3293455) (lf 126453166309478)) (node (node (lf 3825508361) (lf 125352379449428) (lf 3825508361) (lf 3825508361)) (node (lf 6107603027) (lf 7453340383171314171946) (lf 6107603027) (lf 6107603027)) (lf 3359063) (lf 819749698234925100))) (node (node (node (lf 1122313) (lf 98964100268084) (lf 1122313) (lf 1122313)) (node (lf 12550840499) (lf 8560081958509419560968) (lf 12550840499) (lf 12550840499)) (lf 7584161865) (lf 1026915279751708683)) (node (node (lf 1220629) (lf 1026922976333332538) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 738671708118220820) (lf 105015911211163) (lf 105015911211163)) (lf 1666396739890462770) (lf 131948912115723)) (node (node (lf 11476967587) (lf 1035940071326974024) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 6789167521225479897124) (lf 44535120453701) (lf 44535120453701)) (lf 3457321) (lf 810733700471226396)) (node (node (lf 6862972516324592599178) (lf 1080989262411497562) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1859683) (lf 882806687403638840) (lf 1859683) (lf 1859683)) (lf 3506533) (lf 94566053642284))) (node (node (node (lf 81000833945388945089052676) (lf 864791188845625398) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 99517816152213) (lf 1044909887320621064) (lf 99517816152213) (lf 99517816152213)) (lf 15772246187) (lf 1053941277911760948)) (node (node (lf 10134659209) (lf 1026922977675739194) (lf 10134659209) (lf 10134659209)) (node (lf 12819325103) (lf 6789149499130388987926) (lf 12819325103) (lf 12819325103)) (lf 16577781943) (lf 112158239719431)) (node (node (lf 125906229502117) (lf 126450683035720) (lf 125906229502117) (lf 125906229502117)) (node (lf 99739700883462732043010058) (lf 891802891542118436) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3424567) (lf 8633941003393546321948)) (node (node (lf 11611234445) (lf 6493884492663606050824) (lf 11611234445) (lf 11611234445)) (node (lf 1603338648727339044) (lf 8560199085085080240196) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3391859) (lf 1035922480349102124)))) (node (node (node (node (lf 1597603) (lf 837768494790950964) (lf 1597603) (lf 1597603)) (node (lf 11745452199) (lf 6493992579054663139336) (lf 11745452199) (lf 11745452199)) (lf 131407277777063) (lf 131950455947275)) (node (node (lf 1433735) (lf 1026920777310175286) (lf 1433735) (lf 1433735)) (node (lf 9076626847213796245654) (lf 6789140486433576091660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 13503516619794991923246) (lf 100064887242806)) (node (node (lf 18143888236565) (lf 105558888316992) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 8560054946807259938842) (lf 14161584323) (lf 14161584323)) (lf 3227913) (lf 9329115226)) (node (node (lf 3825524773) (lf 8855464088253328293964) (lf 3825524773) (lf 3825524773)) (node (lf 7449747535) (lf 891803991053746214) (lf 7449747535) (lf 7449747535)) (lf 3539277) (lf 6715425585324827770924))) (node (node (node (lf 13221601413) (lf 8412634130898297126964) (lf 13221601413) (lf 13221601413)) (node (lf 132504104607917) (lf 8781397851398063046664) (lf 132504104607917) (lf 132504104607917)) (lf 7584161895) (lf 810742500255236140)) (node (node (lf 1543675923) (lf 1035927977907241014) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 8560117989505461846028) (lf 12953526455) (lf 12953526455)) (lf 7583965233) (lf 105562445381696)) (node (node (lf 4228112411) (lf 8634103152771341254720) (lf 4228112411) (lf 4228112411)) (node (lf 112163408068740) (lf 1044943972181000224) (lf 112163408068740) (lf 112163408068740)) (lf 3227927) (lf 128650914381835)) (node (node (lf 7046897713) (lf 131949449314388) (lf 7046897713) (lf 7046897713)) (node (lf 14161559698) (lf 8560199070791429079082) (lf 14161559698) (lf 14161559698)) (lf 3359067) (lf 864785691287486508))) (node (node (node (lf 1138699) (lf 8486529193584326639668) (lf 1138699) (lf 1138699)) (node (lf 12282388643) (lf 828737103596027912) (lf 12282388643) (lf 12282388643)) (lf 131957033582820) (lf 1053936880133685292)) (node (node (lf 10182836931262867980292) (lf 102262635036730) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 104466155389082) (lf 747678907372978196) (lf 104466155389082) (lf 104466155389082)) (lf 1859763) (lf 9329115208)) (node (node (lf 12013854883) (lf 5772050504) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 7305703376888051138596) (lf 44535120453641) (lf 44535120453641)) (lf 3440941) (lf 6863008536317934354460)) (node (node (lf 1417261) (lf 128650914381914) (lf 1417261) (lf 1417261)) (node (lf 15504023779) (lf 909828285167910968) (lf 15504023779) (lf 15504023779)) (lf 3359083) (lf 1026915279752036396))) (node (node (node (lf 112710479126669) (lf 864791190053584950) (lf 112710479126669) (lf 112710479126669)) (node (lf 99517749035156) (lf 6272559594774731063308) (lf 99517749035156) (lf 99517749035156)) (lf 1974507) (lf 1080962875944468532)) (node (node (lf 1515671) (lf 1080966173204283450) (lf 1515671) (lf 1515671)) (node (lf 35738356162593) (lf 891795194960723990) (lf 35738356162593) (lf 35738356162593)) (lf 2023615) (lf 128649974677515)) (node (node (lf 1026915284114751620) (lf 1035953265466703944) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053954476615417994) (lf 8560054953404329705510) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 3506491) (lf 1053928081825792028)) (node (node (lf 11611185293) (lf 7453115184498247565320) (lf 11611185293) (lf 11611185293)) (node (lf 15638241507) (lf 1044943972181082182) (lf 15638241507) (lf 15638241507)) (lf 3539315) (lf 6863008549512073887796))))))
set_option maxRecDepth 524288 in
private def p21129 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ac5c44cd9837e06940de8a3c99af0f6c1fd46e799ae1b0419b86e699af0ce419986ca99ab14144a44cd38a0e334628489f0999f14244f04ccd88fa120c1bd4ccb80460e1c03b4cc981a6046a663c48d091e0242662c0cf01e9330e16b822105f530b616b8c2c998307f4125c0b901190916125809b048932fe175825d05b5021e0438134997b0f641fb4cbb81d209f265cc0c902310f8e1fa85930bc50d1e1f18390867b0cf40058346996f15cc1354cb584ae0b82659c5ad0ba20fd426883c0995b05dc13f473185820a02397c5a90ab91c862d7857c87c716a42cb43e187c60f8401047158e2a1cbc39847158e2a17142ef87208e2b32b438a4cb181b604a2657c56503d932b6031806707a532ae11f830c995304140984ca78b361712652c25105a1328e0ab81d88e6b019c0328ca08e5f141439a472180ce0194243847f0e421cbc650c3db08e1327e1db83d4993b30bc0508069026531fe63f841a993700fc0454c8180520d6c1a78c8100b53266019808a992f01ac050800f0229325606982570231150601c8c16828305041448540884705f40bf825904f90c9e211842509c50c96193832509c5324e2df85c3079d324610e850298f7095413d4c79991607a2631c02306ca0e2c02d8c7300ed307e0028c168c2f051403b85270a99184e11480a08a5301d406f853b0a51184618d83508c1309441664601871601da000cc1f000117b62f685208bff306c0bf45fd8b02135a2d0c5130ad10ebe29785a1075d150e2048342822316f42fd40c7818e04dc29485250a5614fc2a185510a8204440a18283058a0bf417d45f386360d0a2f6c55102890c86190831f09c517ae01e81ff072e0232150c3b706660f0214cc29909ba0a822f2c0af18f503c609c80f08ba7018463c45cd8082318a02dc04900b50446031811080f3018403c434f809a0d3a03ac06100e90de6033837881e7012c079437780ce0dda03bc06100ed16fe30485be8b7718242dd45778c1215da2aac6090aa9164e30485d28a231804288453b8c0214ea297c6110a5d142e308850a8b0f18442c945818b0e16022b9c5870ae515962c385648ab3161c2ac45498b0e15222e3c5cd0b8d16f62e685bc8b6717342d9459d8b9a16722a3c5cd0a8d177e2f985e48bbb17cc2ee459b8be6166a2c8c5f30b2117562f985d48a27185c28945a98c2e177a2c2c5850b51172e2e585ec8aa317ac2a8450f8c26143a2c4c6130b11135e2ff84d68bf717f426b45f58bf6135a289c5f509ad000628980008a231444000450f8a1e0002285c50b000131be0298c6e986301b46184c2b80da30aa616c06d185902460348090811b01a4046419380a6064a1bfc06f06fd066e029819a832f014c0cb419580a606520ccc0530331077603681dc83af01b40eb41d980da07620edc06d03b530460368c1081eb014407a408b80d2022a044c0690111023e034808e980f01ac603411580d6045208cc06b02310d4e02a8352991f0c8c1a8405d806e0172646c1ed191715bc2b0c5f30ac1322601980b7182d0d5602a83548a8718442a140f1817e03c2643c01d0689304e0aa817e8a6b01b460940958a6a0252642c4b90759320e17f81429903162c28d4c7f8bee176a2cac6130b2931f6036821701410df6037837c98f70d941d5477185fe1dc263cc02300f1185628f85a48a5f14bc04a45f78c2a17dc26b455b8b96156a63bcc4d18cd316662c809498eb00f40fa815702f514c62988094851f05541474c738a3e14a2629c05318a5073603281cc8af718542bd4c71809202b409c814301e214fc2a74c5d80d202e40fc8c5c98df08640c94c6d8ade155e2f9855698a708646294c5f84a205ac62f45c18c2a1702303c6090c0d14de29b80948b5b18542d64c6b84a209b2634c251059d319e128826a8acf02dc2b34c65821e3182631c27902f531861288c5e8a3f180428f4c5f84d6311416745798c2e15e2293c6130a4d315e26b8c570b9d317601e808898b7025403b8c598a5e1844292456780d200cc04445338a6602522a0c04b01e1145628a80948a7f180429f45158a2a14d228bc5170acd0a3e1128053051e064a28ac5150a8203c22c5c6110b15045e03581168a1b0254297850d0a96051229cc6130a71315e30b85f4830b01b40c2438180de0e022f0c6150bc1061611081da82fb05f4004818498ab014c1128c5382aa064a628c00b003e05ea08dc06b0235313e2518502988b31142bc416182be05842714127821e049a626c6050ad718542b54c4b89da0d341e54c4984aa09f2623c03d02fd311630b85688bf30edc1e145bf8bf2135a2d7c6090b5d146628c85bf079d310e1e882cf0aff171c2e6857e98830f041e78c3f8b5630f630b85be98770f4461cc4d70b8618242fc45b78c2e16da61bc2dd05be098c0ec456d8c1215b261ac24104760282619c3b907a130c60b2822303b130be03f8132985b08840eb4c2b843e0762614c3b50781309e16e82e1184b01b40ab822103b1308e17782dc98430c8c1bd45838c22160a60fc5eb0a81307612b827a983705640ad84e286a301541a84c19819a0efa02ec04f0176017260bc04f00b93056279845c86f701bc1bd4c138446076a608c15d03ad303e1ba846e981b18142e8c6150ba1302e1ba83d4981303540984c0781aa0452602c25305ce0b32601c3b9079d) (ReplayFast.packedGroup 6 0x1ca60d381a116b51c7e029805104aa0a7a38dc055009e296c0d08b668e1713b40888c4a8533014c02882f105311c2618e837a8deb13d428146f182c2064a372c06500c6292416b8a128db30cac27146af8132025c18e804300411aae08e82c5021e045c50946a7826604d4064811a8d4b303c350c5df0b891a6e2d48568899b139c27484eb09ca133426585050a0e1a6c2f385c7115a24cc384870b139a0bc428189c10956129c1e883cf014227440858375132e30bc3c6810f11de097416e469b915a24cc4e682f10a06270424a84a713a211ac23683750392265c24887eb039632fc47743ef8ad215cc289860f07de13ea349c253021e30ea347c4d304dd1a1e19b867f87b60fd2331c4cd099e33e232fc2bd1891194619a844d07e919160b7826f0ade15c42ea85b307ee13441e14635866e32ca314c38d0c4f16742eb43e387b60f8c235462387b6173c2d4846a8c33125c1ee846a8a6f001c64343c982da08bc0f7413d80be122c09e848f08bd04f624e809d002e064c02f848b0a6e04f434d873307921d1209ec50502790f26158818f172904f624e809d002e064c09e805f19d61cdc34f84ef031e094c57c848f0e5a0f6439b801906aa1c3c5d083c918fe125c2428740893b017c2458285850a1d1422c86d8850b141422b86de83370f6c1fb818b996e176209ec05f09161abc28286b280bf066c3598ce903361acc34382b100be14dc322806919da122431486a500e62afc22c86a080bf14dc0cd86b30c8a1a1c675809d012e01a4002801703260ac4142818b031e1aac60b845b0d5205fc0b68a21153e0294579806b162201bc5b486ab095e186402f813d094612745b742858c8a01a40368b79154a078c2638b80833733b431386230a6e33ac333863b03361c7c3338ced0c760274036801700d6043c241874103962c74578828503262c520cdcceb013a01bc034806d002e01ac37c80730c6a072c3a0871f021e19440cd865587ca129c23e463580d201b40358bb7151118ce2798c4e8c5f0b94281462d802e064a313c69f0c47188c676862d0c4e1a4c087862e80030004078462f80d201b403585050d3611fc34b81cb151201cc244868e8c5b188c676862d0a6e33ac317850500da01ac24484830e361cec08781cb0cbd18be282809d00d20064036801700d618bc37a871b00e6043c54486510396066c39d84a707ca3332317c47f0c6618bc67881cb0ca918ce036806b0dca0ac437881cb163918be04e8069002e01ac03981930ca118b629b85050c6a1224316862f0cc611fc319466380de01b40e5837505622ec232fc2b116391956034806d00e60ac45584651951a2a0c1428a868c9b0ce4321c5fb0c7f16cc1e046238c8614dc1588ced0c4618fc326464f95a62b340908a808c9b1934327810f0ca9193e0378069003200140358a8d16460e2419f8b208c7f122428286628a6f2bbc29b86a70cfe33b4311864f0a0a198c244864d0ca21954087863f0b5630f4605847f0cbd18fe160863f01b60f0c328c3b50ca119fe282848b0d36123c24587290916094c27584850e762a2c0b782c10cfd2a2e1ed8cef0b9e144c38d83b90e1529fe1fb86ad8baa15ba353c53715de19142458ce88c63093c136453795de18c467686290d4e077c0378069000a005c28286af08fe121c24486ad0d5205fc352816d00e60dd4550449d874612742e5853694fb2b3c0908a7c8e2f01a40368aaf02462b82389c22b05ca0c32372c62d021e1b92375c16b02da19d2318cceb15de33b40ef8005002e2df4389863114fe072c37585050e76121c244817f0e4a342437846eb821e077c04e8097000a005c240847f090605fc1238a8b161a05b43754631813a005c0c981df012e001431386310c66120423f848302fe091c685862c8c63094c0e5871705ca0b342be85930a0a18d42438631089e2a760b68a9587b60fda38bc1df013a025c037806d061a2bec12384890c591c4e6768b7d0e2618bc38b81cb14fd1c4e5778ced03be027404b8005002e120423f848302fe091c3898a9d0dc929fe0368acb14fe04840918ad094ff2b2c034806d14fe047c54a4a9d80d2342c317871b00e608cc0b68a9c9a172a2c2828634951701a4036806b021e01cc5868a8b03c22a22684c06900d618cc678807302da2a12683c5050e5133c667886329a0b0dd42354d0388960fda680c3db039611b267fc375079d2bbe67586b315de33b431d8bb7821e1c7a5bec015000a0b040774afb83960dd45db8afb05122df267ec3db039633ee1ba847099f30f0c62fc26d161f15cc2da4b0d80d201b40358a85161a078c5874aef95de33e415282c118be1a12577ccf90d3e027400b806b19f6064c577816b05821a1267dc1df000a005c160817a99f31a7c04e8005002e199c67c82c103261a1467d848f030133ee035848f0e5a05bc577cb0b05122bba67cc2a505821a14630816f091e1cb267bcc73050133d62ea83f4963f05b465e4b058396043c58f4acb80d201b40358a89160a04945654cef87b633ba679c09d012e091a678c10f0e2d33be22783f68aeb15ec2ba4c7380ba0c422e9c02300b631cc2e94ced80d201ac0994ceb802a03d2674c5050d5d339e10f815d0329339610c8cde99c7058c0b284e299c30194102853699bf05540ca4cdd817207cc0464cdb85ae046266cccd914ae)) (q (ReplayFast.packedGroup 6 0x115c22a8984828702dc64c414182ae05fa079c4e3064203c61f4802081c30574615400f81aa046a000c00f00022b540288a0b06b60d7c57e40df876e0f02007cad5001d011e01580a70311003e000828908b6013c2178a0f040e28540588139080a02fc02381cd095e03c453583150062003c06f834b01e6050c143850f023a0494524814f14020a2c51440df809e019c5448a72801f116c10380b1009e003c17f8a6701be018c372811b1425037e0278a6b00620c5409c845b017e011c07985270a720a1c2878a49029e150c51480e101be0ccc134815318ea2802079c53d01e614c2078c0010512116c027842f141e081c50a80b10272101405f8099008e003c0018357073a050417e82ff14ca03c40a2811d023e284466d8a4500ca04941d78a010706022a0a0c207016204e40278047002205242a78553069614fc28b806500c6050411b8a45142229940ef8c2c839b0004144804f085e283c20285111402073422d8207142a02c45758a15027202fc02384650506050c572834a8507000c08e8cc6839b013c144842f0002283c50a82ff039a0e941ce8a790a02299a0e6c04f051210bc0008a0f142a0bfc17e85111402116c10380b10272101404c8047001e000c29d835714ca03c40a2811d023e022450881df0232336c1628a4502a207342ad8ce081e304e405f804f008e153c1a5853f00ca018c0788a4514220a0c661453b942a0bfc22d8207016204e405f804f008e29ac5338315006214ec1a58531050e29240a28543809e003c08e811f19b6284a29dc2350c3d1446000828908b6013c2178a0f040e28540588139080a02fc0238061024a05141a5c54f0a9614fc29780f3869603ca217c289085e2baa22dc053009e2ba451a43a780c2019c555428980020d6c1af83610512014c1d38bd117922e1c2a181a116c50e9e2178ad517f10a261b0835f06b608ac02981a7174a23bc2a18b9a831b0efc271409f813e0d941b38bfe813f2fc41b48bf28003000404f805500a62ccc0d081af165a2cfc2a18b3906ca2cf204fc09f00020154029851100020154029836506d2063414481a71732150c5d0428980aa2f1c2a18bce813f0e9c2dc800106d2116c20280ad004a011c2de80bf0272027c18381450a9e14ec29f80df01e209a414182c2813f1014000845b0b720d941b486170b7a02fc14482fd013d185e02a8053085e2e822dec05500a210bc580428980aa31c414481a117d22fbc2a18b708b73116c000840500aa014c0288bdb173e2bfc05f809f05fa0c1c5018c70813f027c04c85158486122c124445b8002101402a8053023a049422d8b9f158a145462e81a116ed145602a80530a232e7c0d38bcc88b7003c08e840500020d9408a811f023a015404c8003151e2c9c1cb808a874f101406b8ae0831b281402a899703422d7a000c055009e10140008a1714de013c02a8051141a04e405f80f30a7e153c04c8003016606340a24153824a054a145c099000607d4044428780ca05442874153814e01da000c405009e015450b80010132000c50c8ad5086629a40a9818d823a04944fe808b092202220a9c4050062013c02a8a6f016601445068139017e014c51b8047028a153c29d853f01c203c41da8331050e0a2c1e585b90b7a17dc306815315be18842884001809e015450b84890001062609286168003013c02a8a6f016601445068139017e014c51b80470026000c19f8a6915d600c4373845b031a186c37686e103120cc40c78000831b011c1d383330c3a1bf40c6818f0a29286602a804f14e2116402a804f14e2115c3a14a1580aa013c50a8a1906ae285a575c055009e2bac5348a6f06c629c2575c35914da0d5c53b4ae986ae28ea500ca0106ae27ea507ca4f06ae2952505c051009e282c1ab8a0e86b30d741ac407983ce01e2572c61f0a0a1882571c1cb18092b86028804f02112b7e26684fa95bb05c41398aaf8d5a0ff2502c22b034e265a38dc4a70a051016202871b140a013c5578357020a2b5452c4ad788fe2b2e2408464955f101438d804f15951bee539838914011b9e37386e1066a1bea502c71b140a101238dc4050e360d941978055155d1c6e202805500a6041456b871b17b62e4c1b08be30a8606845b5471b80aa014c1af836917ba2e3c2a1871a95af2a045eb4ad58026000c569c34315a3123419f4aaf820a2aba502c055009e041452d4a0385122fb2202c40500aa013c5028ae906d22bac501805315ba150c0d08ad4880b10141af836115da10141ad835f00a62b7c572854303422b5a566c4fb140f144c301458989e610c2202c04f140e280c202858886b30d64535473b8e7628f2565c10514bd10be04f8099098e11942478246885710bc26c842a955f2f6c54cc35b17ad150e00980030a852a3e5478b0902462a62547c125023e2a3a54fc4d5099e0f2a544c01315112a2e0b883fc9513122423f837e94132a0452d458980aa013c504835d14090cee014805b0676162428e4a8787b20fd211fc23f06212a0e253843095030d7c1b28bd294070154501835f06ca2b8a501c055009e28141ab8a02880b004c00184050685295e2c283aa93a30c54640499780aa014c0278a37169606cc5c148ef80a6013c51d8b4f03662e1a456c5a104d51fae0c58cbc8f1b093c0b783d9197a13bc62b473b833a295a399c2ef0619) (q (ReplayFast.packedGroup 6 0x299e15882b91001285615b8a1185522842336c0010cd9074e50a82da82cf00440b381d30141299603580170e4d294e1ee849708d9292627584e91011291e229843d10d1291610b80b9048d2866035806d05bd285e50a80210227044c3934a1584c609940104a0d85be0b7403684dd1419284e177830a94230acc4444a0f842e0762506c2ef186e0b7c505c2230a05160e12e82f509ea1ca4151438f85b60e3c271454b8b06152a502c2bf0535280e0b5826a9403042c60549fd86a210b24cbc25d05ea0b72477c25d05ea0b6a2f8c5af0be11cfe39f844708a6260239fc9e7089a263239cc2b312951cd63f8893d0d8e22d2397c3e909c51ca607082da8e4f0b8416e822103b11c8e60684fa8e33141c49342e384ba0b8a383c7070cfd1c561da8711866e1a1c383c63f0bad1c161db85cb876a270a2c6c5cb0b191bfe154826a8dfb01141a146f3867232ca377c01b03b11bb60e48ca08dd3317c1e346e781b619cc66b46718ce2175a372c24f09de144a371c18f16a11b1600086c48dc3093c13546dd8d5a09ca36cc4f7053d1b5e27c83f68da7113434346cd849e0a9c13546c7849e0a9c361c17104d51ae601e809083170aac0c582368d47093c155826a8d070ed41e1467d86521b6233cc25d05d60b72339c5d70bb215cc2d9867304e114ee15a853a8ce713541e246718b660f1a1bfc33918510c8e191837e8cdf141c3404665888e11244c746618afe0b4232ec86d0a0e20ba32bcb0f0781194e28389488c970cac1c0463d89e60f7c2184621988a182230fc5b30bad187635083d4862b125418a461b853a185e06781148c0318142b585ad04da16f626a83c28b730f6c22d459f876e327c61f83c08b3b15b42e14599994a3114633459787ba17f220cc34d0831158e2df85e308e1156e19b8c288aa70d442184543854e18c229fc79d01b626fa29ec5bf0bc514ee15588848a7311243434517819203ba288c4350fd501e601680788a1f06ac394435986c20d6223cc0ab0c0111be0558c6282a700ac0a9442f886a32f2202c25705b50e9e074865e871f11e4618434b843e30421a3c3a708fe0e3c2408727068e0d2c030806700ca1214330817103da10bc2b143a7871e0d1c1a5806700c201941d38739080a121c391817103da158c2ce8391066a1b4a1d3c347071e0d2c237850f090e14441d3817d00ce01940308ab306960e0c5ac8517098e33045df80330376291a28bc06500ce2d640308ab3069611bc1c18bab0a7202dc28b453980c201940338ab3011a00cc28bc1b3148d0e9e2888347071e143c1a5846f00ce01840708539013607640ab8517098e02e456383a703462a8228bc06700c214ec05b85168a730d1c1a5838f08de0384288850f090e14e429f817d0a7914fe10b81d9002231f229ec06100ce14ee55083a7033a2ada29cc0e106960e0c0468009006600f40ec82170a2f019c28b8539144e069c5b04539833a06845294517969a2e140d98a388a230d1c1a5838306f9143e1a5846f00c6019c330850f0b8a0f4c38c450f80c201942b0816b03d911be0338061091e122c39387350bce10be2ce8391066a1b5a202c739091619721c7c347080a018c033842f07a617142cd838e885f1204242834700c201941c7859f0aca1c4425f8652871f0d1c1a5848100c2019c1c8838f075210bc3634405880a0d2c23786fe885f0ce421744bf82e207b2237c6d300ce01841d48333071e16642d78c290e0d10be03380610d9a0ea4199838f0b3216bc6148704880b0d2c202806300ce0184032842f0e6a11bc23884d1097e12d41c785970e2230f41ea44bf891e12fa217c34b00ce01842f3859d071e0ea428286dc880b019c0308065080a11bc2f485e70aca167421781ea880b01840328405096e07aa202c06700c2158c2ce84b5071d0d2e031806700c201942028481091e121c24686ef0de6192c287846f0c3211c424a871509a613cc28184b703d615742bc82d10a120d2c35c450f80c201942f485650a211016202806100ca1ba424884890906195c39387230a1e144611981ea8a1f018c03380650aba30f42d4847109a20f54388440580c20194202850f0a22122424187390cc21cd40b88caf0bd11446287806100ca1bcc325847f02e21bbc0f6872f0e69143e24584910de510162028511090a124428786ee880b1014030806502e207b42ae85a90e6a1b0c24186d28a23192c241865d0a1f1cd41ed85e30b26116a25fc5050cc90a6e12e829a88b705bc6814405880a116c24284830c95116e2028449097e124422d86ee897f197422dc73507b6178c2c9816f07ed1016224806300ce0184032817103da157c2ae8593187a16a41fb873509a20f5428286e309061cfa1a5c2ef0d450d1e1a584050cfa116c337806700c2123c24284910ce619e43388335068e1cd222dc2330c7910be25f838e880b11fc33c84870ce61cd42f3859d00ce018424486710722122c31e80650bd2159420283f303d91016245863d090e19cc23f86790e6a178c2c98a9c8697018403284050cfa122c23f84870c7a19e4339834b0e6910162828682875f0bbc28143a585e21bd21a5c5e90aca07aa18ac2e50de90a2e21d8b1e843308640cc428982aa065a143c25705b90a0e5f08be708d22ed211bc33919ad081e1af809e839b13dc1ef84268313115421f898a829f) (ReplayFast.packedGroup 6 0x18345f087ca8c8712241d38707076e1bb443c84eb0c851c1e24489130672113c2d087068e7b1224493891110f613ac5f0873d0c0a1f2e22784fa8e7b0f6c2e886511205195e32b80850e7a141c2668831125224ec4a487cb02e20edc1ed8bd3110e03fe27a80fe915b0bd437a473d8a0a021232bc0850a0e195c66a47358a0e14143e546578a0a141c266832b12760edc321c44f17c22edc27d45a1876e0ed449644db8a0a26ea195c5050a0e24a2042c08509ba136c261832a8a730ce45ac44c385de0c3426185028657122412e8257049a14e42d0832b0ff626a44ef88c312960ce45f7432b87b61cd41db832b0fda1f745df87b686570edc1ed817116ce0ce444e891d065626622d0c84510da204c42e833907b60edc32184f110ad14e62d0884c89b70214249825d04ae137412684db0a722f446768a0d05de0c34281830b092a087415288ad0e7a195a456c10b07b622b46258b1507a20dbc2e185af15f6037a456c7f1138622d40b883b509e222b25e8c25d049a26bc3f289bd114a05c41ed84f105de26cc1858c4b17a114e6426886d10de215c40983db076a13c428985cf0a7220ea26dc25d04ae136c5c3c9f10a12252a26dcb5f0b420f6c39a8c4b09b62e1a39ac9c3076a1cd22d0c9af0fca26f4452892b13660ee42d04bbf86722efa5f7c6c7161e037a20cc49708312f9e3fe817110dd2d9e5b380de970f24f44a6890f076e285a5afc833165b14244374afb865e0cdc36d839895c32c7c0f74a6587b605c41278b5e942f0cdc2248706810b299404282ef06160c3416d821703b2002400886570e53337462781348caf02842c1c07f0227041409a4085810a13d4089858318961ca432b89af0fca26f449585a111491ca60898583189613cc3948b2d142e1fec4d489ed06720f042d885d50515285e27986ed123a1f744d280e9026a01c41458b1f07911ca662584f30fca26f44ca884d13722b8408587291815160e27989df1366270c4ce89db076a10ec578411389e613d427283830912160c625811309b6252c1ed8a1689b709a428484da942f1f34444894d128e05c4127874398ae10ba089c3830b06312c2448be709e61d0c284811312951d0e244886f091213cc4f787fd18962b8408583d10e53170c2c9828a822725344a3843502261c1a042c0850e86312c3948a1701fe195e57d87fb129626a446183390cae1b1a57dc3db0dda24743ee89990656227250bc9af0fca26f449583db065603fc4524729810a1d0c6258a1715f6042c5c383390e512e1e1e885c30b5e037c5acc33712b92cb642286ed0cb9285e3a18c4b0fca26f44958995109a2bec0858c0b0b8a15840748b8702691d0e4ef89b30fe2270c4ce83db076a0ce41e085b10baa05b41fd4729878217d655b85aa87d30ce41f445a187b60caa26dc9f10ffa27545f788c507b62d62195c4f10b421b1a089c337121d02163948c4b0226299424484db1862138c17a82f707ae1d0c13480850a121ff446289d516b22fba042c3d7091229943e6894d11121af449a817109e2093c19585f5010a175421789468e8712245f38a6502262bec26d8c3105ee138c3948c4b165a14243a1886f0656311c50b8c1b15a92cb627183d718620bdc085848914ca253435e894b10660cac6238085142e251c60d8435092e09fc3838b15025a2cb25f3c92b0a1226fa394c3830b0724f42848be681ff160c17a80ff0e511cd645a8b590e691ad635a82a50001313e177864b820a0c2a1f4c33712a502161f48a17010a192c09a80430731312e1db83b9135d0cae190832b0731311e0768b4a9873000435a4c31871e140a26dc4db077e004c19083290732282e17b8a0b05b50e661cc807f01411a863508c0a985f055c6234b6b96d609aa616cc35062130ae23586a107a530461dc8bd281e30f9c07843f389d60fca606c01f02fd3016159893c97e3072416b830b061a0a941158c7904d52fbe43786c7118908de19c823717db187c06f4be988ca10b25f3c9e1091226725f0c2a519750fce12782ab0a26190c1f7860304d60fcc27d4bd3849e0aac4564bd1854a22b25e7c2ef09ea0afc3944bbf89e2190a5dbc605164f17442d68a95164e0f0a5c3c07107912e1658783c495ff2bfc66b4b83956e15a25bec4f1049e17ea5bbc339066e256a544ca8907252dc62d980de96d71ab466b4b678c3e335a5b1cca70719146628c85ce8e530974394829a8227006c0894b5f8a26173c54a4b5989e2168612785a09697021409a4b3f866e190a59ec3b9049e13c42df4b39821604c2322c44b0c892cb6197836f07312c9e06b816904fd2c8e1ed846c964305c40f68c8b04e52c7e2b285d88d9b1b343568a94963b05c40cd441b87ba13bc24b818f08352c5664f8b118d4211aa586c01f077d2c261ba838c960305c437046ed86ea0ce406f859f0b62042c2ef86ed05c12bee39382e100362bea57fcc3d0b9d2bf6192835495f7007c1df8ce295f30ce406f8af38c3e0ff2578c3390e0d2bbe12b8ac495db08cc2604aeb849e0edc67c4ae987520e32572c2270de12b866138ad581d209fa563c4f30a052b161608cba956f30f41e84ab381da05e413f46ff849e05ac37f4aab87ba0ccc3214a0d85de2832550c33318512a3e61c8c0a881b0f7c2064a898b3616c253cc2bf05d60c2a539c3b7181529ae48383331225)))) (q (q (ReplayFast.packedGroup 6 0x25c243824683c30bbc50c417b891e32d209eca3f196a1a7c0f3813d091e27d4002801702f6078432d84450c9104f604e813d05f5079e65a809d002e10cc0c98cc683c301a403681e70d7e27cc0f089f68d7f078c0f28a1e8d3f32d45bd869f0d7d2dee50c848f00bd1a7e34f8a190d660b9c34f800d012e027431684810e8201b42198cd50e6e063c5bd81cb091e199a66ac097001a02743168cc787be13cc2164c1f813a017c17d4a3f812e307a171c06d00d60bd41714a2f945e11a451f4cb58e5a114436f49f580da01ac65a41e793ea28740f38a4098bf13cc1f28c5e84cf007c00e82668e5f13cc3974cc38172022a65dcc89021132de19c867e963f07bc58f83fa995f14244194ca199422132653c48b00bd1f2615b87c899430ce442246278a0e24ba1c9c3930c4e0ff264fc4d304d5326611c830c990f0f6462bcc5707e932164958c818a0a24a263ec9690a0a25aa11ec0af047931e606d878298eb14244a14c7189ee0a8a30ecc2b06ea303c268861c98570dd46154c6384a2072c16841d583a207540bf472998da1ca2378c16f0552093c0cd429188620e0414884e282bf089462a819302be09ea1c0c2250de10ca619483808c5f12543174c5f894e109a627c03b0121311e25383a4987713cc2538428883310f420c473b98761cec5154c3b9876069c0d08b6498772d440d98b888023007c00b80110012074a577c2f1061d00ce0198aee8a330edc1ed833907ea0dd428c4b07877233fa546cc3b151a048c5834c3b824a2a32618c225032522e6277818f11712a5e19a83f4951b2a5c08f8a8c97f3278c5fc4c1182d605b443247b3982220340b587b2982305bc0b6879e93c7110c227845513c52fe65fc89eb087e27925fcc43b089627ba5f8c45113d518b631680a0804f009c02d41d799c6075a5f7c4e908b20adc27d8c4d14052f8618c83a1069d2f4e011805a97a3122c24487d700e625725e7c253059d2f3600f801d04ce0c8210fc0370302123c0bd415d82ba087c0c94bc981b618c25e1c6ed0042038c13e4bbf857a2ede178830a96e30aec63d457f8afe0f4232bc0570c86195a38ec0b519090f362d6858e877b043c38e40bf817e0ef41e643cb876a0f2a5b7c35b17f12da612885129183093428948b984a60b9c14648ab857e0a62450c65f030101e60548078847b0d94014805a847308f411c80a091330f9c1a8489389e612ac281469781b631aa34ac6970d2a22ac45088c3112613a444c86050a0a230445c82a5185a221245cc45909f522c6021833e913316b445880df06660cdc44c848d1171282e281822314160b7c5acc0d302292c561858aff85e6028257dc2f30a06087418648858a0e2212577c0b701192abe28380fe90430ae415b882094cf0acc4224a5b856e208a52acc0510b929360e581e89423072c38c869b08d9183e2b9860f09f526b6035806d05c101be03789ac88f3072c166402f805e11e24e0c25704f926c60e58598935b0c74010494986520dea489c2b310d122ce112819490ff072c3fb433b86ca0cea400ca5517920d6c5e645cb9896172c4d9465186361bb2287c6511442143c5a347cb90ae1f2615989348e731ce443647c585720adc41347b1856e0ae4412472982d6071238cc16b18cd1c1e1ae836914b5039607280208ddb096412d80208ca31bb43284227844e0652376c1b3033a28ca361ca610caf2f0c0d38b94837f06fc495465381d20a02328cb810a1e29320dfc2b31099033666c81c3037e06b451840cb8196033427146438c862e040d78a4c8c9b028403e86a68c8f0acc4a646438352070451945838a76284440982ad106514ee15b8a6685db0bb405044db955e09aa261c3db0ca10fbe000864687331414329423795fe302a0b3c7f702e221a20b2cb5716de11a45b440ff80021b6a042c0ff02ce02140b2823709b603fc50682ef02160c2c1528399049a0fbc1db83d10b8615b4282886b0d861fe21f7c50513b90e66177830d05b6085c0ec80090022007c3948ced07020d0c1cc423795de03fa0b2c0ff02ce05920c5c60509f5059e0c584dd09850596042850507b603fc50684cd179e042c0b2824d04ae059c11b8c3b0c85059e3f188a3109626c44d681711821059607f82ef061a28345e780850a0a33b416d80e1042e0764008801f07de14ec11b86430dda0594496889b07021ed41cc8171065e2d9a0b2c2ef05b6055c0b2830b19da210c2c181668c87216c49688b28a771f8c451884b049e05c45f843ef958a03fa11bc3b7076a27020c5cced05de0b6c186823b03b2004461a40ff810a03fc12b825d0316141c1f78926831703fc12e8257049a02141ed853b0a0e1934244864303160edc49687b110f205c411b418b8f8a21fc4898171031519362838505110e20c449683b71275190e414880110460edc275864c8a770f6c07f82570e0e021207fc657010a190c07f87190f96141c1f7c82f12721f2444281710a76093c1db84eb04d615c41f78b708f97190c28380ff0f961e8c3e287b1076e24b23e5c0ff0f960edc3768919125a122443c492d87b60fca48cc48910451f2e414887f089e0aac1278b1c8e33021438c80850cae190c1ed87078a0e1c1a39ec2f50c651c1e41289210f8205c448f84e907722f4c07f887a8c87141c24483a70e7a190c49c8919110a0ce427580df0b66) (q (ReplayFast.packedGroup 6 0x1992337c6650cde0acc33241a5834a287a344c4f50e3d19ae19c865c8ccb1af461c86650d1230e435e86b50e3e0adc335468989ea1af461c866585621a2202ac05500a6159e1f284a70b1113de1ec843507e90b6627182d903ad09261dc8248853713c44b94207840e29dc5b78bfe84871024232421f96fe06ac525420189be1374270842d15ca08020eec22103b9081e103824314e1079e673829a823f047c0f34205828612442b341e18e7e27a433289f0823f0784092811f150907362b28a4c829f0734227814f08b2260a0e6c1cd17e226420e6c44b029d055641d80f78a0a20e201bc03702aa305c102809b19be03dc27b8097009e087c12a8325148103de0aa8037040a305c04d8cdf039a2c6407b8ac883ab12040ea4ac98a022b2207bc03702aa081458c82bd01ee312258cc155043d2c46581890d0a0a243a581c507114314244c841cd809e00dc60b809b19be025c0aa8205039a040c20388a095c3250c28489ea846b08bc11a87fc959f14144a0460b952a17543058ade959313dc14ec255057a0a72554c3b912412a5e54b88bd0572220254bc2b1055a250a533c8c5129a0b9c47f464785661dea213c64710dd0f9e533891c839b13dc0aa81cd084e06041f38a4095272504227894c8c870e7c3214a7d87ba125c00c4a5393aa0d344f7411985aa046232bcc7709f514ce17782da8a532fec5dd846917ed081632b8c1681830304091852880cb019410285328d7f31b40e3469f845e05b435f4671867219c434f4a458772043c35043cd98520f341b54a3d88720f6454b430385f2224a093c10f18d615a42b885790a8e31a4181812694172c3c2fc486d90521d5408788148aeb282c2ba886c90e3113c22c89088ebf043c1db857f8afe2f3a2bdc7ff0ebe036c43842d18af60b42505c2e7179d2826128867483bb137427081dc9173034407a435d943230da175c3e51479098613082ea84870d74121486d855a22e238ec39f0e3902161f68084862f0e1418b4295852a0bea0f9c1f3148907d60fa8c2e90d70f9461d40a5814a2f4a430c2f7141508965048bda833308940cc465d87b210dc32e48538c3e30a2424c4a30749197632e8c28908315840f7482f8cba156a30dc4f5132e097417a861a901f0edc2fc873987a219ee06b8b38856b0ad4435850510d919de15884fa8cbb33d42d842b590a61224420848710c219dc33d865d186a0c3461682f10a020a9440784c909e210cc43684fb0c0a16b41bf8848855f1ce415b82b9105d0a9e153883110de0abc40842a7854e221c15a88c4854f0a9c155894c94830af45e180eb189128fe0b5816d10c528f6253847d090a0d2a20dc43f08351b761288270885f1b74217445b82de1b7422d4195853a0a7c11281948d430dd4350846a9443043c5e743f782e217442b58c9f07ed1bae61a830c8347068c37549f796ee25a419a899293e70ce426d47eb8272051226bc3d909da135a26dc25109b51cee21b87ea8ca301543284725864a0d42250c4a107491c5e160827a85f7089417d403b826600ec09846ed8396294a0d4c2c1047d03260648114811700ec04541a3834606b40d446eb834606a40d5819f14550fe60b783f904e51b0e00d800702fd1afe57083f68d1f17442b5868f07ed1aee250850285d719e465f82eb019e339c15146a98dda09fa34fc33907e90fe635683f88ceb05bc0cd466783962ed2070c0e118e1196e1ba8b63160d0de6058837880df00fc037465984ae09fa32bc09b032506560b0819486f3082c29941f1882e0d3a0ecc15703e207620eecce303b90c5e1cd831706f1193e02780bb0141082609d82090a5d0836032820d0a65190e25c83b08c5b007c1a845d380fa04d22e6ca8d0c9d1576495877b01b620ca28ac3d9003112760228344850b02942e941b9921206d628389848347068c5b68b95034229820d1c1b5035e068c51041b5968e06ec51941a983522d440e18a1a835306dc0dc8a3c819b033432186c28233034c08c409d8e7606d404e81a90e7606d404e8a1e836b1cec0da81bb034628c20d4c1a9143509260878c4284870d7c1ab8a6c801b0a14243800c80db0f74682400d801a113c1218675050a0034002806d002e060415b847f0e4a092424586590dd61274354805f03960afc5ab449d891601ac506424384860926124800c85c701cc5584243977e090a095c07301b604aa15dc005002e0602124c5070d75090e4fa849c80330dd458883ce801b003400c83508403137426f8426813f10cc1b0809e83cf29f456441e195262c0c0918ace827b01a4002806d002e123c0c08200813b06bc0e081bb1689003667681e70d660b8c09e81c303ce1acc4fa81e1013a003404b84330c5a0b0c28a865683cf18ec1248741027a070c0dd81c1035e027400b843303ce06540c98cb5039a1254121848f0cce072c526855f0aba15b42bc85a918ce11b434284d305760b34172830a8487123c04e809700da005c03582430cce072c5aa8ba91636173438b46498e32322c526424989021cb4225847f0e89079e31d81e700d201ac5548b1902422cca0f3c13d06c21b7a09ec13d0e6e111436f413d827a32d421981cd0492079c65a813d0866128c0e64249894628fc240806d05c6123c3a087450d66199c11981cb1481079e04e8097049205ee15f8bb6827b04f465a817b013a) (ReplayFast.packedGroup 6 0x242a0dacb1107d206d4283883b028e25cc244818712ba052c1da83c50b5616d461e85730a86225c27a82f50d76263c583897c836b0fa40da8b11030e12242838783029625cc1da83c9078a035c32c8169091611fc3eb8bd1131e08bc1ed8b1e879316c42b0848b0fae2f441e443e9836a2c440c383e388fe122c04243bd8922120c04243b38b661a0a1b8c90106fe2412164c3d909da1d0a146c6f3031508860878574839b05c406d85f90b6216d42ea857304e209cc26986d6830f061c24481cc83c31c845e741b983722a520e6cc7d029e2c440c381a9044207344be8991076e078441d825109221f5c0b8829b051a07c214dc4e509e6262c1ec874283e307c4281428d876e0a3444b817105ca0a6c3c18147021e1b746228bce8537000417982e50afe042c64e428d84a20bc41d281f183e20a9418541f182e22c74288898f094e262a0f0cbbf112e12443eb83b70906263c1ed81cb03c20b9402a41e184a60b342be829b0b7d07360c38b11035208840e6850512f620e40f0817b112907861db84eb05560fcc27d86570c0a0fc465941cd844214144bd83b7177e225412984eb090612444c687d507b6144c2e78a9c837307342ec418783c2061c4a9895d119e253c4aa83b70372240414682c9094618cc23f83a505ca256444583db09d6324c1ed85bf0afa0dc40f842c9851a0edc4aa895d12ae0f6421b84e708fe25642df85fb0a2607c42be85b30c0612541d2888b0592140c1728c9306e311a416642c989ba254434184fb01ae0a94155827d10690a36129825111162efc41a41f18b7e178c59181cb09161f3a0dcc50712b9061e0f081f10372061c16484a3074a11fc146897912c225f41f4888f07b6094c275844f18ae0ed44b6428d89460e941b8896712d622341ba83db04a613ac1468c9286e30edc1b8898f06ea0eca1b8c44f0a32122c57c816d0fa50b260c382c912c225f41f489770cba25b2164c18708fe0b244b3896b12ca139c1b883a5111a094c14683db0b7e178c67e848b0fa10dc64b383db092a0a3400c42c9876e0b244c7898b07b614641b8849508220e9424588970fae094c29e8cfc86e30f6c00c42c9889e0edc5788339130e19744b7428d8772257a0c3c97512c626141db847f13020dd4164897f09e6128c31983a505ca22441e7825309d6170c30385770b7e0f5c1b884330852061c27c828c86e313ac33b42c9876e26141ee84e7003212541d2889104a616fc28985c30b56302c1e1810b021e035c098877c837306e44be8507120d06e60f881e103720b2416583b706e2242c1ba83cf0b8a177c2458cfd0f7d0dc61db837106ea141c1d9c3cf0b8a177c2458cfd0fad0dc6283898e859725ac2838902859311fc0f041f183c2235c46888d506720edc23f88db06ea31020f0c3ef18fa07c40d481e112f626340a7851883c30a640f8833d03520ce416481e106ea0df425d8bf485930ce416483750cfe0f8c25a8628859314144c741f183e20b241f284f3001e332427142c987de31f45fc81a905920ce44bd898917da2a1a164c2c9067213dc5f68298858f006c58641f183e2119410742218c4a2372107cc5f10d6308417541f187de07c463e4129821e01cc09441f183e22fe422e820f07660cf40d4833916522c44110899113120b1c27383d917d6315c1788253112908861648b2909ee14142eb897d0b66043c1e2878301ae04c2107c8d7044223420f8c3ef03e23084107846518bd083e0f88c21077a31f423b845d17f20cf41db820f11ba26444c4898313ee139c1ec8b2917760b2c62b420f876e11dc22e8bf9067a06a419c8b2917e62eec11082cb041e0b26282898a841f0f6462b841508e62fea0f8c1f107de195419e83bd17f211740d48c7d08ce0edc19c8bbb16522fdc1b8822105920b2c5f5850108fa2fec1eb83eb041e315c1aa8bf3082a127c5f042218672237c46c865d11a507c61f78221090a0ef40f8837389e61c6a0f8c33d17f211740d48c7d0696119c19c8beb17ee2e741b88373042211d45fd835317e6105c0f8849f8b1a127a163c8dd1322262416384e7190d189628288de895314143c0441989da0f642fe42218442121427f81d687df2574282895a877b25ec14cc50512f906ee2828968835326142828982829725ac29c8984828f31e44b540ff8672240a072c2f70952140a04cc00101da0392049c35b173502261ee841880ab0b041854053821632a2028c2c11425013e0a58093028d000e19b83d9105d000600082a500061c0402780510cca042406b870d076a0f0c2d585790532284c34e86b105521a04074830b0c720b941de8bce802701cc0f74003800203fc02a82b10cca0a9411f8299009e0144084809900a6004c00186910c820adc33480e909121894044868d11620ccc0398aa7035627ea07fc50500020a94332829905621a6202ac001054a199436d829905621a2a000c1a90cda03fc00085050daa1b2433288ab0d161b141da84870d961a2449680550d9d06a607f850500021b5435e866509121b0436484e9013201440278003021206a418880d701d20fbc04686c504561a0c31585b10b6601cc2b0860d13f207bc0dd84fa8d7b0b0433246b584ae14ca344c43b0f1919be24b82b48ccb199415280010d6a1b6a02ac0550da119963328aaf0cde1a2433285070cca0ab434e46b58a0e))) (q (ReplayFast.packedGroup 6 0x92c44282d10496121c33f42d184960034283888110f60b4443e424b849619dc24383988cef141c12584eb001a24fc49386970c0a19da34bc6351215199626883c484eb325413a46619252243448d82a1127503fe19a80fe8b53063c556424b8a0e092a1b8ca5d14c611a4521424b856213ac1258371001a1414494893309f618142d68b11154219822d0c4fb189a2f221b8c48704950b4638a80e484970ac4275800d0496248c27d86050ba216b4282894109120dc2125c24b0b4213ac00685a905a2062a2d4c00d03161f042e88a9c8b431414275800d091624a4499866509f50b462e886d301c9098e2d085a88497160c168869710561dd4491826301b615c42d9824a8d2f1414275800d0d2e2094418828d12311a5e127867484c720ac3ba8bc91245073e13181cf0d0f032417042d185a20a9434380e9026a04c46628cba8d0f14ec168c2d1091a0b440068687090e13ac27d86050b5a168428283c116220ccc48d4687890e3202321c16b0cad0b46275800d05a213ec30285d10b5a0dc424480e50da62b3a1b8c6990d0e0dc2168c4eb001a1a74098810b0d2e248c04284fb118e190c302825305a11a5e04387230d2e248a34ec0e912461bc44124699924624bc4848aa112291a5e48884c312051a460b786e08d1b09ac26784fa8d1724a4146891a880b31540ae84048d0305bc0b687a28cff141c28288868c87231c0e587c085a70d6c5304293857e2bba0f8c2ef03e102d605a864283bb0b4c0ee4209852622e2058c0b10411074e50c81d2811313b404446798a0e14144a083f70e6915de28285768cdb141c411466997b22f741ab8be28ccb181430183db076a2304593464186420d1602183448bf70cdc19a88e08b532aa448f44f785de127a065c4e301963022125c92f0d06248a0fcc1f9049510de4a08437128912ee28285a888b30ae4158888688a7093c439444389d6139c45b440d82ea03ac32c436187ba0dd413043598a0211ca100c4e704010c8e08c8275997209f2130c25309ed080627484eb11510626283882c801b003425d8487031106ee279811385de28340898502813f027c1ac8a6906c629ba0d7c70714be0d845ed40f78a0e20aa02ec3e909910036320848f0c9a003422c81ba801b193422c8b110a0a03dc22c864d0c820f7c22a8433112a00340b98179056213cc246895b08162bec65181930d6a10b4221832300ba09d4392405d86222ebc5bc805d198206bc130400d8c8203dc22a82c108661034006827b0502010c328820081ef193407b8b1101ee1934320845508a60a9c33485fb0c9a03dc22985768bf7114c326864108aa10cc2838887049e19b40b486e10ae216cc3328c290bf519b6206832f0dd2035c098810b12660ed461485ab156e24ea334c577054e141c4438779049e036c374866586661986246891a81ef116432680f70a0a1994326845909e6190422a800d0866263444a87d5055619840b484a515f61b84651856f0ad215842bc866911ba0bbc62881d28cd3072c63181ed021601c409946658c9a116422a81550a0a22543c082ab01b62f242b885b30bf225ea330c4f3081a1234330831b04020c82330cad3116200fc09a465d979a0cfa326c4870c81191634b80db07670ecc2b8464188b2039231cc4e909ce2142315c507126118a628388ca8ac714142b145fb920a114c49944a5807a010409a4455894a05ec2838454894b121c2fd42f985f2129437a445588b218a2221c45508b2263446e81cb0fa9062622c818908862622314c455121918961ee80188c2f007c005817e8c27001c04645fb8bf612ea303c03b011a04ca25dc44f08b212ea2fdc14f109217ea070c679197e185c07045fb8a0e21c22f0c42b113210a22d4c5071525163628389328aef141c41845638a0e1de2254c4a918d5150e2828507128114f615c82b110ed144e1db8b8518d5144612983d583960f52151c617054513e61788caa89ef072c2b144bb888625fa1eac3750772043c33083d48953043c5c1449f895a140a1c7c5cf0b522c8a14dc0bd082909961328387070a2ae2132cbd507162aea130c6fb070a0e2c4ff41f185e2307c20a41b585e60fca0c3c4a70a69051e133872481cb061c0da82ef01ca258c4b581470c6625940288837056e05bc39d824d049e0b6c4468ce709ea28120a3cc7d01cb061c0da814701c9073627a867904c204520d4c11501921b0c32c414785de286423940e58352127c0c381b505de03941de814f14260afc24884a9028e264444b870510761f5c127816f053607c20a3c50512f61f540e688388227301c08a8265071d03960d4849f030e06d40728a13054a0afc0898991112e20ec0a3824f0c89044e0d48187036a053c50982a50a0a1334146895a81cb0bbc1858733096a021408981f3017214cc12384dd01c912d639982ef143208e2254c4a90f05127e0c380510369023e05c808e859701cc34f41b5836a0b2a000c001162911de0008a4088eb000435440f1800203c2239c0010dd501be000806e882f000464c43e180020f820e9c00103a508e60008238882b000457f441180022f0a176c00105d90fce000864c87e3000461640f3800203ca1f7c00119390fae000861287d3000461a40a180020282010c00100410f262f085da836b2c440da89090912240448283710b5630f44838b0708fe) (q (ReplayFast.packedGroup 6 0x26dc19983371341076619a83371329070e35889b6835b0cd419b87d883570cf4234417988ca11a20b2c36506be2f1a000c001058233dc0b2400181d200020b2c00101d206aa020c24705e60c2a01ac1ad1465000601a800108fe01045b882c10e2e09640bc8164835b2e3c1af8b92808300042408179035601040008483067a070c242817f003e06b20e1c1ab00821214609886a82f32b2c000415b98de30c41864001858205e40ad82c1085a00040d5c2c104fa0c2a000c00102b60b0411f81ab0082121c1a9821b08d106ae00082c1047e056c02081ab094610ac243862d02fd06ae02084871825056e1608311098e0002049c409043500d6160817880030b04000803502b6000202ac09306d10116247846480030b040228c1d00022dc402a82e50d2a02242828799137623ec3af89dc81131e6c4de88fd0ebe277a022c2c1000205a40e1832f008a077410d80890efe26344b789670fa630a4119848d0b6225640d0c561002502260e182c1008a077410d81d900021844044848d00a22efc34a81a1056227c43cd89a911fa277c0d583a90d55086e606834283bb070c0bb84910679076612181c3858200040e1821b00aa09f413b81d903b9086e0e182c10002263c02a827d04ee076604f835309e61c920e1c2c10002070c231805504fa09dc5df821f0d2a07640eec505131907661588224838700044c782c10002068c23289f10f3626f43fd831118ba12344d483a9066601cc56041a382ee11920d0cc5318aa0c220bcc15b0069000600082c1006a00040adc2c118e500060ad82c1000210b20b2c1a302bf0b04188415b8582000413d8259050203ac60e8c7b08ca0c4426f848d091e017c2088cc300aa077410d83ed09ba13841c08463048e028c1be815b0c221a5a0adc313065a10740ad82e3087a067c1b8415b8796057c0b2826503420cec5c6400182b605dc16080010622015410d824702f209f4612827701c6025c1f081c3091a2efc6298323095a00342e6837d0505070e203815a835f141444d415b80021194160831100aa317413e82770082056c2db41ad86aa11a20adc2c1001a11940ef8491067a056c5308bd9157e2f8c0d7838b0509056e19e82c10622015410d81d908ca056c21a80e482b70cf41608311177e0394629809f191e1c9421281ac80030004152815b050203ac210800102b6070c152842d98f609ec12c8311034731bc0d1415b83860004152815b091e0c4402a8c73184a12342168ce5054a0c4402a821b095a17361be81ac885b070c00082a502b6123c18880550436091c04b8c7304fa038c0bc83e104ee2efc629832389e61c94216415b80020a94639815b00aa09f406b804103860c8c2dbc17f003e0d0c260c35108d3027c072432389220cf4191843586a6027a191c99112d6262c4c2843512b9056e00082a50622070c00082a5177e314c02a827d008207ec0bf801f02b613cc4fe41c380020a940e18323006b0a0401a8421982e02ec188432380020a9463981c380020a940e1828101d6118c232827b04b2096c26e84e1183a31ec1ef831100aa1234637821b06460774661848f048e017c208837d0842194434b442188c611941ef832d083a1304171819f0879087e21087248387101c23241ad843e09d40d682e28357070c0d58ba106be2e9210fc1c30356087c5d38469174506f60de81b703562d12260c3cb0d5e06dc0d58b2b15362d3c5a48b0b024211ba21eca27145a11a450e4431944a28a41ab8a2286d30da451d43cb836e06ac5a98b4308d22d321e3c62315290da651a8357146d09f613e82090211024e049836506be2e62049c093173d0d9e527835714a10b8e5178a38840f02b40a4409f813e081a022c043008a0a0213aca75149611a453d424d98022ff42348bbc835f0d9c0d7836906c629620d7ca6106ca2f62044c1af01110896112869f1532297a0afcbe517be11a45d9408994c22f8c1af8bdc80030154160831100a20004072878311be123424785cd12ba1f5c0c280eb039601cc6618ab080030154160805104ea2efc35483110cce12340448001091e06140f8815f0fda02e4478878f1332072c171415f8a020ed41ef84f305ca123c0af84310bc20d243928407049a0a0406b83c30b5615e42db83cb09e221d423c87b680031e2c381899500020ea405c869d166d0226160831100aa1aa40288bbf0cce12341158089135e273c3c78999087a125c2e683a90666035c26085f1078d0226160831100aa1aa40288bbf0cce123410d84ad177e01441608693076a02243b4876f0f2e1e1c2788253155502261da8bbf00a20b9416085cd01ae0f0c2d885ab0bba15e404488f9117e094c166848f10fd1a4e4dc8995092e0ea45f246678d261c3c47889c90472112423281850cce1fb2349c2e50d260ed450b86b18f2a23dc45e875f13b11a4e3c589b711d622944d983db09e2312c34946a980aa0b9416083110f3a27544df85cd076a035c1e185ab0af226fc1da899100a22efc47f88c504a60b3427886a9039627ac24787fc8d530f6c59f443188620a4462984e104f51a7e540835714b11a76592812115791a6610e84ac8d2f140414845cd93820a041918c5d0b9919de19b8af30ab50d9e5f18a5f06ce2f5a338c3a90ced0f3619983cc886b10d41ec86708cef0ccc1a683cc85a3139c27489308497) (ReplayFast.packedGroup 6 0x2cec5738201158600ac09280c1046d0756041817304ae32b423241d1871e2a52079c25713ea14dc110831f01e505ce0648173003f020c12b868702ba13cc4fa80e301d603c42718c19003e0c94541822482e70324041865902e6121c31982e108fe30920b9c083080a05cc17081570352119443541a984ae06a43934173810613cc12b83df02e6138c2408c070e4d03260ea848b04b2075404182570d0e0744125840d02ba123c22f827904ae1a1c06482d7067a0d0a13cc143198607d404e425983aa122c12c42378f2a1e443c3878b046e1e6a12cc08304ae0754656845f17f21214125827904b20d4c072814b17e61424529427984ae32b419e42018286027a0eac2010106095c34381d5044a055c0828c1c83ab11fc0ea42018106075423f865904ae309c24381a883ab020c12b824504021a1c627815d03aa0a2413f8279050d09fe100808304ae1a1c0ae824504fd0a263bd891d128e253444484210f990a1e284836906761ff20eac2570d0e057407582450496075413fcc1d0202118c04e4201848a020c32c82890d720804240824b050e0966125894704b22532100c4630106196435c828913820a941228bf9040209fa170c25703520b82100c20117f21414283868b0a850a1e28487fd0f3a26ac46289ef045e106213fc27f0ef624744a388890f9a01cc2d4427f8a121ff446289ef045e063c5c44259929622241718089923a252c1ba893c810702240418ac501d21cc401e82591696021c246817e84b7112c4d541f98896278201ec0e905821cc41888135007a07e20ecc4d909fe0c340f98cc100163332041c08303b20222041c4870112020c0ecc0e9026a04c408d825b04fe07fc36140838112020c27983df01d20a1c12d80ca8107020c0ec845f011203a409a824381ca0e5c644843483b31234041c24305ce2fe40418947127a2334444891d12860f64277825312560edc0ec408385ce090c04480e919da04d409882fb010607fc23a801d02350bee5fc845f048a0cf40a58b3b060a2f2a173c243011203a4247848102620cbc085850911fe23142ba89ee8487092c04480e9090604c42408485026a33140198109054a090a141c10f0c390a06179889284430d1424e827e83b30ce462b41c386ea0b8a0dcc2330f990226044848b01121244242848f037207640e1822083b306e40448491090a123c14081c383b200040e1428191fa23ac47988e50a3223da110c8ff089623da0e1c1c307c10766044848f0372000457041c38a12222412982810ef624d44a5893d09e20f6c08783b9151d06e60448001090a092a044c00104420a0c31984f308fe092c24382fb05ca128c0e180890bc210cc2e580e505ce07640b6822f152a06e42eb88f111d616cc2ad41d98fca0cdc0ec42e78e2224aa044c0890d290a0e110824505ce092c2798185022e0a0c189c7fd11fe1e744f8894d13c2072c087822f16350a0e12582830496091411985090ef623344a5831312790b9e24082e68627072c0878b1a85cf129c1f2846506cd0b8e30c83c908350886000822109160c8c1108491049609942e5841106260f7417388af10ea1da4462889d05c622d2173c3dd06e2094c21585bf087e0b9a189c31313dd10ae0c783dd18fe16fc24b82e78afa0b9a191c48504410c2628288a28593141447a422180020882132c265115e13b445f426589de13c44e7422184421224132830906450886184822104cb0c2423f82c9061211fc13244118496230c4a5842d0f350f2e241824a8647092c164430980021234240824b06461424243830886d3142415688c4867708bc2848ab5135601cc3ce42cb96ba2d240d38a2285930cec28482c884cb099428284588443092c191842b06d2104411082cb08760f2a165c3db02da08bc0dc82cb11c9088647e8221118510b611088fc88231e443c3878f0ede1e5c3b4879b18960dd427684108443277c11089ec859324f44a187cd1112251c49a88cd129a0ee40b682c888571edc3fb87bd0ea208843f84421846610660c7807315450a6e14d830c88230f7413043e1918a27544f889bf05ce094c1da84f107b617f21b3c4f3158e0bec2144287823604c20b2c80102ca0d9a064c0c9050d0da64a188f713ca26dc45e836913d21c1427782530b2d0dc6466850911fd0cee4f789d511fe26fc4f588c505ce0ed419d42e78f3a23fc53388c5144227820f0cc3d1805070e4a18371038507663db87bd0ea21f343f287ed0fe20b9c614810f03c1052e0ec814a879723e43cb89cf13b622fc4d285110fed0d0e07281d906850b2612982c886e323dc17388bc86872fe422e8ac306862ca40908b3a83bb07744f44369917a27a447b8ae30fe90d0e3cb878f0f16000c3ca433b84a61062197c7cd1112251c48e88cd04c624f44a584ef06c10cb6284890e846f0ce411b43238f9a1dec444891d126a233449e851112950c4e2848946861327c44d588c513aa1ff43ce89e10a2223fa171c49714890a163e6877b123a24f4466810f00e62a420c2c535030a140a141c5090f990a06284891c831b0c840c6427d89d2139c4e2427b8a0a18a2121c24b0486150a132c5430a0e099428288ca84cb080428288871276251421b893304a60ee41ec8a0715bd090e28284cd0a0e1a2c219820f086d089606487268437228448741dd91ee072c3fa41d983b2))))) (q (q (q (ReplayFast.packedGroup 6 0x17e01b80090192017c26784eb0f6611fc34a819b1491017e070805f001203240b2816f032618cc0f8824107e20394083833d0cae02f42fd8142832700240b2816f03160024064819283170fdc0c5419381ca118419e81ad16e9059601b8009019211fc15a80e509f618142e88635098620f2070c73305de0324041801b06e6086422f8a19058a002401b82fd02ca0874282864f01c205bc5a88a2b16e62cbc108813b05d2152c103416581060bbc00d837308be08da070c7ad1022219c51f86e2810711fc11d40098192095400482350106024416482510a0a1fcc4f3899f0f26271c1ea89d681230bc412e80e10399020e0648009046a095401b801b059214143f989e7133e1e4c45d8a3f0dfe072c0398c8c80370bbc5068733022a006c003801d141e074a004c0c9006e095411d8009074a125404182f1044a02440b58109857e06342628b6c812309e43a540838f5620fc3ac82b51036020c42c40098192095411d805f02120a041f483f101ca041c19e829b01220024005819306a201560b28055034e067421841098192095411d810904cd089e1278bef01c904261128229044e042413cc7e70c8a1f7a133c0c904aa08ec01b881b101a094c15a885f07ba110c423884f04b30ed4566423b941a1ccc11d8241192d0956064847f046a0954112850504af1e4c4e38645136909561778373039a11fc06482350a0a22ec08487f2846f0bbc28184dd1846045400e853706aa027c0724235806e141443142298eca227c32288a6844f04243a542258eda05dc473422381b62b72110c6ad1515056e19a80e48287023c0a18091059600240ad421b84520c32075c2670cf9027e04f81070cd1032624380e3006e073c07180eb090e0322100c2b7105907d615c8a5a83e713d412e82f50dea127c11182da83cf13d417a81e711dd0756411886d14e620a20e7c5050373141c15b8830835314142b18507125205dc41841958c261a9a0c6c2bf061d038e0c68bb701c5063615f80e3806e038c243817281c7123c0c680e30902092c243803701d6068c2828811099a21cc32187b4831b123c0718481090e0634075810901d613ac27d86050b5a170428287f90fb61f8c0ca87ee831b121c01b8481056a13ac07584fb0c0a17042d680e3006e05d40c6819501e1068e17787330c9604d40f980b90a66091c26e8afa832b29cc33d85f8831b141442d41758a0a210a078c5051095038e01b8175031a038c15b880681c705d401b8173090203c40c68175054a00dc15b88050ea6038c11f879e81c700dc15b82b500e600dc15b82a5142620243ff81cb01c6157c2d78aa11005038e07181ec831b0ac40ba417f831e2a6a0bbc0db0cc6180427d4175890e00dc075850502ea228c408876701e7036c26684fb0c0a15ac2d680f282eb141424080f1006e05d44258993091e1e244dd87e30dfe01cc0b5856f0ac207b40e481cb11d228345ac853282eb13ac282803701d605d4421883909f60ccc30285ad01be216a0bac50502ea13ac07585a082eb00dc075875b091e04243a741738a0a0adc158881082c3036c5c28bc8828321042b7410989d6183c37f40f38c6209b42de88a281e3120412540ed85460b72075c4810019038e0d881ea806f007c1d3801f057a186c01b848b006e038c24381410c2e007c12a86c309ea0efc39785ff000a11da071c0370916038c01b8141003e13d412a8afd057a0be466f829f0c2e03f423080e50dfa027a071c487006f05040718177003e197c27a82550922190407980eb01da00dc0728725013d03b600f865f057a09540b040eb8282068c071c01f04aa045c0a08bbf09ea05cc1a5810901e2038c0758c13090203b42468c4f048a05d422a831308ae0cb20bac245162205d41428509062505d639a83990a0e141413d81cb1252246c1998bba821305040b98037003e03cc20f810901d6101c6094109857a2efc37a8295021105ce00f82bd04aa03c4079816181f61b620a0c01f057a31ea079c01f01e62efc27a8141052a140c11382c702c1050615e8255053a065416388b281e7007c15e84f504aa0a7c07d80f18cbe007a076c4030319032656f86050b5a141c28286608107072c14140519292195200fc08300a2007a060c235129a08d40dc409d934227641ba89e8813310cc43589e2803f02740418257003e2b544fa80c10916185c04c808304ae007c56a809d0182122c30b86c3026a12941df81f5019205fa060c01f013a030404183bd0906092c57040c18106007c12b8ad5018207fc07481348183020c00f809d04ae2b544fa861701820266076809918320504064cc1b09fe0b6a060c08304ae007c56a809d0c2e2704252810706821194260409d890e123400f80e90106007c12b8ad5156605dc4e084050902101c200840b026a041c125808d0136328c16d850109fe10a457e809f0435007e0608489003e1244060401f813a007c064409d81821244078845f0106095c064868702ba030412284830352055c60e81010139032606084910106196406080c901e3123406040c985c2055c24181a8818305cc2458083019205cc12b84f30182123c0e7868702ba27d407180eb004203c41928be8818305cc2458083019205cc242824b04ae32b432c817503be075427980f30cb2095c4fa88610142028c2e5816904d203940a7814b0e4a) (ReplayFast.packedGroup 6 0x3fe0b2801510ca0acc4a140ef904220ec159890e80d70ae415b882a802b00dc07f83ed02da01ac002801500d21a1415d816f19da18ec077811e833b2fe422f8b6482db03fc15281bd033a215c0b681a302f62d7a0b6c3ed01ca11443d7816d0cee21320cec1bd02f603fc152819d037e06c40d1c2f903460fca0d8c7c907da03940a7818a833b05ec1f680e501fe05bc0d881bf180a0cdc5b3819c837b03fc0de81cd091603fc0de82a5176e2d7a0e6c3ed01ca11443d7816d109a19dc42b41bd81fe0a945db8647037a122c15280ff176e0fb4072814f037e036c19b816f035d06f615280ff176e0fb4072816f036206fc19b86e7033906b612281ac83630fb40be816f048a03040d641af8ce60ff20d6c14f08ca2d920d2c3ed08a203920d1c73d03cd067e3cd80db1379066e4dc80db0f2d06563f280db0ea1062e0b7867682e705cc0de81a5143505ce0d8819f036e28c20b4c4390e29055e28489ee81ff05ec01b81cf07da039422a87c50f621c540ce40e9892207ec04140e785720802043c3cb007b007c004803d07da007c00480e90582194c07380870845002607f8009054a007c67683f102e60022083c2ef082d039e0738b4a801300240838491003e33b41f68483010a1a9c03f80a10502117c12141078912002600f83ed00a20024252818102b2055c299810702d20fb456f860b0c0a17442b5818b18ce0ff42fd80e48317121415a41758c0e065408d410787da03c6245805182fa002200fc01f020e05cc02880f10795041e244805081e303c407fc44d07da0392078c01f01e20bbc50c841700a212240c580510912041a078c0ff01e205d43788051091205dc184417581e203fc3788051091214143b340f180a203fc1ed819b091203c42758505103a05d442a419b80a21224282881082eb094c12c40ff80a2124407f81750317069c28287e302ee1d3a0bac0ff020f0fb42828adf1096181431a80e481ff03fc23f8695020e1d340bb87e0820f13ac0c540ff88fe0ad2028c3ed006e0142079c33701bd038600e811480a3068c028824b01fe020a028c0f300a203840838175010605a40d7824f0a0a066c4d3410781c203cc028810702ea020c0b485050f0a0dcc17282ef13363194471410781c203cc028810702eb0aac0d74107810605a40d7824f0e7614144d140f380a205d4070c083091605f2028c05101c2020c0be848b02e5038607080f3020d06ae128845281e7020c0b4850502fa122c26680f30c1e1b82079c0f31145041e041817d0a0a122c266810681c303840d1c44d01c903fe242817c81c303fc041816901c20aac0d140e1810605a40d186e10ade175407083fc83471d8419c83fd0bae16cc1bf876281ff03fc223864d0eb503fe3a982b101fd064e2d9837e81ff1d4c275828d0ead020e01b850701fe020c064882b03460adc22a8083019203fc0c987748347020c06480ff049611fc2a1419382ee248a07fc0370106064c0fa80fe8327141c07f8193010600dc22a87b1039e098c578819d88fe0aba0adc339078903fe07f819308aa020c2838773122200dc0bb882281ff00dc07f819305ea13d404185070dea12540ad86330d76115413182d1051a249449385151241056e282850708aa133434540ff8a0e056c07f819308aa020c0ce82510cea249c3bb833901b6144c49c419d91921dac46383db0672036c1fc415b8a0e03fc0c98083104a0ad422a8cb70b9e30f40ea40ff8a0e064c22a8083019203fc28281ab02de056c245827a82b7056c26d40ff8106064c22a8505033a05bc0d180ff09b5068e4638339034506ae2458830834720543dc82230ed5064e28381930106092c282847f1235064e2838193089e03240d1816f017a15bc2ea815b07f9068e041824b006e14140cec47f1061064e041824b08fe19fa041c083001205961528bb682130adc084414385de0dca041c01f0012020c0b9410985622032041c48b00120a940418ca707e103861f6815a817b0aa43484097812e105a001c449000501560fa83e6806733b420a400981920144004803300aa0bbc05e81fd0d4d02f60648051001200cc01b813d00aa0bbc0da405581920144004803319da105a019c0550192014400480330a020c3410e8247013302e402fc64b026900ce064805509260324028800900aa017c17786a70066119410783530355017e28181a303b21a9a02ac0c900a20024676805505e211ca02ac0c900a2002402a8ced06b10156676848b08e60bbc353803300be13cc1f883e91952039419e8cc9001e1c941c0805480bf33b41f484610991014622a800d08fe2fe404c84f3094e05742818051070100260bd805f017a00240708037033a05bc2b5868f18ce1a442bd4107806e041a070c0bd00be00dc52485050285002625a8008817b0324004805f046a12d428282570591017e24580098012017c17883a5092a04240488117032600dc06480e106e6117c0b2816d01790596589850510b61d6c087881c81230e940e684a70121042602f83a5092a002401b84a1010603840b782f102120e92070c2b507b603840b681d1078e072c40b8375103103863d287470f4e1ea452287a080bf038402f816503270024282816f0326069e1fb819d8c0a2b7a0c9c7db0f7627cc3f1416580be002401b8505099a050e4218107851a212a05ec5050f59)) (q (ReplayFast.packedGroup 6 0x2a940308611171e01341ce80930162040c56d812f005606f403a8525041a14bc0cd8b8a81632cc40318a33007202dc5528093017601e40d18b930146026c058820902322bdc58b80c7044502c65c08b3117160c3c3b8409380f204740908125162e2b6c64a851680df04ec09c8b8b04122bda031cb3101a22bdc09c8057009201e45c980a30c222e3c1ce8093017200fc5c080cd0a3e01945bc81630162019c0318b91162e034c03740b180ae2cc43088b8f012602e45c0804901a22bdc09c8b93073a00fc066851f01620a72066c05700f2068c051805b02e60334012815908120602058c057166218445c7809301722e045c9839d0092068c058851b02e6033420480e481a3015c0248b3100f2068c5c980a30412034407a8b8b04be03ec56d80250c22016c5c7851b073a024c05c806f17022e4403380b0837b01e426f84dd09c2026c0ef81e305b22de2066ca33034602940668aa48337082c12b4181830209dc56d408185fe066a03cc21f171e0204552827f00f22e345c9838b166202ec5c081a3037a2e5c14f871c837b01345c9839d0716066c59880bb170201840588525037901e60408aa517260a0c13f80bb170202045528b93043e2e3c0d182a3168e01e429685850e3a0a6c5cb42a38346102c072429f8b46149c0de427f843e2e3c0408093954a28cc5c9839d0346028c13f85a501262e341d5828387060e1c0e0c7091721024e1ce838b0755020610f80b7017228cc5c08029171a00fc0b981c1172a0a0c0408092841b0b9417f80b1061e1ada014cb3101722e0405b8a3317262e3c1ce804d0346028c04d802913a2016c207851b0a46147c2c38585053e12bc25c8b970a0212b45c584670276083418b8b7908f62e4214fcb93073a068c05183b0853b0de45c582578a022e5a10fc21f04ae2a9405b80cd8172033212bc21f172a18445c681a31726028c1c5829f170202ec519829d04ae2e5c15184fd15f9095e1cf825685472e345c9838b0346028c19382a317220e6c1d542a39292120c194429f9726087c5ca81a3045612f41a98725046e1094264421f843e0d4a14ec5a504ff068c13f426b991e2e420d1cb9304d6068c5ca83630c222e320d1c26b03462e5c5c9839f04d6028c3088c8f171a2e441b28067070a28cc05d80b701fa2cc45c08aa515ee06f4105804b02723162135cb93014600d45c780bb016e01341ce835717022a945988b8d00c2088c293829b172e082c135429b81762e040268b93073a2cc405b8aa500c2088c29280b1033509ae298813904cb03f457b4223807206f41c1838717220c7419f41bd82a6040c56d419b8a022e2a0b3cc831715042600a80090211055e28489d4825714fc437401b82ae06f401b8869033626e400d89470a1227bc01b88690fee06f43cb8167044609cc2b7856102560c140098264825706f43cb816704e615c42a3812b04cb12244d24223806e21a40b587f6837b006c0de88f9128e14244f7848707c627920dec1bd02af006c4a3848b02ad06f600d894702ae00dc43481670fee006c4a3822308fe27b20b3c01b04d6251a00dc16700361cdc20b416782ce0bbc47c41678036123c00d848513ca05ec4f689b902ce00dc434829b04ca06f214dc3b713b506f64f783db16d2173c2dc41678916006a0a0c2330dfe05ac0a0401b806e006c4f2816702f622fc434824f037a26e40cd82710ae216cc2fc89da852b0fec144c5b30cc90a1e0f28cb08037276c4e7817b117e00dc434824f0fee06f43cb8481091a27b44d283d5003623e20dec1bd000221a20dec7f7052a06f42b4857909061fdc4f68289050e23e20dec17b117e093c0de4295852a273c4dc89e5134a05ec45f87f706fe16d42b986fe852b26943fb8295090227b43fb857d0b860a1c47c8a0d0b9628044ed429582f622fc2b686fe84d7005415688be837b05ac13586ff002a06f2143c2510396318c166810b05ca0a1a144c48d010a2792143c30d061604c406b8133017201c401d82a504560a1c3fb808d091a27940b8814104e50a1e18681fd02650a1600a8a968507102419e427f8a3e029213cc76901b622920d7c0db035d099e15b880884b30aa4158885684af12cc1d64255918a002445d4195832a1eba129c243182205bc3d7424398221fd2120c505046d0556120800102aa076600a82b703b10556120800102a9090658180150a7a243a11dc48101c908de588899101ca038e24680e2846b072c114c62118d5089621f8233031e1ca437f4223845e07ea108c23303f5032624680c884030804107c48701c908064b8850512e507ee0b5864883eb05bc36641f1860602820f3c01503b3225c154883a83ab005429d41d1802a160a0e6c681105605ac3e3417382e6143a0dfc03d049506f645a88a5076e12242468483118a22f44618a17112d06e61ed8c0b0d42170c2e285930b360fd42598b08836300dc4094147828e0d420d1c41d06a505b61cd83850bc90596014805b047a02b459a411f858e30c200ac037002903fe3d881be81cf039c489894681df06e421340898a8631d200ac01502ca022403580c9002a0594044848d00d502260b287cb037e047c02a808908fe03bc52a82af154230fc583408982ca109c0df811f00aa1f2c07f80ef15420ccc2d8859b15d21204044411f891a03fa044c2af00aa02241ba82b310b9) (q (ReplayFast.packedGroup 6 0xbc05582b70552000c2198015114a02ec033818b1179019e001848708c60f7c00a812105de13cc0a385010c7a047c148402f805e019c052402f817600bc00182a5109a02f4243806502a6053205ec43308ca219411f82530ced00be00a88030562079a001c2a502b20294001823f03ce094c017886508a2058c426402f82b202941528003047e094c0f38015055222f42288164800705640aa814f014a019401782a910ca213442b83370c6a1c5400186770b1e0ad405e81b706da0d2462f402f814a005445e802f02de059645281638cee02ea0acc15900cf0adc243806682b305640a681e70176005424388a502a623120acc2a9056220ec05d814d090e21340498153891a1204084804707520ccc32d414d829a00dc1588118829b005445a82b7006e202a0a4c299041e08da0a2c09b07e504de284893c825f13cc00d84f5118a27544f083b90d12123c4f5412d89e6006c27a812d025e0ee409b8145118a1ff40b584830dfe0c344d5856f045606820a2c4f509e6006c0a287b70d1212043fa414589ea13cc00d8137006e048409f823302d6120c44e80130abe15b40218272827f13cc09dc0af003504de3b48751015e1e72097c8af0fda02bc4ea412d93c222d405787f0824300dc152830b03a1046600a88b505522172088c01510ea0aa440f4109802a2114154889c80cb019404940bb84b202ea067cccf1279001e08b8115000e033a07ecc670d3633f207dc8450eba01cc3d740f587be13d425581910e4a1622076c037068d039e117801281c3115400a84fb0d1a132c53f40d182fa2b62067c1d301c20b7a066ca891851031e1108b00818b218424f40c382de0ce4137856f0ae2175414a40bf8466004a05ec01b002a00f407340bb802a099c45740b587b202f40b7843b14fd02ce19b80b181b605bc13983f9051215c201cc9ad007102be1548224815709a40ec4089895e0222054c27b06e1029608481d48147005450a4093801221ba046c10118e5022e06d83b709510206107824080f30dd40878c6b0ad230f41e9403182e20f6c12881cb18ce16645b5856f0ad200c42b085df0af212fc526846d08e218240548123071208541d1813f18b501be3528b0680d33404317847880cf14140044065802a0aa446240638d7e319a005c2a9031e002a030c5071659016e337886e80af1a244e4404d8ab6187c51e4047802a011c15a404984ba03b2023c2a91185010e13c881280830f74508402b8f161e3c3c3802b079900fe3ae879b0f2a1bc43b4403985da0b6a01ac25316d900be00a81b080130324431802f10aa212c00486050b5a156c11b400989d213ec22a80090aed00be00a8009054d00ae3c7834d0f0500a6014854300521cd4014857703a200a40d384bb005303040be82530359009e1238415192100961528a1303a10086020831080172cc4021800b00c2012401a400b804e2b6c0178a33004a02b402d851b00862e3c0308aa500162bdc09c8038801700ac0308aa5007e01a41008043171e002c5c883a10632009c56d802f14660094056805b0a36162c1a784ed009a019c0148039026e01bc09d8b171716033c66283eb052e2e5c19084130042053428580c3018a044405f403980d2002c5c883a1009a019c01480390a5d00be023802b971a002c5c88043171e0e840138adb172602cc1c2802b075628cc2d185a70a4e15440a98aa5040a047407e80568017002c0178aa480170e54014837b06fa002c242808c805f009c56d802f166101860138adb005f0494017404999122a92017c061009200ba030c047005f2e4c0558b8d08de00bc519852b0aa203f459880578fd62bda023c0290a81010e3088b8d17262cc40218a33005609aa021cc8f04ca2e345c98b91070a0e6c03380b3004e2b6c014804b0272011c5528069040a0474286803984060282015c23d0c2a05b2013c027007200ac5c640399726009c0818a3300720e6c1354027820628cc5c78b93006a0e740578039171a009c1c183ab0b4a147c05283971549009e01c8b8d015e009c0148c9b11622a9418e80a51722148c1c38a568073009c021823d0c2a1792013c11d00722a940968b31162e04dc0138b8d172602cc0a2854f0a3e08f402b4027804e015e0818a32804f00e45528b31025a2c5c09b811d172602cc0a2854f0a3e00a402b80270bd62d1a02bc05700c500e608e8061171a00e4024ca3316622e4c02480638c2200d201cc06100722e32030c103023a28cc2378b92809302cc01180a50a3a149c03b8ccb07060702021c02907060e2c0458aa48073010c0148c168057010c2f9831b15a100a603c81a301462cc4037802b171a00e451981650a4215440a2802b171a068c01c8a3302ca148c2c285210aa201e4598806f1726028c0148aa501722e0405a814901022e5a014c0291662012403c403980522cc403c80b7154a00e4024c12116b22c5a014c029009202dc0994049823a00ac5c68079166201bc0d180a3146617b40b24029823a00ac5c68079166201bc26f84dd09c2068c5c980a301360184519804902ca11bc28f8aa5017200a403e807f17020b646108b7917220e6c0324061823a00e60158b8d00f22cc403781a31726028c05d80b717022a941c5802f0a5614b42a885850e3a2e5c2808166805701e4598806f03462e4c0518063146602ec05b80391702) (ReplayFast.packedGroup 6 0x26ca002c17b000a007c02d89d90f2200dc42e89b3095e07e408c80b1066e052202dc01f091a26740a4803710ba22d43c8811913660ccc2e58160803f1414002c05d000a278400f89d6800b017402d800513b21e444d981a509161fc40b881af00d70cdc022405d800a121c4f0405b806e001442e4057801226ba028c35f00890136004814a808b02041078b11041e055411b8001107601143c1804d0fae25ac072897d0116237c048848d112e25740398140809b123c07240458476263c02288df000220ec1078155046e039424782110fad011617780011076083c36f830d01ca123c02b80278132009a01ec2e508f10026026800919da011422a8015091e016c072803d08ca124419e805103e204142e94051891e039400a8353013d0116004848500b900f6676848f00720114248833d007a09743928668807b051435381f106a6322405e400980d6016c01e80510a0a001401b800901de163404385070e6a19fc48d8b01161e0dfa028c06b00ba120402d805080d70324002803701c2181422a801501ea016e002804d00b6038428380ff0c1a16cc3018c3d04c60f04244880f000a29aa02dc47f00b90136002812100b6121c04180e10c0a1154035804d000a00dc04b85070eea1d241fb8754812f141c02d8083090e038430285ad08aa01ac002803702ee20ac41480f301c9016e02d80838106007c0358037000a141c08a888110561dd40a98936810701ac01b8005090e141428385770cfe158c1958153127501ae0028037002a007c0358487039d0136245804d00b7115400a8005006e06a2026c48b003e0134028c0050a850136240805c8073020c0028039006e01342438576809b020c002803909e600dc0c480390106025c002803700b6014427280e501ee19b402687c50519025e22080e48107016c01c8051006e211404b803709e6006c42b808310c9025e02d80370072211442b84f30036014424380931076291c3384083809a20ea01cc0390902020c248808300ae001427a80870c4e015c27a8083010e141c00287c7044e2202041c039090a020c02b800500a213d427980370a0e07342838005012e029443c887d0cd6220a052c5070556093c351873b0ae2245c0c9814c812f001448a893711021a8c2b885b305420392041c4810071015e01c8481007211fc02b84f30036039460a8bf9069a016c0a5833d06a62fca02dc4830071015e2e584f3003613d402b88ae807313cc27a805100ba172c02d8083003600e427280e5012e0cdc21c8c57049e1a5438a88ae812f22f44e4824f0e15020e02e801b006e215c43282b502d220ea02ec0050495016e24384f30036016c4f883dd090e00dc04984f30036172c27a88c50dca15a402e86ff0ff9017601b8487025e024a02dc48d00ba016c24787fa80bb172c279801b006e13d4272805d102621740e1884480bb0f7402e824f0bee176c20d405d916a29f444e405b8b9613cc00d8487006e13d427284dd00ba204c42e805b056a0f74246884506ea1a84130810b103e308c657405d8b9613cc00d84f5027e1a5445a8a7d091a2272028c03709ea13cc028848700ba020c00d884d114a26fc05787e4810701442438005065501762478051806e13d4279803d0036172c42688a50d1226da01ec005024100e61ec83dd13d1009601b8024806b05f401a400d806e1972002c0e3000a33b400682390e6606d4186400d800a33b401b80a500a2003417982ef002f1a9c03f80a0801b001401b80a500a200346768503061a0fa456384dd08be2fe40728353000e026c10b80390d4e0e5c04f4007861a001c123400d802e33b428080a1000f01fc02f4005806e029401b8005074a00f4003800d17f214143c9800902ee26d2002c007001a005c25684850009005e10e821a801b122c002c03702c600142448050800b00dc002803d01ca141412a87f30012093c5f789c6800b0bc401b805d002e00140c180830912003202ec007074a005401b829307d21a642418050801b33cc0c6400782f6025c140805d094e0034177800706b9003601e805d094e003404b84a301e2045c0c385050f26275c47a89e7160a1fca02ec03d012e13cc07880370a060b941778c1f00ba141400481ab0f26275c47a8249138d025e14084f301e2122c04b81650a061784074823906220a3c248808281d300f46834097806e0bc404b80a101d204f20b2c03d0916341c11c8501061903c62328489006e02940784163806e02920acc18f1025053600d814d0c55054e06d8aea829b053401b8850829b05344e2816f003605344e2803d01c218142b5801502a505360a6801a82a7319c53c88ec829b141424389cc8243141c07fc0ff1909045619580ff806e03fc24587c081ff24ac24389231206113407f882507ee1814070847f037d02562a8809481eb19e42bb40ed84ba120407a8ca311dd038608a80ed0a0e115400a8487006e13ec274892f104e122c07087c281db03b408ac455002a2b7a070c17101c103b622a8015006e128442484f909f6133c27484e70c721fa44e58487163a09f2003c1150dde001a018c0ed0061047e076850a812b03b404a40c381da14c205fc9a90fba072c47240bd97b20b4c5ee40bb867205bc00180c309a613541fd861f02b502ae0b589b080cf036c5058270800700dc001803703a100be0b580be8007)))) (q (q (ReplayFast.packedGroup 6 0xdd40a483cf0b8617142c985af0b36177c67d804d0722335c0f2848b01be02d20b3c4b10255059607f8509010d058e073850901d1058611483010c910026004825a800f002400341598012056201ac009006902fe00480be81f7002407d412d801204b2088c00902210426004810882af00240ab40438012010a032c00900c905760048194807f002401f402b801200aa095c0090255006e004801a82ab0024129415380122f9a0a6c0090a7d052e0048ca0829300242e540c1801203020a2c0090ab904fe0048538827b0024625413b80121be209bc0090d0904be004863682430024381411d80121d1208cc00913a9045e00488f0822b002442b410d80122532082c009132903de004889c81eb00243ee40f380122112078c009133103a6004891c81cf00244d540e580121bda071c0090f0d0386004879c819f002441940c98012207a062c0091025030e004884c817b002444440b580121f92059c0090ff902c600487cc8157002447240a780121ef204fc00911fd0276004887481330024475409780121aca048c0090f6d023e00488c4811b00243b7408980121fb2042c0090f5d014e004875c809f00243c7404980121e2a023c009010a1234003404180a6123c0048053090e01244a58041006e011c01c804f11fa0bbc0dd80c480a700240038037008e0024024894b006e0ad4020804f11fa29e446180b5003612d40dd4049806e0ad4159805301120bd412e84f50082334c31982db19ce0122044c009006e0ad415980410f36230c4de819f179215c42d980678bf20012029c00911fa013e0048005006e0ad4020879b011626f2020c067091a014c02781750012019c020894b090e27c402987fb006e0ad402786a700e202e418682f10282230a03ac07b19810106004804100cf00240338075091226a203ac009009e23f401b82b50006014c3fd800702e2319c2b885b313a626f4550804480cf002402780530e8227c4284894b002f005c24940538012008c2458b86809f014c004800707c6013a029c00900a601044a540538012001401b82b5004629e45068a130ff6230c08589d3054a093c5018569187a30ca027c009000e334c1de894b0046124a020c48719a100460ae81970332004201ec47f005100ee22b8044805b0ccc0224023891e1244026848f09220cf40ef811d05fa122c0a784651676013c2a68527007604d456180a700ea00b40118b75011a29b201dcc8903fe07f45368b7503662f2a003c03b1342001c142800500821e544db803901620edc47b803d00a622f423f82f5012e27a2029c0410f2a00dc43280071286001414280b111ee02643fa803b136e26845e4856f0ac2090c07340418076001c14289b70082024404e800502960cf41be859f00a62f52020c0390076001c04489eb0916052c19e847f013a06140ee837d177100f60038ae08077001c2448ae0800f1cb4003803b007a1e5400bc03915f6005a01ec9c9000e23dc002810f006e2194128809f0fea26dc06d868300ce16ac2da85790a920a1c652403b813e001c01d8795007a005417882bf00820c3c0478117151900f64d0809f0fea00ec3ca8073007a27ac01b80ab10c900ee04f80070fea00f44f5803710ca05ec45e80830281001e04f87f5007a27ac17e803710ca001c53c89a1117a0504039803a813f026447b809f000a1e5400180b1806e219404589b68157050445e40418fea268401e89eb006e219453c88f718d615bc2b0802e80771e54048803a807b11fc24587f5006e21944f489c9016223dc0ee825101561e540018a03008215a400d8579007a18ca055c48b05fa122401d404189da0f7443282510fea1cac1218a0303f60104055856f0ad208b4118849b021a043c2b085df16d2030c0f684710776165403983768163122c3fa82fd006e0bbc0038a790c66268401d88bd00361ccc3ca808f043201cc121817d02fd029617782de813f0264396803915f60fca01dc9430e5a124c04f803b11ed027e1f487328077250c24989e90fea1cb40e583f1054a00dc432809f021604cc098803b01ae330418682e50451027e01b886504a6166204cc4b50112122c4f540978c66140c00d84950c49001e244803710ca27ac53c88bd0fea04ec24182ef0502001c0dd4091890a1fd404889430a12025a048c091012f11fc4f5409194f222f401b8865027e29e445e82ef006e219428184a70275021e00489be8103000c1058213038901760b88272803f002449a40058012001402e89d9006e05bc42e400582920204002808713c1001600f84af096a0012043c48b003d020600f848b019d007e01b885d010223cc128805d13b21fc40b8801f133a052419a8005010e2dac23f89de810f00dc08c4005803e267402e89d9066a00144f0844907520e4c041c0710d4d020601b885d00ba27643f88171000a26cc0a483e313c2112433b89c280bb123c02e848713c2001424086a70fe223cc4ef81cb003e00144ce8149075205d404d80b903b608cc5d6405d890e27843f8805d01020bbc45a803710ba00140a0807100bd020624380ce80bb121c53c80ce803f007c24489e0803f172c4e1801f116a05ec09b401f89221fc401b885d029213c4246848313b2277c2248a64800b0014004801f019d016e1d48044803f121c00489d9001200dc42e814908a200243c880030166) (q (ReplayFast.packedGroup 6 0xdc016813d0b8600642c985af02ca32dc0b3815a805b04f41e7400d800a0e0c0068087076e1ce4026809f0b8615b4242803701660424049400d81ae039c043804106ea01cc00681350b8a01c42cd802d072101ce073804106ea021c1db80d7013e00dc01c809302320944098810b023603540698a7309c617142e485c707ae177c2c08b7d08d60b3c18a808e801b0134020800d026101a60348005074a00c408c808f077213c4039801b06c20182039c001006200dc563848105ca0104032823480d30e0c12883a5000200140188037058a001c007817109e62b1c13882e50ade15a42ef857919fa0b3402081c901d61952031c005092a01a4000806300362b1c24082e500820dd40018251045209b40e5856903c20222034c00507060b14240804106ea125c00d84f3030a0df412280c10a122eac0e580b080c7125c030c4810081017e06183ed000a01840678001001e0a0408a85f90b5630f4619810b021e0fbc029404d8902013202dc08d01b6026202cc0370302033a02bc0f501ce03cc0b080aa809b00dc02380090062012c026802880a300c40b1404d8062050c007401f82ae007a025c0310925011e00480458906011a01fc009006202cc01f80438a1202c201fc03f003604fc00784810082002424680f514f2024405981c3000900fe0a18009027e011c177803b861a017c03a8182801312440048997000a042c27a825d01ca0bd4247800700760f6c01880428013124400484ff05ee123c67680a100fa174c09982d50c82174c0188725020605e2004c023092200fc00481c9091e001c01d83db006e02d4018849508da178c2f385c70096042c0028045009a1a8428483b90231013607b8b3d01e1011602280e8809700240fb8132808b29cc07f40438a061254615816280130b6c26e82df000a042c247800700760f6c01b80b5006212442818495185603dc074800903e900ee2428040801b042c0064035891e003e007849117f2006c0038001006a09a40b78003008900d65fc800f000e006c01b815502fa02140498cbd046617640ce85590292120c34c83a502b1003e00d800707b20004007803501ce00dc0b68032806b001c007801b07b2000401a8037006500d605d816d010d003e01b8bf908be006c0008043006a0004003801b07b22fe40aa8cbd000600ec2e885ef008a02140078aec808b0f64217803a806b05540be800105fa2cbc0038155197a17642ac817d07b2000c0408035007603e424c8af50202012c09c8a2b040e02b404a403b816600ec049404388be2fe40aa80d0807f00e428140338046052a015c001000a1ccc1ba802b0ad230f401983d300d2013a01dc17114fe0172019c001000a1ccc583859d00570134136400d94e60012000c00d000200ac019803b0922052c06d8104807700ac0188001001a04ac0ae82330086036c0b5803b028200fc0f7403b806600ac02180db020a015c0188001001a04ac0ae823300760494091804500a2170c619800480a305ac2b685550b76044c08b8051153d011601d8b41091a1192021c001006600ac06180f3022a0ed40228123000a17d402180de808b00040618115076a00cc0798031001a04ac0ae82330056010c61485b10b56158461e800503d60f440e4810b021e0294064404380d612340034033805600c4000800d0256016c019815d00e6010c0618115005a0332021c07301b600bc0a0803f8abe010c2b68a7902120262019c02b00020034001814b01b6048400284b50132043c0198c6105ca105a019c00d0002052c0b7848f000d00ae002800d0002014c02480dd01b204bc018812b007600ac071849102ba08cc0b58033011a0424031856f0ae201642ab85610b6605240f781e901be054403b8177023e1492019ca79091a120c01f402b8092013c0008053025600ec1c1805b005a00ac614801b0b6216d42c8859b0ae60114584838d069201041b7803314f2121402186ff02b900ce1758566803b031c1fe80c310a60452007c09300b603ca006c0d7026a00cc03f80b9061a01ec05b809b006204c4011815f052600e43998501023600340a3800f03ae007406980cb06f6053c2408ad708d100ce0198186829f053c0bf41878062060e011830d02f6091a0bfc49300820ffc126827502fe14a20bdc03915f5008618880b903fa00820a7c17b029e0f7c00d4181806201820a5c0050922052c02940eb81d60dea0a5c0b50192043c0188093090a123c15a800701e6030c0a583b7037101161b5804482ff0d6c022405980b201120bdc445008905de198804482eb112402240638006018a0b9c03109ed05b6001845a82d3000c50441618006084205fc4b5017d052600181c4822f000c0e341138006280a084c0030e3100ae0158044820f00c40f940e5935a041a05fc143037502d60188093096a027628480ce80d3043c08b405582e2319c2b785690bbe15e41288068809b0944127809c80631224245847f009a00e402a80e9006202d408980aa816b0134082803701e600c407180050212022a018c04d091603d401b80f301ca11fc0208487000e000c09f86a7015602fc0388031164101562438007006e0134079848b01ea05c4072847f00820bf402a80b501c604fc05580bf0062058209fc48707c6001a05ac037020a03cc020813f0dcd013623f8487000e00141c1804107b6) (ReplayFast.packedGroup 5 0xee400480370126094407380070006054c02e80fd0ae6010426b801b002600f2008c0310016001400480370126039c00880ef090a01040118c6b0ad230f458340238062002c0088021001a039a010c00b006200dc077810d000a002404980e10256049a008c0310016039c0028037012600240008023006a0194070801300f20102005c011091e002401b8011004a00cc00580410042001a012c01100160024020848f000e00dc28480cf0043112c0b440118016004402180410012058401b809c8023000c008800b001200dc0208005000200840e5802501e6009c02980fb025215142b085df03d612dc6074027808200240e582c50466009c2f48565010607aa013c005008200dc01280f306ea00240e582c50dda303c00d849509e62b1c0c2837d17620c1c5d540258012072c0008005058a00dc0188c6b045215bc17285df0dda006c5638495181e015a010c001000a00240188037010a03d40318c6b06ea15bc2b485df187a11ac26883ce8023012c005c003090a002c00880090062004c00cc481001d004e00082c5006e13cc253837307ca311c1728229039203ac23e4011801200dc01880050902003c1b98c4705ca045406283b90afe042c0878053026632a4010400b806e00c424080288013002400c800b0062058c005803701e603d401880e7027629e439980f7015e009c00d400b805e00940188037005602cc049816b00160384009855f0ada0534139400b805a00140188037005209140158093016605ac0178025009a01041ba800b06fa0182005c04d020e006c018803701260b0c0478011001500b601b80310056024c059816b023a00bc53c8733011e1bfc2b7856100260384026803902f6009c0b9402b806200dc284802b019e045409b8733000a0ee4016802780620bbc2798027017d00ae2848031005602c4044803f000a0ee405f802d803600b4007402b805e05ac015402f806208ac39980c0805700c4015801b005e0144177803b017d01460028025006200dc122802900a2129c020837d06ea01865b08bc101da0b0a028c025006e2b1c5e282f5058500be2798025006200dc24a8ac7075e0bd4122802905860f7c5ad8c5118aa154a015c0050a1202bc0158495092e0104026802f115a02f2017c03105de04b41d7402b804a00c401b802b0ade044c13984d5000200a4016ca7d00c100ae2ea85df051601b403080068033002405580a7006e03240b58031013e08cc08880a9000209cc2b78561005e07bc041808c801300c42428009015200dc24280090192025c05580410046044411c830d05e200aa004c4b5000a0024020848f000e01441ba83db0062))) (q (ReplayFast.packedGroup 4 0xc24180b302a6027c02081cb0c921c4c1144015802a005e2488008802b00c400a8017006e024a00bc017002a00c40a680b3000605ac13985710b66005c00a8031029a019c04340158a12005c01b803101fe033c0a28005076e007c00c85f9000a0edc01b80cf001216d42d9857316fa02f400a82730922006a00cc4d3078616d42b980a304d9005e0048047006202a401c8019002e00542418491091a010402c800700aa010a00dc16b016100660188009008e027c2488031016600dc0498009021a005c00a82510032319c2b785690ac215e42418041149a0c0423c4019806200dc049816b0165005e02c80310012005c0438019000e1244047810d01661b1c0028571076e01ac31f40178062059402c80090a12124405e80b1002e00662468008802f09a4003800302e205d4035801c8027026402d85f88023000c633805b04e5003e045804e801b1244018848d090633b400b400b801200c405f848d001d0026018800b01ce001400480370126094408c801101660034070802107aa01a402084a700310036018800b01ce0034018800b023200440598005006e024c07380090026006c0348481092a01040e5806e803700c40058119000a002401b809301ce03bc6358569187a006c583804080371204009c0310016046400880b3000a) (q (ReplayFast.packedGroup 2 0x60028015001a002c00080130b6a15cc00b80a702d60042000c0030002003400a80050036003a000c00d002a01240008005027a12a2006c0150012011c0064019806200242468018803700041d98c6a8033002401b8093002a021c003801901c212442418153008201ac3734019800e024c0008491008a) (ReplayFast.packedGroup 0 0x37003212bc00080150012000c06480470015000e246805f000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21129 : (runProg 6 (evenMask 217) (s21129,get4 s21129 0) p21129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h100 h104 h112 h118 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u48 := (R u112 Z2454 112)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u63 := (R u127 Z3211 127)
  have u111 := (R (R u112 (R (R (R Z2504 u80 80) u104 104) u110 110) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2506 u80 80) u104 104) u110 110) 112) u128 128)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u76 Z2275 76) 108) 112)
  have u106 := (R u112 (R u108 (R u76 Z2281 76) 108) 112)
  have u124 := (R u112 (R u108 (R u76 Z2287 76) 108) 112)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2435 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2437 111) 112) 127)
  have good : Claims4 f s21129 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5314,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1123 u94 94),(R Z6726 u104 104),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u118 Z2593 118),Z7832,(R u118 Z2593 118),(R u118 Z2593 118)⟩,Z3854⟩,⟨⟨Z289,Z5437,Z289,Z289⟩,⟨(R (R Z1340 u94 94) u122 122),Z6891,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R u126 (R u118 Z2803 118) 126),(R Z4306 u124 124)⟩,⟨⟨(R u76 Z586 76),(R Z5587 u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u64 Z1615 64),Z7276,(R u64 Z1615 64),(R u64 Z1615 64)⟩,(R u127 (R u111 Z3257 111) 127),(R (R Z4582 u106 106) u124 124)⟩,⟨⟨(R Z914 u84 84),(R Z5694 u100 100),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1923 u103 103) u109 109),Z7578,(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,Z3596,(R Z4999 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5340 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1169 71),Z6796,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2647,(R Z3967 u124 124)⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R Z5469 u106 106),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨Z1392,Z6953,Z1392,Z1392⟩,(R u127 Z2853 127),(R Z4376 u100 100)⟩,⟨⟨Z654,(R (R Z5609 u106 106) u109 109),Z654,Z654⟩,⟨(R u65 Z1695 65),Z7354,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3355,Z4675⟩,⟨⟨(R u20 Z973 20),(R Z5741 u124 124),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1990 7),Z7616,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3689,Z5194⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5369,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1228,Z6818,Z1228,Z1228⟩,Z2674,Z4194⟩,⟨⟨(R u1 Z392 1),Z5503,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u76 Z1432 76),(R Z7011 u104 104),(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R Z2901 u54 54),(R Z4470 u100 100)⟩,⟨⟨(R u7 Z722 7),Z5640,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1761 u100 100),(R (R Z7481 u80 80) u104 104),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z3427,(R Z4716 u124 124)⟩,⟨⟨(R u20 Z989 20),(R (R Z5793 u107 107) u109 109),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7691,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3735,(R Z5237 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5404,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1277 121),Z6846,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R (R Z2716 u84 84) u100 100) u124 124),Z4243⟩,⟨⟨(R Z462 u12 12),(R Z5532 u106 106),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7107,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u121 Z2963 121),(R Z4514 u106 106)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5664 u100 100) u106 106) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1828,Z7516,Z1828,Z1828⟩,Z3531,(R Z4956 u106 106)⟩,⟨⟨Z1077,(R (R Z5835 u109 109) u124 124),Z1077,Z1077⟩,⟨(R u121 Z2541 121),Z7757,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3803,(R Z5273 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5318 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1137 7),Z6746,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2602,Z3861⟩,⟨⟨Z294,(R Z5441 u124 124),Z294,Z294⟩,⟨Z1358,Z6920,Z1358,Z1358⟩,(R u126 (R u118 Z2812 118) 126),Z4318⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5592 u100 100),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z7300 u80 80),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u64 (R u62 Z3279 62) 64),(R Z4610 u107 107)⟩,⟨⟨(R u20 Z921 20),(R Z5699 u100 100),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1931,Z7586,Z1931,Z1931⟩,Z3633,(R Z5018 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5344 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1175 71),(R Z6801 u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2661,Z4068⟩,⟨⟨(R u7 Z337 7),(R Z5476 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u20 Z1396 20),Z6964,(R u20 Z1396 20),(R u20 Z1396 20)⟩,(R u127 Z2866 127),Z4400⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5614 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z7375,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3375,Z4684⟩,⟨⟨(R u20 Z977 20),(R Z5748 u124 124),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2042,Z7633,Z2042,Z2042⟩,Z3696,(R Z5200 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5378 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1233 u84 84),(R Z6824 u104 104),(R Z1233 u84 84),(R Z1233 u84 84)⟩,Z2678,(R Z4208 u100 100)⟩,⟨⟨(R u65 Z418 65),Z5517,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,Z7054,Z1461,Z1461⟩,(R (R Z2929 u104 104) u128 128),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z5647,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1765,Z7493,Z1765,Z1765⟩,Z3458,Z4924⟩,⟨⟨Z1023,(R (R Z5805 u107 107) u124 124),Z1023,Z1023⟩,⟨Z2204,(R Z7707 u104 104),Z2204,Z2204⟩,Z3741,Z5243⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5410 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1288,Z6856,Z1288,Z1288⟩,Z2735,Z4254⟩,⟨⟨(R u76 Z478 76),(R Z5548 u106 106),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1577 u63 63),(R Z7153 u104 104),(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u57 Z3021 57),Z4531⟩,⟨⟨Z864,(R (R Z5669 u100 100) u106 106),Z864,Z864⟩,⟨Z1837,Z7525,Z1837,Z1837⟩,Z3563,(R Z4964 u124 124)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5858 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2548 121),Z7769,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3809,(R Z5280 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5324,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1146 7),Z6771,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2618,Z3866⟩,⟨⟨Z298,(R Z5448 u100 100),Z298,Z298⟩,⟨Z1378,Z6930,Z1378,Z1378⟩,(R u126 (R u118 Z2818 118) 126),(R Z4330 u106 106)⟩,⟨⟨Z620,(R Z5598 u106 106),Z620,Z620⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z7310,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,Z3321,(R Z4627 u109 109)⟩,⟨⟨Z961,(R (R Z5705 u100 100) u124 124),Z961,Z961⟩,⟨(R (R Z1949 u46 46) u54 54),Z7591,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3656,(R (R Z5034 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5349,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1194 20),Z6807,(R u20 Z1194 20),(R u20 Z1194 20)⟩,Z2665,Z4100⟩,⟨⟨(R u7 Z342 7),(R Z5484 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u20 Z1403 20),Z6972,(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R u64 Z2883 64),(R Z4414 u124 124)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5620 u107 107),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1714,(R Z7413 u80 80),Z1714,Z1714⟩,Z3384,Z4699⟩,⟨⟨(R u20 Z981 20),(R (R Z5765 u106 106) u109 109),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R Z2055 u48 48),Z7646,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3712,Z5209⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5385 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1242 57),Z6832,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u20 Z2682 20),(R Z4220 u107 107)⟩,⟨⟨(R u65 Z427 65),(R (R Z5522 u100 100) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7070 u80 80),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u57 Z2945 57),(R Z4498 u100 100)⟩,⟨⟨(R u1 Z823 1),(R (R Z5654 u100 100) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z7499,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,Z3472,(R Z4935 u124 124)⟩,⟨⟨Z1058,(R Z5811 u107 107),Z1058,Z1058⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z7725 u104 104),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3776,(R (R Z5248 u100 100) u106 106)⟩⟩,⟨⟨⟨Z247,(R Z5421 u106 106),Z247,Z247⟩,⟨(R (R Z1313 u30 30) u58 58),Z6867,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R (R Z2744 u54 54) u61 61),Z4271⟩,⟨⟨(R Z514 u12 12),(R (R Z5557 u107 107) u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u127 Z1586 127),Z7176,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u57 Z3034 57),Z4540⟩,⟨⟨Z882,(R (R Z5677 u100 100) u107 107),Z882,Z882⟩,⟨Z1873,Z7532,Z1873,Z1873⟩,Z3569,(R Z4979 u100 100)⟩,⟨⟨Z1103,(R Z5869 u124 124),Z1103,Z1103⟩,⟨Z2570,(R Z7798 u104 104),Z2570,Z2570⟩,Z3828,(R (R Z5290 u109 109) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5332 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1161 71),(R (R Z6788 u80 80) u104 104),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2634,Z3918⟩,⟨⟨(R u71 Z319 71),Z5460,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1388,(R Z6939 u80 80),Z1388,Z1388⟩,Z2831,Z4358⟩,⟨⟨(R Z650 u109 109),Z5604,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u1 Z1672 1),Z7325,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3341,(R Z4639 u109 109)⟩,⟨⟨(R Z968 u84 84),(R (R Z5723 u107 107) u124 124),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1972 u104 104) u110 110),Z7605,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3674,Z5051⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5360 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1210,Z6812,Z1210,Z1210⟩,Z2669,(R Z4114 u124 124)⟩,⟨⟨(R u71 Z363 71),Z5495,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u20 Z1412 20),Z6993,(R u20 Z1412 20),(R u20 Z1412 20)⟩,Z2888,Z4427⟩,⟨⟨(R u7 Z710 7),(R Z5628 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,(R Z7461 u80 80),Z1729,Z1729⟩,Z3413,Z4711⟩,⟨⟨(R u20 Z985 20),(R (R Z5781 u106 106) u124 124),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u57 Z2095 57),Z7661,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3718,Z5222⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5391 u109 109),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u121 Z1270 121),Z6840,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u20 Z2686 20),Z4232⟩,⟨⟨Z450,(R Z5527 u100 100),Z450,Z450⟩,⟨Z1490,Z7093,Z1490,Z1490⟩,(R u121 Z2955 121),(R Z4504 u100 100)⟩,⟨⟨(R u65 Z845 65),(R Z5659 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1821,Z7506,Z1821,Z1821⟩,Z3515,Z4946⟩,⟨⟨Z1072,(R (R Z5826 u109 109) u124 124),Z1072,Z1072⟩,⟨(R u57 Z2509 57),Z7746,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3783,(R Z5258 u106 106)⟩⟩,⟨⟨⟨Z270,Z5432,Z270,Z270⟩,⟨Z1328,(R Z6877 u104 104),Z1328,Z1328⟩,Z2758,Z4299⟩,⟨⟨(R u76 Z575 76),(R Z5579 u124 124),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u127 Z1597 127),Z7225,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u64 Z3089 64),(R Z4548 u124 124)⟩,⟨⟨Z910,(R (R Z5683 u100 100) u109 109),Z910,Z910⟩,⟨Z1894,Z7568,Z1894,Z1894⟩,Z3589,Z4988⟩,⟨⟨Z1114,Z6721,Z1114,Z1114⟩,⟨(R Z2584 u58 58),(R Z7810 u104 104),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3837,Z5307⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5315 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1129,Z6740,Z1129,Z1129⟩,Z2596,Z3858⟩,⟨⟨Z290,Z5438,Z290,Z290⟩,⟨Z1341,Z6901,Z1341,Z1341⟩,(R u126 (R u118 Z2806 118) 126),(R Z4307 u124 124)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R Z5588 u100 100) u106 106),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u64 Z1616 64),(R Z7293 u80 80),(R u64 Z1616 64),(R u64 Z1616 64)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z4584 u106 106) u124 124)⟩,⟨⟨Z915,(R Z5695 u100 100),Z915,Z915⟩,⟨Z1924,Z7581,Z1924,Z1924⟩,Z3606,(R (R Z5000 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5341,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1171 71),Z6798,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2651,Z4056⟩,⟨⟨Z334,(R Z5470 u106 106),Z334,Z334⟩,⟨Z1393,Z6960,Z1393,Z1393⟩,(R u127 Z2856 127),Z4379⟩,⟨⟨Z657,(R Z5611 u106 106),Z657,Z657⟩,⟨(R u65 Z1698 65),Z7356,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3359,Z4679⟩,⟨⟨(R u20 Z974 20),Z5744,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1993 7),Z7621,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3690,Z5195⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5370,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1229 u84 84),Z6819,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u20 Z2675 20),Z4196⟩,⟨⟨(R u1 Z395 1),(R Z5504 u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1442 u84 84) u124 124),Z7014,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,(R u118 Z2908 118),(R Z4471 u100 100)⟩,⟨⟨(R Z779 u12 12),(R Z5641 u124 124),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1762 u100 100) u106 106),Z7489,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z3441,(R Z4722 u124 124)⟩,⟨⟨(R u20 Z990 20),(R (R (R Z5794 u107 107) u109 109) u124 124),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7695,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3737,(R Z5238 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5405,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1279 121),Z6847,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R (R Z2717 u84 84) u100 100) u124 124),Z4244⟩,⟨⟨(R u76 Z469 76),Z5539,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1499 u125 125),Z7145,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4523 u109 109)⟩,⟨⟨(R u65 Z854 65),(R (R Z5666 u100 100) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1830,(R Z7517 u104 104),Z1830,Z1830⟩,Z3533,(R Z4957 u107 107)⟩,⟨⟨Z1079,Z5854,Z1079,Z1079⟩,⟨(R u121 Z2542 121),(R Z7761 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3805,(R Z5274 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5319 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1139 7),Z6756,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u118 Z2605 118),Z3862⟩,⟨⟨Z295,(R Z5443 u100 100),Z295,Z295⟩,⟨Z1361,Z6921,Z1361,Z1361⟩,(R u126 (R u118 Z2813 118) 126),(R Z4322 u100 100)⟩,⟨⟨Z599,(R Z5594 u100 100),Z599,Z599⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z7307,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,Z3317,(R Z4612 u107 107)⟩,⟨⟨(R u20 Z922 20),(R (R Z5700 u100 100) u124 124),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1937,Z7588,Z1937,Z1937⟩,Z3642,(R (R Z5019 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5346,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1182,Z6804,Z1182,Z1182⟩,Z2662,(R Z4074 u100 100)⟩,⟨⟨(R u7 Z338 7),(R Z5477 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1398,Z6965,Z1398,Z1398⟩,(R u127 Z2869 127),Z4404⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5615 u106 106) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R Z7398 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3376,(R Z4685 u124 124)⟩,⟨⟨(R u20 Z978 20),(R Z5750 u124 124),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z2052 u48 48),Z7637,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3707,Z5202⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5379 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1234 u84 84),Z6827,(R Z1234 u84 84),(R Z1234 u84 84)⟩,(R u20 Z2679 20),Z4211⟩,⟨⟨(R u65 Z421 65),Z5518,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1464,Z7056,Z1464,Z1464⟩,(R u57 Z2939 57),(R Z4490 u100 100)⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R Z5648 u124 124),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1770,Z7494,Z1770,Z1770⟩,Z3469,Z4931⟩,⟨⟨Z1032,(R Z5807 u107 107),Z1032,Z1032⟩,⟨(R (R Z2210 u44 44) u47 47),Z7710,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3756,Z5244⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5412,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z6858 u104 104),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R (R Z2740 u54 54) u61 61),Z4262⟩,⟨⟨(R u76 Z480 76),(R (R Z5549 u106 106) u124 124),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1580,Z7156,Z1580,Z1580⟩,(R u57 Z3022 57),Z4532⟩,⟨⟨(R u20 Z875 20),(R (R (R Z5670 u100 100) u106 106) u124 124),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1839 u44 44),(R Z7526 u104 104),(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z3564,Z4966⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5860 u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2550 121),Z7774,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3823,(R Z5282 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5325 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1148 7),(R Z6774 u104 104),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2625,Z3868⟩,⟨⟨(R u7 Z304 7),(R Z5450 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1379,(R Z6932 u80 80),Z1379,Z1379⟩,(R u118 Z2821 118),(R Z4340 u109 109)⟩,⟨⟨Z631,(R Z5600 u109 109),Z631,Z631⟩,⟨Z1659,Z7318,Z1659,Z1659⟩,Z3323,(R Z4628 u109 109)⟩,⟨⟨(R Z964 u84 84),(R Z5714 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7592 u104 104),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3661,Z5044⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5350 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1195 20),Z6808,(R u20 Z1195 20),(R u20 Z1195 20)⟩,Z2666,Z4108⟩,⟨⟨(R u7 Z343 7),(R Z5485 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u20 Z1405 20),Z6976,(R u20 Z1405 20),(R u20 Z1405 20)⟩,Z2884,(R Z4416 u124 124)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5622 u107 107),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1723,(R Z7416 u80 80),Z1723,Z1723⟩,Z3385,Z4700⟩,⟨⟨(R u20 Z982 20),(R (R (R Z5766 u106 106) u109 109) u124 124),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2083,(R Z7647 u104 104),Z2083,Z2083⟩,Z3713,Z5216⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5386 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1248 57),Z6833,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2683,(R Z4223 u109 109)⟩,⟨⟨(R u65 Z430 65),(R (R Z5523 u100 100) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1484,(R Z7072 u80 80),Z1484,Z1484⟩,(R u57 Z2946 57),(R Z4499 u100 100)⟩,⟨⟨(R u1 Z827 1),(R (R Z5655 u100 100) u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z7500,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,Z3473,Z4937⟩,⟨⟨Z1060,(R (R Z5812 u107 107) u124 124),Z1060,Z1060⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z7741,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3778,(R Z5254 u100 100)⟩⟩,⟨⟨⟨Z267,Z5428,Z267,Z267⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6869 u104 104),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R u118 Z2748 118),Z4291⟩,⟨⟨(R Z515 u12 12),(R (R Z5564 u109 109) u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u127 Z1588 127),Z7205,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u127 (R u121 Z3055 121) 127),Z4543⟩,⟨⟨Z899,(R (R (R Z5678 u100 100) u107 107) u124 124),Z899,Z899⟩,⟨Z1876,Z7537,Z1876,Z1876⟩,Z3570,Z4980⟩,⟨⟨Z1105,Z6717,Z1105,Z1105⟩,⟨Z2576,Z7801,Z2576,Z2576⟩,Z3830,Z5300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5334,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1163 71),Z6793,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2635,Z3931⟩,⟨⟨(R u71 Z321 71),Z5461,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1389,Z6946,Z1389,Z1389⟩,Z2837,Z4360⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z5605,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u65 Z1689 65),Z7332,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3351,(R Z4640 u109 109)⟩,⟨⟨Z969,(R Z5729 u109 109),Z969,Z969⟩,⟨(R u7 Z1981 7),(R Z7607 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3675,(R Z5052 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5361 u100 100) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1217,(R Z6813 u104 104),Z1217,Z1217⟩,(R u20 Z2670 20),(R Z4116 u124 124)⟩,⟨⟨(R u71 Z366 71),Z5496,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1421,Z6995,Z1421,Z1421⟩,(R u64 Z2895 64),Z4448⟩,⟨⟨(R u7 Z713 7),(R Z5629 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,(R Z7466 u80 80),Z1735,Z1735⟩,Z3415,Z4712⟩,⟨⟨(R u20 Z986 20),(R Z5783 u106 106),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u57 Z2097 57),Z7665,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3719,Z5232⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5394 u109 109),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u121 Z1271 121),Z6841,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2693,Z4236⟩,⟨⟨Z459,(R Z5528 u100 100),Z459,Z459⟩,⟨(R (R Z1495 u94 94) u125 125),Z7097,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u121 Z2956 121),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u65 Z847 65),(R Z5660 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,Z7512,Z1822,Z1822⟩,Z3524,Z4949⟩,⟨⟨Z1073,(R (R Z5830 u109 109) u124 124),Z1073,Z1073⟩,⟨(R u57 Z2512 57),(R Z7749 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3786,Z5265⟩⟩,⟨⟨⟨Z284,(R Z5433 u106 106),Z284,Z284⟩,⟨(R (R Z1336 u94 94) u122 122),Z6883,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2761,Z4300⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z5581,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R Z1600 u79 79),Z7232,(R Z1600 u79 79),(R Z1600 u79 79)⟩,(R (R Z3095 u44 44) u58 58),(R Z4566 u106 106)⟩,⟨⟨(R Z911 u84 84),(R (R Z5684 u100 100) u109 109),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1919 u103 103) u109 109),Z7569,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,Z3591,(R Z4989 u124 124)⟩,⟨⟨(R u118 Z1115 118),Z6723,(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7817,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3839,(R Z5308 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5316,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1132 7),Z6741,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u118 Z2598 118),Z3859⟩,⟨⟨Z291,Z5439,Z291,Z291⟩,⟨Z1349,Z6918,Z1349,Z1349⟩,(R u126 (R u118 Z2807 118) 126),(R Z4308 u124 124)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z5589 u100 100) u107 107),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u64 Z1626 64),(R Z7295 u80 80),(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R u64 (R u62 Z3275 62) 64),(R Z4599 u107 107)⟩,⟨⟨(R Z916 u84 84),(R (R Z5696 u100 100) u124 124),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1925,Z7582,Z1925,Z1925⟩,Z3613,Z5009⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5342 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1172 71),Z6799,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2656,Z4062⟩,⟨⟨(R u7 Z335 7),(R (R Z5471 u106 106) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1394,Z6961,Z1394,Z1394⟩,(R u127 Z2860 127),Z4380⟩,⟨⟨Z663,(R Z5612 u106 106),Z663,Z663⟩,⟨(R u65 Z1700 65),(R Z7357 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3372,Z4680⟩,⟨⟨(R u20 Z975 20),(R Z5745 u124 124),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u7 Z1996 7),(R Z7625 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3691,Z5197⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5371 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1230 u84 84),Z6821,(R Z1230 u84 84),(R Z1230 u84 84)⟩,(R u20 Z2676 20),Z4200⟩,⟨⟨(R u1 Z396 1),(R Z5506 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1447,(R Z7017 u104 104),Z1447,Z1447⟩,Z2911,(R (R Z4474 u100 100) u106 106)⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z5644,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R Z1763 u106 106),Z7490,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z3455,(R Z4724 u124 124)⟩,⟨⟨(R u20 Z992 20),(R Z5802 u107 107),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7696,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3738,(R Z5239 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5406 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1280 121),Z6848,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R Z2718 u84 84) u100 100) u124 124),(R Z4247 u124 124)⟩,⟨⟨Z472,(R Z5540 u124 124),Z472,Z472⟩,⟨Z1553,(R Z7147 u104 104),Z1553,Z1553⟩,Z3018,(R Z4524 u109 109)⟩,⟨⟨(R u65 Z856 65),(R (R Z5667 u100 100) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,Z7520,Z1831,Z1831⟩,Z3534,Z4960⟩,⟨⟨Z1082,(R Z5855 u124 124),Z1082,Z1082⟩,⟨(R u121 Z2544 121),(R Z7762 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3806,(R (R Z5275 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5321,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1143 7),Z6757,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2610 u122 122),Z3863⟩,⟨⟨Z296,(R (R Z5444 u100 100) u106 106),Z296,Z296⟩,⟨Z1363,Z6922,Z1363,Z1363⟩,(R u126 (R u118 Z2815 118) 126),Z4326⟩,⟨⟨Z602,(R Z5595 u100 100),Z602,Z602⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z7308,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,Z3318,(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R u20 Z924 20),(R Z5702 u100 100),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7589,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3649,(R Z5026 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5347,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1183 20),Z6805,(R u20 Z1183 20),(R u20 Z1183 20)⟩,Z2663,Z4080⟩,⟨⟨(R u7 Z339 7),(R Z5478 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u20 Z1399 20),Z6969,(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R Z2874 u103 103),Z4408⟩,⟨⟨Z683,(R (R Z5617 u107 107) u109 109),Z683,Z683⟩,⟨Z1706,(R Z7404 u80 80),Z1706,Z1706⟩,Z3380,(R Z4688 u124 124)⟩,⟨⟨(R u20 Z979 20),(R (R Z5758 u106 106) u107 107),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2053,(R Z7638 u104 104),Z2053,Z2053⟩,Z3708,Z5205⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5380 u106 106) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,Z6829,Z1235,Z1235⟩,Z2680,Z4212⟩,⟨⟨(R u65 Z422 65),(R Z5519 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7058,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u57 Z2940 57),(R Z4491 u100 100)⟩,⟨⟨Z811,(R Z5650 u124 124),Z811,Z811⟩,⟨Z1773,Z7495,Z1773,Z1773⟩,Z3470,Z4933⟩,⟨⟨Z1044,(R Z5808 u107 107),Z1044,Z1044⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z7713 u104 104),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3763,(R Z5245 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5413 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6861,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R (R Z2741 u54 54) u61 61),(R Z4266 u100 100)⟩,⟨⟨Z483,(R Z5554 u107 107),Z483,Z483⟩,⟨Z1581,(R Z7165 u104 104),Z1581,Z1581⟩,(R u57 Z3032 57),Z4534⟩,⟨⟨(R u20 Z877 20),(R (R (R Z5672 u100 100) u107 107) u109 109),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1842 u44 44),Z7529,(R Z1842 u44 44),(R Z1842 u44 44)⟩,Z3566,Z4973⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5864 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2560,(R Z7777 u104 104),Z2560,Z2560⟩,Z3824,(R (R Z5283 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5327,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1149 7),(R Z6785 u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2630,Z3875⟩,⟨⟨(R u7 Z317 7),(R Z5451 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1384,(R Z6934 u80 80),Z1384,Z1384⟩,Z2825,Z4354⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z5602,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u1 Z1663 1),Z7320,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3324,(R Z4631 u109 109)⟩,⟨⟨(R Z966 u84 84),(R (R Z5715 u106 106) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u118 Z1960 118),Z7595,(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3663,(R Z5045 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5352 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1200 20),Z6810,(R u20 Z1200 20),(R u20 Z1200 20)⟩,Z2667,Z4112⟩,⟨⟨(R u7 Z344 7),(R (R Z5486 u109 109) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1407,Z6982,Z1407,Z1407⟩,(R u64 Z2886 64),(R Z4422 u100 100)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z5623 u107 107) u124 124),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1724,(R (R Z7418 u80 80) u104 104),Z1724,Z1724⟩,Z3386,(R Z4703 u124 124)⟩,⟨⟨(R u20 Z983 20),(R Z5776 u106 106),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u57 Z2086 57),Z7650,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3715,Z5219⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5387 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1265 121),(R Z6834 u104 104),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u20 Z2684 20),(R Z4224 u109 109)⟩,⟨⟨(R u65 Z431 65),(R (R Z5524 u100 100) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,Z7088,Z1485,Z1485⟩,(R u57 Z2947 57),(R Z4502 u100 100)⟩,⟨⟨(R u65 Z840 65),(R Z5657 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1817 u103 103) u107 107),Z7501,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,Z3510,Z4939⟩,⟨⟨Z1067,(R (R Z5814 u107 107) u124 124),Z1067,Z1067⟩,⟨(R (R Z2320 u46 46) u61 61),Z7742,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3780,(R Z5255 u100 100)⟩⟩,⟨⟨⟨Z268,(R Z5429 u124 124),Z268,Z268⟩,⟨Z1316,Z6872,Z1316,Z1316⟩,(R u118 Z2749 118),Z4292⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z5574,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨(R u127 Z1592 127),Z7213,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u127 (R u121 Z3057 121) 127),Z4544⟩,⟨⟨Z907,(R (R Z5681 u100 100) u109 109),Z907,Z907⟩,⟨Z1879,Z7544,Z1879,Z1879⟩,Z3574,Z4985⟩,⟨⟨Z1108,Z6719,Z1108,Z1108⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7803 u104 104),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3833,(R Z5301 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5337,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1165 71),Z6794,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2645,(R Z3935 u106 106)⟩,⟨⟨(R u71 Z325 71),(R Z5462 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1390,Z6948,Z1390,Z1390⟩,(R Z2850 u63 63),(R Z4362 u124 124)⟩,⟨⟨Z652,(R Z5606 u124 124),Z652,Z652⟩,⟨(R u65 Z1692 65),Z7333,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3352,(R (R Z4642 u109 109) u124 124)⟩,⟨⟨(R u20 Z971 20),(R (R Z5730 u109 109) u124 124),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1984 7),Z7610,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3677,(R Z5054 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5363 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1222,Z6816,Z1222,Z1222⟩,Z2672,Z4191⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5497 u124 124),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u76 Z1423 76),(R Z6996 u104 104),(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2897,(R Z4462 u124 124)⟩,⟨⟨(R u7 Z716 7),(R (R Z5630 u109 109) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z7469 u80 80) u104 104),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,Z3424,(R Z4714 u124 124)⟩,⟨⟨(R u20 Z987 20),(R (R Z5784 u106 106) u124 124),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u57 Z2099 57),Z7671,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3722,(R Z5233 u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5395 u109 109) u124 124),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u121 Z1274 121),Z6842,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2713 u100 100) u124 124),Z4239⟩,⟨⟨Z460,(R Z5529 u100 100),Z460,Z460⟩,⟨(R (R Z1496 u94 94) u125 125),Z7100,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u121 Z2957 121),(R (R Z4507 u100 100) u124 124)⟩,⟨⟨(R u65 Z849 65),(R (R Z5661 u100 100) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,Z7514,Z1824,Z1824⟩,Z3527,(R Z4950 u124 124)⟩,⟨⟨Z1075,(R Z5832 u109 109),Z1075,Z1075⟩,⟨(R u57 Z2518 57),Z7752,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3789,(R Z5266 u124 124)⟩⟩,⟨⟨⟨Z287,(R Z5434 u107 107),Z287,Z287⟩,⟨(R (R Z1337 u94 94) u122 122),Z6887,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R Z2771 u125 125),Z4303⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5582 u124 124),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1606,(R Z7267 u104 104),Z1606,Z1606⟩,(R u127 (R u111 Z3254 111) 127),(R Z4570 u106 106)⟩,⟨⟨(R Z912 u84 84),(R (R (R Z5685 u100 100) u109 109) u124 124),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R (R Z1921 u103 103) u109 109),Z7572,(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,Z3593,(R Z4996 u100 100)⟩,⟨⟨(R u118 Z1118 118),Z6724,(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7821,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3840,(R Z5310 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5317 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1135 7),(R Z6743 u104 104),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u118 Z2599 118),Z3860⟩,⟨⟨Z293,Z5440,Z293,Z293⟩,⟨Z1355,Z6919,Z1355,Z1355⟩,(R u126 (R u118 Z2809 118) 126),Z4316⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z5590 u100 100) u109 109),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1637,(R Z7297 u80 80),Z1637,Z1637⟩,(R u64 (R u62 Z3277 62) 64),(R Z4607 u107 107)⟩,⟨⟨Z917,(R Z5698 u100 100),Z917,Z917⟩,⟨Z1928,(R Z7583 u104 104),Z1928,Z1928⟩,Z3620,(R Z5010 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5343 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1174 71),Z6800,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2660,Z4064⟩,⟨⟨(R u7 Z336 7),(R Z5475 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1395,Z6963,Z1395,Z1395⟩,(R u127 Z2862 127),(R Z4392 u109 109)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5613 u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z7370,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3373,Z4683⟩,⟨⟨(R u20 Z976 20),Z5747,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2031,Z7632,Z2031,Z2031⟩,Z3692,(R Z5199 u107 107)⟩⟩,⟨⟨⟨Z88,(R Z5376 u106 106),Z88,Z88⟩,⟨(R Z1231 u84 84),Z6823,(R Z1231 u84 84),(R Z1231 u84 84)⟩,Z2677,(R Z4206 u100 100)⟩,⟨⟨(R u1 Z398 1),(R Z5511 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1459,Z7025,Z1459,Z1459⟩,(R u118 Z2917 118),(R (R Z4475 u100 100) u106 106)⟩,⟨⟨(R (R Z781 u12 12) u48 48),(R Z5645 u124 124),(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨(R (R Z1764 u100 100) u106 106),Z7491,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,Z3456,Z4921⟩,⟨⟨(R u20 Z996 20),(R Z5804 u107 107),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7705,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3739,Z5241⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5409,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1282,(R Z6851 u104 104),Z1282,Z1282⟩,Z2719,(R Z4248 u124 124)⟩,⟨⟨(R u76 Z477 76),(R Z5545 u106 106),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1554,Z7150,Z1554,Z1554⟩,(R u57 Z3020 57),Z4530⟩,⟨⟨Z859,(R (R Z5668 u100 100) u106 106),Z859,Z859⟩,⟨Z1834,Z7524,Z1834,Z1834⟩,Z3550,Z4963⟩,⟨⟨Z1088,Z5857,Z1088,Z1088⟩,⟨(R u121 Z2547 121),Z7768,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3808,(R Z5279 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5323,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1145 7),(R Z6759 u104 104),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2613,Z3864⟩,⟨⟨Z297,(R (R Z5446 u100 100) u109 109),Z297,Z297⟩,⟨Z1372,Z6925,Z1372,Z1372⟩,(R u126 (R u118 Z2816 118) 126),Z4328⟩,⟨⟨Z609,(R (R Z5596 u100 100) u124 124),Z609,Z609⟩,⟨(R (R Z1657 u80 80) u128 128),Z7309,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,Z3319,(R (R Z4616 u107 107) u124 124)⟩,⟨⟨(R u20 Z926 20),(R (R Z5703 u100 100) u124 124),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7590,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3653,(R (R Z5027 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5348,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1193 20),Z6806,(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2664,(R Z4092 u109 109)⟩,⟨⟨(R u7 Z341 7),(R (R Z5479 u107 107) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1401,Z6971,Z1401,Z1401⟩,Z2878,Z4412⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5619 u107 107),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1712,(R Z7409 u80 80),Z1712,Z1712⟩,Z3382,Z4695⟩,⟨⟨(R u20 Z980 20),(R (R (R Z5759 u106 106) u107 107) u124 124),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2054 u48 48),Z7644,(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3710,(R Z5206 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5384 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1239 57),Z6831,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u20 Z2681 20),(R Z4216 u106 106)⟩,⟨⟨(R u65 Z424 65),(R Z5521 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7068 u80 80),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u57 Z2941 57),(R Z4494 u100 100)⟩,⟨⟨(R u1 Z814 1),(R (R Z5653 u100 100) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R Z7496 u104 104),Z1788,Z1788⟩,Z3471,Z4934⟩,⟨⟨Z1054,(R (R Z5809 u107 107) u124 124),Z1054,Z1054⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z7716,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3775,(R Z5247 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5415 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1312 u58 58),(R Z6864 u104 104),(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R (R Z2743 u54 54) u61 61),(R Z4267 u100 100)⟩,⟨⟨(R Z491 u106 106),(R Z5556 u107 107),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u127 Z1583 127),Z7174,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u57 Z3033 57),Z4539⟩,⟨⟨(R u20 Z879 20),(R (R Z5676 u100 100) u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1871,Z7530,Z1871,Z1871⟩,Z3568,(R Z4977 u124 124)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5866 u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2563,Z7780,Z2563,Z2563⟩,Z3827,(R Z5289 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5329,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1158 71),(R Z6786 u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2632,Z3881⟩,⟨⟨(R u71 Z318 71),(R (R Z5452 u100 100) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1386,(R Z6936 u80 80),Z1386,Z1386⟩,Z2826,Z4356⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z5603,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u1 Z1666 1),Z7322,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3326,(R Z4636 u109 109)⟩,⟨⟨(R Z967 u84 84),(R Z5722 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u118 Z1969 118),Z7596,(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3671,(R Z5049 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5353 u100 100) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1206,Z6811,Z1206,Z1206⟩,Z2668,(R Z4113 u124 124)⟩,⟨⟨(R u71 Z361 71),Z5494,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u20 Z1409 20),Z6986,(R u20 Z1409 20),(R u20 Z1409 20)⟩,(R u64 Z2887 64),(R Z4423 u100 100)⟩,⟨⟨(R u7 Z707 7),(R Z5626 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1726,(R (R Z7448 u80 80) u104 104),Z1726,Z1726⟩,Z3388,(R Z4704 u124 124)⟩,⟨⟨(R u20 Z984 20),(R (R Z5777 u106 106) u124 124),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u57 Z2089 57),Z7654,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3716,(R Z5220 u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z5388 u107 107) u124 124),Z141,Z141⟩,⟨(R u121 Z1268 121),Z6837,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u20 Z2685 20),Z4231⟩,⟨⟨Z440,(R Z5526 u100 100),Z440,Z440⟩,⟨Z1487,(R Z7090 u104 104),Z1487,Z1487⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4503 u100 100)⟩,⟨⟨(R u65 Z843 65),(R Z5658 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,Z7502,Z1819,Z1819⟩,Z3512,(R Z4942 u106 106)⟩,⟨⟨Z1070,(R Z5825 u109 109),Z1070,Z1070⟩,⟨Z2507,(R Z7743 u104 104),Z2507,Z2507⟩,Z3782,(R (R Z5256 u100 100) u124 124)⟩⟩,⟨⟨⟨Z269,(R Z5431 u100 100),Z269,Z269⟩,⟨Z1322,(R Z6876 u104 104),Z1322,Z1322⟩,(R u118 Z2755 118),Z4298⟩,⟨⟨(R u76 Z574 76),(R Z5575 u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u127 Z1594 127),Z7217,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u121 Z3059 121),(R Z4545 u124 124)⟩,⟨⟨Z908,(R (R Z5682 u100 100) u109 109),Z908,Z908⟩,⟨Z1893,(R Z7547 u104 104),Z1893,Z1893⟩,Z3575,Z4987⟩,⟨⟨(R u118 Z1112 118),Z6720,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7806,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3835,(R Z5305 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5338 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1167 71),Z6795,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2646,Z3963⟩,⟨⟨(R u71 Z328 71),(R Z5467 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1391,Z6949,Z1391,Z1391⟩,(R Z2851 u63 63),(R Z4364 u124 124)⟩,⟨⟨Z653,(R (R Z5608 u106 106) u107 107),Z653,Z653⟩,⟨(R u65 Z1694 65),Z7341,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3353,(R (R Z4644 u109 109) u124 124)⟩,⟨⟨(R u20 Z972 20),Z5740,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u7 Z1987 7),(R Z7613 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3679,Z5193⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5367,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1223,Z6817,Z1223,Z1223⟩,(R u20 Z2673 20),Z4192⟩,⟨⟨(R u1 Z389 1),(R Z5501 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u76 Z1426 76),Z6999,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u64 Z2898 64),(R Z4464 u124 124)⟩,⟨⟨(R u7 Z719 7),Z5639,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z7472 u80 80),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,Z3425,(R Z4715 u124 124)⟩,⟨⟨(R u20 Z988 20),(R (R Z5786 u106 106) u124 124),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),Z7676,(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,Z3733,(R Z5235 u100 100)⟩⟩,⟨⟨⟨Z194,Z5403,Z194,Z194⟩,⟨(R u121 Z1276 121),(R Z6843 u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2714 u84 84) u124 124),Z4240⟩,⟨⟨(R Z461 u12 12),(R (R Z5530 u100 100) u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7102 u104 104),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u121 Z2962 121),(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5663 u100 100) u106 106) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,Z7515,Z1825,Z1825⟩,Z3530,Z4952⟩,⟨⟨Z1076,(R (R Z5833 u109 109) u124 124),Z1076,Z1076⟩,⟨(R u121 Z2535 121),(R Z7754 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3801,(R Z5271 u106 106)⟩⟩,⟨⟨⟨Z288,(R Z5435 u109 109),Z288,Z288⟩,⟨(R (R Z1339 u94 94) u122 122),Z6889,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u126 (R u118 Z2800 118) 126),Z4304⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5584 u124 124),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1614,(R Z7273 u104 104),Z1614,Z1614⟩,(R u127 (R u111 Z3256 111) 127),(R Z4575 u106 106)⟩,⟨⟨(R Z913 u84 84),(R Z5693 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1922 u109 109),Z7576,(R Z1922 u109 109),(R Z1922 u109 109)⟩,Z3595,(R Z4998 u100 100)⟩,⟨⟨(R u118 Z1121 118),Z6725,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u118 Z2587 118),(R Z7825 u104 104),(R u118 Z2587 118),(R u118 Z2587 118)⟩,Z3841,Z5313⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21129 ok21129)
