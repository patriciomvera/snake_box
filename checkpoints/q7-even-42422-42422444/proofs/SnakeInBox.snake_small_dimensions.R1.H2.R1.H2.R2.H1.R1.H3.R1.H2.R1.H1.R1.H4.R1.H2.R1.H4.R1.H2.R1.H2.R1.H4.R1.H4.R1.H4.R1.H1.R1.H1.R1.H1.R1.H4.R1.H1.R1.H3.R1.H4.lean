import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s29313 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126454038577176) (lf 57349) (lf 57349)) (node (lf 97318390292621) (lf 117661435084876) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510256153) (lf 8191291192222633558024) (lf 6510256153) (lf 6510256153)) (lf 3195139)) (node (node (lf 112161729912964) (lf 14362574934) (lf 112161729912964) (lf 112161729912964)) (node (lf 104466155454634) (lf 8633977046484216512566) (lf 104466155454634) (lf 104466155454634)) (node (lf 15504007331) (lf 7453277323980437848090) (lf 15504007331) (lf 15504007331)) (lf 3408193)) (node (node (lf 1253401) (lf 139650460008488) (lf 1253401) (lf 1253401)) (node (lf 57729796874309) (lf 8634031101774372962380) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820872) (lf 8781695105466144456742) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3342703)) (node (node (lf 15100813465) (lf 1008918478260535372) (lf 15100813465) (lf 15100813465)) (node (lf 62127843418129) (lf 8412724223781565628506) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175145169) (lf 8560289163674697580624) (lf 16175145169) (lf 16175145169)) (lf 1008906378532012043))) (node (node (node (lf 1597587) (lf 9150485864056349065240) (lf 1597587) (lf 1597587)) (node (lf 7449600047) (lf 139652204838996) (lf 7449600047) (lf 7449600047)) (node (lf 1558297154224209946) (lf 7010438369321756573716) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326221)) (node (node (lf 5436219409) (lf 1008922875233304660) (lf 5436219409) (lf 5436219409)) (node (lf 175926021586976) (lf 8855473083357955145782) (lf 175926021586976) (lf 175926021586976)) (node (lf 1892455) (lf 8191147090228696973344) (lf 1892455) (lf 1892455)) (lf 3162443)) (node (node (lf 101715094462601) (lf 1026938369496236072) (lf 101715094462601) (lf 101715094462601)) (node (lf 127556839325832) (lf 9371999943915899535436) (lf 127556839325832) (lf 127556839325832)) (node (lf 1117024664621449416) (lf 8560145030894435418160) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3473785)) (node (node (lf 8338730055520019054755) (lf 1080983768879988826) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107619411) (lf 9150666049822886068324) (lf 6107619411) (lf 6107619411)) (lf 1859763) (lf 1026937269984591883))) (node (node (node (lf 11074117765) (lf 8412679151501408124952) (lf 11074117765) (lf 11074117765)) (node (lf 12550824099) (lf 125359358771296) (lf 12550824099) (lf 12550824099)) (node (lf 69825364451415) (lf 6272586621870053474326) (lf 69825364451415) (lf 69825364451415)) (lf 3326231)) (node (node (lf 1243006692703223812) (lf 117659287601192) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 55531042086981) (lf 7822338331533634011208) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526599) (lf 6494001601647080685604) (lf 131407143526599) (lf 131407143526599)) (lf 3293529)) (node (node (lf 14698127515) (lf 1144042956669141032) (lf 14698127515) (lf 14698127515)) (node (lf 128657491845314) (lf 8634103163766457532500) (lf 128657491845314) (lf 128657491845314)) (node (lf 62129856929895) (lf 130854232637508) (lf 62129856929895) (lf 62129856929895)) (lf 1277963)) (node (node (lf 88859811120685952352403462) (lf 119858981978166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295908500) (lf 828752500516749320) (lf 14295908500) (lf 14295908500)) (lf 16712130775) (lf 1144046255204073483))) (node (node (node (lf 13422895236) (lf 1277992) (lf 13422895236) (lf 13422895236)) (node (lf 7010591510958326464662) (lf 136355146301546) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457250336) (lf 7674701301061115166742) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3309863)) (node (node (lf 1237015) (lf 16107044904) (lf 1237015) (lf 1237015)) (node (lf 127008023044291) (lf 8412724213885960978504) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498665) (lf 7010555472807673069606) (lf 57731273498665) (lf 57731273498665)) (lf 3457381)) (node (node (lf 1319067) (lf 17047060606) (lf 1319067) (lf 1319067)) (node (lf 5436465227) (lf 8412724221582542372950) (lf 5436465227) (lf 5436465227)) (node (lf 1974385) (lf 8191246185913173721150) (lf 1974385) (lf 1974385)) (lf 1523723)) (node (node (lf 57727649128457) (lf 15704997994) (lf 57727649128457) (lf 57727649128457)) (node (lf 1108007568553951382) (lf 891813890416492552) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1720444884563640382) (lf 954857689203769368)))) (node (node (node (node (lf 548869) (lf 139648178307096) (lf 548869) (lf 548869)) (node (lf 96768634470564) (lf 126457528238156) (lf 96768634470564) (lf 96768634470564)) (node (lf 8120967241) (lf 6272586616372495335436) (lf 8120967241) (lf 8120967241)) (lf 3326211)) (node (node (lf 385035) (lf 15436316774) (lf 385035) (lf 385035)) (node (lf 855786745484361882) (lf 7822338321638029361206) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876069) (lf 999900282681540634) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 18143619768329) (lf 1008918473160097832) (lf 18143619768329) (lf 18143619768329)) (node (lf 57729259970569) (lf 8412679180088710447180) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835916005) (lf 936849888971980842) (lf 136904835916005) (lf 136904835916005)) (lf 3457393)) (node (node (lf 2617548835) (lf 981901278542774356) (lf 2617548835) (lf 2617548835)) (node (lf 123709085556937) (lf 9372026973210245202010) (lf 123709085556937) (lf 123709085556937)) (lf 1085498367650955440) (lf 112162668904459))) (node (node (node (lf 872488965) (lf 8855355973274968883224) (lf 872488965) (lf 872488965)) (node (lf 7583703057) (lf 126458199326806) (lf 7583703057) (lf 7583703057)) (node (lf 122610245066907) (lf 8191075026037589147668) (lf 122610245066907) (lf 122610245066907)) (lf 3260687)) (node (node (lf 1812127763) (lf 1117009266290393172) (lf 1812127763) (lf 1812127763)) (node (lf 5033746499) (lf 9372062982216054931510) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 891813892027105312) (lf 61029808136231) (lf 61029808136231)) (lf 3391821)) (node (node (lf 101715631349897) (lf 1035947767908483112) (lf 101715631349897) (lf 101715631349897)) (node (lf 50033081294923) (lf 8412679184486756958292) (lf 50033081294923) (lf 50033081294923)) (node (lf 1630363545429098538) (lf 104465953226814) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3416479)) (node (node (lf 10773348921001831055364) (lf 1117015864433901664) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14295916739) (lf 9150666053121420951658) (lf 14295916739) (lf 14295916739)) (lf 8523817079) (lf 1026940568519524363))) (node (node (node (lf 188423) (lf 9150548914451132366872) (lf 188423) (lf 188423)) (node (lf 34638307581975) (lf 136354475212896) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321435) (lf 8191075027137100775446) (lf 15101321435) (lf 15101321435)) (lf 3277083)) (node (node (lf 117108257235091) (lf 139649520484392) (lf 117108257235091) (lf 117108257235091)) (node (lf 97926681115941660810297348) (lf 7896161336625625464904) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143297191) (lf 828759099465662500) (lf 131407143297191) (lf 131407143297191)) (lf 3440987)) (node (node (lf 12550627475) (lf 1523884) (lf 12550627475) (lf 12550627475)) (node (lf 42336231399437) (lf 8634112170965712289876) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574767) (lf 1071965575314260038) (lf 69826572574767) (lf 69826572574767)) (lf 11543052299)) (node (node (lf 126456052375714) (lf 128655075131446) (lf 126456052375714) (lf 126456052375714)) (node (lf 1761367) (lf 828753600028393480) (lf 1761367) (lf 1761367)) (lf 17114783927) (lf 954848893110747160))) (node (node (node (lf 221195) (lf 125354795368488) (lf 221195) (lf 221195)) (node (lf 9076653869361651826838) (lf 139654620758136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101206689) (lf 828750302701420570) (lf 15101206689) (lf 15101206689)) (lf 3195179)) (node (node (lf 10256777044238889312262) (lf 954863182198259752) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 126458200129735) (lf 9371954905720602493000) (lf 126458200129735) (lf 126458200129735)) (node (lf 66527500754985) (lf 891813892429758502) (lf 66527500754985) (lf 66527500754985)) (lf 3424615)) (node (node (lf 1269911) (lf 1053942379906416694) (lf 1269911) (lf 1269911)) (node (lf 5302214727) (lf 9150593984532266614870) (lf 5302214727) (lf 5302214727)) (node (lf 62129454063665) (lf 936857579513495620) (lf 62129454063665) (lf 62129454063665)) (lf 14362001415)) (node (node (lf 1400875) (lf 112163608428616) (lf 1400875) (lf 1400875)) (node (lf 6510272597) (lf 1071957875511640072) (lf 6510272597) (lf 6510272597)) (lf 17114718431) (lf 1035922482496585752)))) (node (node (node (node (lf 548875) (lf 1008908581313708056) (lf 548875) (lf 548875)) (node (lf 3288719399) (lf 117661971955796) (lf 3288719399) (lf 3288719399)) (node (lf 12691792315561036808216) (lf 828755799320117260) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3211529)) (node (node (lf 2214731789) (lf 17046929534) (lf 2214731789) (lf 2214731789)) (node (lf 12819325111) (lf 8412679167994082541622) (lf 12819325111) (lf 12819325111)) (node (lf 1603336999258325028) (lf 1044919782925172762) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3260741)) (node (node (lf 2214797333) (lf 1008922871206674472) (lf 2214797333) (lf 2214797333)) (node (lf 7047028745) (lf 9150593979034708475980) (lf 7047028745) (lf 7047028745)) (node (lf 136905372803301) (lf 855785096081817648) (lf 136905372803301) (lf 136905372803301)) (lf 3359091)) (node (node (lf 11476967587) (lf 1080980470345105492) (lf 11476967587) (lf 11476967587)) (node (lf 1080987069898653896) (lf 8855473106447699329120) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 811091) (lf 128655343566859))) (node (node (node (lf 1409392645) (lf 8412670144302153367576) (lf 1409392645) (lf 1409392645)) (node (lf 1966257) (lf 139652339056726) (lf 1966257) (lf 1966257)) (node (lf 122060489244826) (lf 891813891221798932) (lf 122060489244826) (lf 122060489244826)) (lf 3227925)) (node (node (lf 12013707411) (lf 1035951070067343456) (lf 12013707411) (lf 12013707411)) (node (lf 14161633475) (lf 1144030866067931220) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118569510) (lf 1071957877122252832) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3178833)) (node (node (lf 828750302635278472) (lf 1144037459110920232) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 120410282221763) (lf 9150548947436481200212) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411962059) (lf 999903583229689918) (lf 131407411962059) (lf 131407411962059)) (lf 3441023)) (node (node (lf 125355869642914) (lf 1080992564973011050) (lf 125355869642914) (lf 125355869642914)) (node (lf 14430134419) (lf 828744803935240200) (lf 14430134419) (lf 14430134419)) (lf 8523800679) (lf 1026943867054456843))) (node (node (node (lf 79790579942186610048679940) (lf 9371927857734559154200) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101717107957927) (lf 131956697071716) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967070935) (lf 855785094336987158) (lf 14967070935) (lf 14967070935)) (lf 3277089)) (node (node (lf 117108257235077) (lf 13690830888) (lf 117108257235077) (lf 117108257235077)) (node (lf 56630687899719) (lf 9150539933640156676168) (lf 56630687899719) (lf 56630687899719)) (node (lf 8781695141208057757862) (lf 999900283352629284) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277151)) (node (node (lf 88521223397517) (lf 14362706006) (lf 88521223397517) (lf 88521223397517)) (node (lf 1495237412451287052) (lf 8855491114249139077204) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203907735787) (lf 999913478834339920) (lf 140203907735787) (lf 140203907735787)) (lf 139646432772107)) (node (node (lf 22542605918217) (lf 13423296584) (lf 22542605918217) (lf 22542605918217)) (node (lf 52232641372183) (lf 828755799051681800) (lf 52232641372183) (lf 52232641372183)) (lf 2039929) (lf 954846689523728408))) (node (node (node (lf 1206973497100812292) (lf 12483657884) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16644513974) (lf 981886985562701878) (lf 16644513974) (lf 16644513974)) (node (lf 7181475939) (lf 828753601236353050) (lf 7181475939) (lf 7181475939)) (lf 3178801)) (node (node (lf 118207768879251) (lf 1026920777309929512) (lf 118207768879251) (lf 118207768879251)) (node (lf 4899528773) (lf 9150620998433449492552) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227497) (lf 1044936279760633894) (lf 62129454227497) (lf 62129454227497)) (lf 3342697)) (node (node (lf 1826967) (lf 954873083708735560) (lf 1826967) (lf 1826967)) (node (lf 7449731143) (lf 9150611998930776129622) (lf 7449731143) (lf 7449731143)) (node (lf 13577312605488242360368) (lf 999913472794427460) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 15435874315)) (node (node (lf 129204227498147) (lf 123158724870216) (lf 129204227498147) (lf 129204227498147)) (node (lf 6510272585) (lf 909801896486141960) (lf 6510272585) (lf 6510272585)) (lf 2089209) (lf 12483493912)))) (node (node (node (node (lf 1204357) (lf 7896107267041817853976) (lf 1204357) (lf 1204357)) (node (lf 4228243499) (lf 126458065109076) (lf 4228243499) (lf 4228243499)) (node (lf 1794139) (lf 909828289194442764) (lf 1794139) (lf 1794139)) (lf 3178765)) (node (node (lf 3288473609) (lf 116560716070996) (lf 3288473609) (lf 3288473609)) (node (lf 139650796044470) (lf 8855446061760190873654) (lf 139650796044470) (lf 139650796044470)) (node (lf 127558718603428) (lf 8781587012478017601562) (lf 127558718603428) (lf 127558718603428)) (lf 3227975)) (node (node (lf 84122774184073) (lf 1080980466318344232) (lf 84122774184073) (lf 84122774184073)) (node (lf 128107132035209) (lf 8855473095452583051340) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117024664621465828) (lf 999900284157935664) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3375481)) (node (node (lf 12013854883) (lf 1008923975818674262) (lf 12013854883) (lf 12013854883)) (node (lf 131956429430984) (lf 9372026976508780085344) (lf 131956429430984) (lf 131956429430984)) (lf 2023651) (lf 981896874993221643))) (node (node (node (lf 9463472261) (lf 9150539907251877609496) (lf 9463472261) (lf 9463472261)) (node (lf 3691405331) (lf 128657491050586) (lf 3691405331) (lf 3691405331)) (node (lf 1826911) (lf 1071957876316946452) (lf 1826911) (lf 1826911)) (lf 3162391)) (node (node (lf 14161207443) (lf 1117018062383415396) (lf 14161207443) (lf 14161207443)) (node (lf 55530505150531) (lf 1080989267377651812) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407277777095) (lf 936836688792551456) (lf 131407277777095) (lf 131407277777095)) (lf 3391829)) (node (node (lf 155037179535370) (lf 1053968763756265512) (lf 155037179535370) (lf 155037179535370)) (node (lf 119860459299010) (lf 8855446078252865290324) (lf 119860459299010) (lf 119860459299010)) (node (lf 130857656139946) (lf 111063023042628) (lf 130857656139946) (lf 130857656139946)) (lf 10200743943)) (node (node (lf 1368103) (lf 109963377180726) (lf 1368103) (lf 1368103)) (node (lf 1744981) (lf 8559982879317617229832) (lf 1744981) (lf 1744981)) (lf 7986798647) (lf 1053967664244621323))) (node (node (node (lf 79791760605869320014209030) (lf 9371954879332323426328) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 135802102669479) (lf 131956831289446) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510338129) (lf 999900282413105174) (lf 6510338129) (lf 6510338129)) (lf 3162407)) (node (node (lf 954848893111279762) (lf 15033172008) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 98531217821735768159698950) (lf 9150548940839411433544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 8781695104366632828964) (lf 1908841) (lf 1908841)) (lf 3514795)) (node (node (lf 87971467575444) (lf 15436447846) (lf 87971467575444) (lf 87971467575444)) (node (lf 114362968260748) (lf 9372062998708729348180) (lf 114362968260748) (lf 114362968260748)) (node (lf 131957436268774) (lf 1071978769453793374) (lf 131957436268774) (lf 131957436268774)) (lf 116559775957003)) (node (node (lf 57727112241161) (lf 14631256154) (lf 57727112241161) (lf 57727112241161)) (node (lf 135804653068487) (lf 7674638242969750470664) (lf 135804653068487) (lf 135804653068487)) (lf 136905708339384) (lf 1116976278524985368))) (node (node (node (lf 112711552835717) (lf 1523868) (lf 112711552835717) (lf 112711552835717)) (node (lf 16644513944) (lf 1080966177365033014) (lf 16644513944) (lf 16644513944)) (node (lf 15369789635) (lf 7305676349792728727578) (lf 15369789635) (lf 15369789635)) (lf 3326257)) (node (node (lf 14429642899) (lf 117660227125288) (lf 14429642899) (lf 14429642899)) (node (lf 44535120453641) (lf 9372062992111659581512) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642313) (lf 8191246172719034187814) (lf 66528037642313) (lf 66528037642313)) (lf 3457387)) (node (node (lf 6509830169) (lf 1035937877001551944) (lf 6509830169) (lf 6509830169)) (node (lf 62128917192783) (lf 9150639020528540401750) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192074417) (lf 8560289158177139441734) (lf 132507192074417) (lf 132507192074417)) (lf 16643981323)) (node (node (lf 128654404575394) (lf 131954818023496) (lf 128654404575394) (lf 128654404575394)) (node (lf 5839069209) (lf 7674737322161552801800) (lf 5839069209) (lf 5839069209)) (lf 2040033) (lf 117657945423896))))) (node (node (node (node (node (lf 90117) (lf 128653061865496) (lf 90117) (lf 90117)) (node (lf 95119232770189) (lf 119860458373196) (lf 95119232770189) (lf 95119232770189)) (node (lf 8120868937) (lf 8560226073697495678984) (lf 8120868937) (lf 8120868937)) (lf 3227907)) (node (node (lf 139275) (lf 14631010394) (lf 139275) (lf 139275)) (node (lf 104466155454618) (lf 8855337975369133785142) (lf 104466155454618) (lf 104466155454618)) (node (lf 15772442819) (lf 7674638252865355120666) (lf 15772442819) (lf 15772442819)) (lf 3440961)) (node (node (lf 18143619768341) (lf 1026930672914726952) (lf 18143619768341) (lf 18143619768341)) (node (lf 44535120437257) (lf 8855392030659290234956) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807456308923179341512744) (lf 828759099868315690) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375473)) (node (node (lf 123705863938201) (lf 1053954474534322252) (lf 123705863938201) (lf 123705863938201)) (node (lf 62128917192777) (lf 8855446081551400173658) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175145137) (lf 8781650092559614853200) (lf 16175145137) (lf 16175145137)) (lf 1053942375476805643))) (node (node (node (lf 1597603) (lf 9371846792941266337816) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 119861129461846) (lf 1450033) (lf 1450033)) (node (lf 1558295504352788506) (lf 8559964871516177481748) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162383)) (node (node (lf 1204243) (lf 1026937273742819412) (lf 1204243) (lf 1204243)) (node (lf 1597507) (lf 9371981917422762115126) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 8560081971703559094304) (lf 61029942616135) (lf 61029942616135)) (lf 3195211)) (node (node (lf 88520954912905) (lf 1035945568885194792) (lf 88520954912905) (lf 88520954912905)) (node (lf 1044949476249747592) (lf 9150666036628746534988) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1925227) (lf 936845484885573680) (lf 1925227) (lf 1925227)) (lf 3539321)) (node (node (lf 1351717) (lf 1026943871886327904) (lf 1351717) (lf 1351717)) (node (lf 6107586579) (lf 9150639029324633423974) (lf 6107586579) (lf 6107586579)) (lf 1728691) (lf 1144030862041055239))) (node (node (node (lf 11074183301) (lf 8486466127796380549144) (lf 11074183301) (lf 11074183301)) (node (lf 12550824083) (lf 126458870415456) (lf 12550824083) (lf 12550824083)) (node (lf 12913153249393756520526) (lf 828747003898052630) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3162395)) (node (node (lf 10182981044251920580612) (lf 119858310889512) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 55530505150469) (lf 7896125307828606435400) (lf 55530505150469) (lf 55530505150469)) (node (lf 131407143526567) (lf 828753601907441700) (lf 131407143526567) (lf 131407143526567)) (lf 3342681)) (node (node (lf 102814874558611) (lf 1117024657037197352) (lf 102814874558611) (lf 102814874558611)) (node (lf 1679437) (lf 8855464092651374805076) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 936857586492899398) (lf 69826572574827) (lf 69826572574827)) (lf 116558702215179)) (node (node (lf 127005875298467) (lf 123157516910646) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295908500) (lf 8560027915313891016712) (lf 14295908500) (lf 14295908500)) (lf 16712130743) (lf 85772107841560))) (node (node (node (lf 109961364447364) (lf 116558702215208) (lf 109961364447364) (lf 109961364447364)) (node (lf 9076653869361651925158) (lf 139653681234026) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321425) (lf 8191210135125922136086) (lf 15101321425) (lf 15101321425)) (lf 3326247)) (node (node (lf 47832447000599) (lf 16643981352) (lf 47832447000599) (lf 47832447000599)) (node (lf 117661167575234) (lf 8486511190180933402696) (lf 117661167575234) (lf 117661167575234)) (node (lf 66528037642343) (lf 8560081975002093977638) (lf 66528037642343) (lf 66528037642343)) (lf 3506533)) (node (node (lf 1319063) (lf 900819992575541302) (lf 1319063) (lf 1319063)) (node (lf 5436465223) (lf 8486511197877514797142) (lf 5436465223) (lf 5436465223)) (node (lf 62129856913489) (lf 8191291221909447508030) (lf 62129856913489) (lf 62129856913489)) (lf 13690830859)) (node (node (lf 10920940892388331929636) (lf 16107651184) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1108003719927611542) (lf 936849886690279432) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1720444884563509310) (lf 963864888458526744)))) (node (node (node (node (lf 155655) (lf 837769596450029592) (lf 155655) (lf 155655)) (node (lf 96768634470540) (lf 131955086458956) (lf 96768634470540) (lf 96768634470540)) (node (lf 6510157849) (lf 7453178237092054122508) (lf 6510157849) (lf 6510157849)) (lf 3350935)) (node (node (lf 647179) (lf 15704752234) (lf 647179) (lf 647179)) (node (lf 1564735) (lf 9150503894947532996662) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 1044936278955327514) (lf 57731139018789) (lf 57731139018789)) (lf 3178821)) (node (node (lf 2214797335) (lf 1053954470104891432) (lf 2214797335) (lf 2214797335)) (node (lf 7047094345) (lf 8855401037858544992332) (lf 7047094345) (lf 7047094345)) (node (lf 128108608659657) (lf 1044936280029069354) (lf 128108608659657) (lf 128108608659657)) (lf 3482023)) (node (node (lf 2885984291) (lf 1008922876307046484) (lf 2885984291) (lf 2885984291)) (node (lf 132505178579145) (lf 9372063002007264231514) (lf 132505178579145) (lf 132505178579145)) (lf 974947) (lf 116560715481099))) (node (node (node (lf 1409359877) (lf 9371864807339775852568) (lf 1409359877) (lf 1409359877)) (node (lf 11216124826914795094032) (lf 128657222615126) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610245001371) (lf 828753600833699860) (lf 122610245001371) (lf 122610245001371)) (lf 3326223)) (node (node (lf 3422773267) (lf 1144030864054665300) (lf 3422773267) (lf 3422773267)) (node (lf 13624729795) (lf 954875283671515212) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 936849888300892192) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440973)) (node (node (lf 720660063086346376) (lf 1026943867054456872) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 58829979623499) (lf 8486466160781729382484) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545428901930) (lf 891817192172601406) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3359103)) (node (node (lf 125905692565667) (lf 1144039661221429348) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295916691) (lf 9372063010803357253738) (lf 14295916691) (lf 14295916691)) (lf 8121147495) (lf 1053962166686400523))) (node (node (node (lf 319495) (lf 9371909843336049639448) (lf 319495) (lf 319495)) (node (lf 11437260579116744491030) (lf 139653010145376) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 140202833862871) (lf 828753600967917590) (lf 140202833862871) (lf 140202833862871)) (lf 3178785)) (node (node (lf 117108525670547) (lf 12214255656) (lf 117108525670547) (lf 117108525670547)) (node (lf 97926681115943859833552900) (lf 8265096218100487585864) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 135805189808295) (lf 8560081973902582349860) (lf 135805189808295) (lf 135805189808295)) (lf 3473755)) (node (node (lf 14698373275) (lf 13423181896) (lf 14698373275) (lf 14698373275)) (node (lf 44535388872717) (lf 8855473099850629562452) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324327) (lf 936859785516154954) (lf 69826438324327) (lf 69826438324327)) (lf 100059182333963)) (node (node (lf 15436529831) (lf 131953610063926) (lf 15436529831) (lf 15436529831)) (node (lf 6376054855) (lf 7010510420318724866056) (lf 6376054855) (lf 6376054855)) (lf 16577781975) (lf 1008892088639291416))) (node (node (node (lf 352267) (lf 126454307012648) (lf 352267) (lf 352267)) (node (lf 9076653868811560468630) (lf 918836590779400246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709957996704) (lf 7674566195271317061658) (lf 123709957996704) (lf 123709957996704)) (lf 3244331)) (node (node (lf 10256777044238822162438) (lf 963870381587218472) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 126458200121538) (lf 8486529204579442917448) (lf 126458200121538) (lf 126458200121538)) (node (lf 57731273269289) (lf 909828290939273254) (lf 57731273269289) (lf 57731273269289)) (lf 3457383)) (node (node (lf 1564827) (lf 109963646435400) (lf 1564827) (lf 1564827)) (node (lf 6375989323) (lf 9371954913417183887446) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792662138960) (lf 1044943972181000260) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 14362001419)) (node (node (lf 1342097980609806346) (lf 116561655005256) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 5839167561) (lf 7674701293364533772296) (lf 5839167561) (lf 5839167561)) (lf 17114587327) (lf 1116987275789402136)))) (node (node (node (node (lf 286739) (lf 1144016570135068696) (lf 286739) (lf 286739)) (node (lf 4228259887) (lf 119860995244116) (lf 4228259887) (lf 4228259887)) (node (lf 12691900401952093700120) (lf 7453250294686092181516) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 3227913)) (node (node (lf 3288473613) (lf 954863187030343734) (lf 3288473613) (lf 3288473613)) (node (lf 140200551866551) (lf 8634040096878999814198) (lf 140200551866551) (lf 140200551866551)) (node (lf 1603338648727093284) (lf 7674755346455666966554) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3342661)) (node (node (lf 1677893641) (lf 1026937269984591912) (lf 1677893641) (lf 1677893641)) (node (lf 128107132035271) (lf 8486529206778466173004) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789388489) (lf 101166881472560) (lf 132506789388489) (lf 132506789388489)) (lf 3391859)) (node (node (lf 12013838499) (lf 1117009267364134996) (lf 12013838499) (lf 12013838499)) (node (lf 123159329734856) (lf 9150621011627589025888) (lf 123159329734856) (lf 123159329734856)) (lf 811059) (lf 131953878499339))) (node (node (node (lf 4630618117) (lf 8486457120597125791768) (lf 4630618117) (lf 4630618117)) (node (lf 16107577516) (lf 123159932829786) (lf 16107577516) (lf 16107577516)) (node (lf 122060489179290) (lf 936849887495585812) (lf 122060489179290) (lf 122060489179290)) (lf 3277077)) (node (node (lf 14161191059) (lf 1117015863360159840) (lf 14161191059) (lf 14161191059)) (node (lf 15235375299) (lf 1144031965579558998) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643271) (lf 7674701306558673305632) (lf 128108608643271) (lf 128108608643271)) (lf 3211601)) (node (node (lf 828750302635262088) (lf 1035953265466703912) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 129206375243971) (lf 9371909876321398472788) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411765419) (lf 1044939579503476798) (lf 131407411765419) (lf 131407411765419)) (lf 3473791)) (node (node (lf 1026915284114751620) (lf 1117021361992040554) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698569923) (lf 7010438362724686807048) (lf 14698569923) (lf 14698569923)) (lf 8523800663) (lf 1053965465221333003))) (node (node (node (lf 79791760533807327459983364) (lf 8412724187497681911832) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101717107957911) (lf 136354743648356) (lf 101717107957911) (lf 101717107957911)) (node (lf 17114587351) (lf 891813891356016662) (lf 17114587351) (lf 17114587351)) (lf 3326241)) (node (node (lf 117108525670533) (lf 14227767336) (lf 117108525670533) (lf 117108525670533)) (node (lf 98530627489893313900199942) (lf 9371900862525073948744) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076843046387410583718) (lf 1044936279626416164) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3318163)) (node (node (lf 86322065875085) (lf 14631141466) (lf 86322065875085) (lf 86322065875085)) (node (lf 1495239061920055308) (lf 9371999948313946046548) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 140203907735783) (lf 1044949475108126800) (lf 140203907735783) (lf 140203907735783)) (lf 1409035)) (node (node (lf 57727112241189) (lf 13691732044) (lf 57727112241189) (lf 57727112241189)) (node (lf 122609976631495) (lf 828759097586614280) (lf 122609976631495) (lf 122609976631495)) (lf 206716307161192) (lf 1008889885857480728))) (node (node (node (lf 9887797105876965343236) (lf 109962706780232) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 136351858475160) (lf 1008908583326974006) (lf 136351858475160) (lf 136351858475160)) (node (lf 7181492323) (lf 7453232287984164061210) (lf 7181492323) (lf 7181492323)) (lf 3211569)) (node (node (lf 12282175639) (lf 1035927976698888232) (lf 12282175639) (lf 12282175639)) (node (lf 57729259987013) (lf 9150639012831959007304) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 1071957877524906022) (lf 66527500738633) (lf 66527500738633)) (lf 3359083)) (node (node (lf 1827007) (lf 963880282963492936) (lf 1827007) (lf 1827007)) (node (lf 7449862223) (lf 9371972927815693402198) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792259289136) (lf 1044949469739221060) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 15704342539)) (node (node (lf 129205167038635) (lf 125357748158536) (lf 129205167038635) (lf 129205167038635)) (node (lf 8120967255) (lf 936823494653018120) (lf 8120967255) (lf 8120967255)) (lf 2089201) (lf 109961363914776)))) (node (node (node (node (lf 1335429) (lf 8265042148516679974936) (lf 1335429) (lf 1335429)) (node (lf 7449468971) (lf 128657088397396) (lf 7449468971) (lf 7449468971)) (node (lf 52232909840411) (lf 936849886958714892) (lf 52232909840411) (lf 52232909840411)) (lf 3195149)) (node (node (lf 5435957257) (lf 125356809093220) (lf 5435957257) (lf 5435957257)) (node (lf 516145) (lf 8486529194683838267446) (lf 516145) (lf 516145)) (node (lf 127558718603428) (lf 828753601639006240) (lf 127558718603428) (lf 127558718603428)) (lf 3260743)) (node (node (lf 101715094462613) (lf 1117009263874179112) (lf 101715094462613) (lf 101715094462613)) (node (lf 127557309112518) (lf 9150621000632472748108) (lf 127557309112518) (lf 127557309112518)) (node (lf 1080992019110461640) (lf 1044936280431722544) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3408249)) (node (node (lf 15235080355) (lf 1080981569856733270) (lf 15235080355) (lf 15235080355)) (node (lf 1728595) (lf 9372063005305799114848) (lf 1728595) (lf 1728595)) (lf 2023635) (lf 1053954470104891403))) (node (node (node (lf 10000343173) (lf 9371900836136794882072) (lf 10000343173) (lf 10000343173)) (node (lf 12550856883) (lf 131956025983066) (lf 12550856883) (lf 12550856883)) (node (lf 53332690034775) (lf 7674701299961603538964) (lf 53332690034775) (lf 53332690034775)) (lf 3211543)) (node (node (lf 14161240211) (lf 1144039660147687524) (lf 14161240211) (lf 14161240211)) (node (lf 46734412161093) (lf 1144039662160953444) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777063) (lf 999887084515262496) (lf 131407277777063) (lf 131407277777063)) (lf 3490133)) (node (node (lf 1270064574753816586) (lf 1080990361923141672) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 128656552321218) (lf 9150593983432754987092) (lf 128656552321218) (lf 128656552321218)) (node (lf 130857655943338) (lf 114361557975108) (lf 130857655943338) (lf 130857655943338)) (lf 1026904284635267083)) (node (node (lf 56628540153895) (lf 112162400469046) (lf 56628540153895) (lf 56628540153895)) (node (lf 5704818709) (lf 828750301493461000) (lf 5704818709) (lf 5704818709)) (lf 7986667575) (lf 1080989262411497483))) (node (node (node (lf 110511187370117) (lf 8486529178191163850776) (lf 110511187370117) (lf 110511187370117)) (node (lf 105015642841255) (lf 136354877866086) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510338081) (lf 1044936278686892054) (lf 6510338081) (lf 6510338081)) (lf 3211559)) (node (node (lf 954846693886673028) (lf 15301640232) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 118210990497987) (lf 9371909869724328706120) (lf 118210990497987) (lf 118210990497987)) (node (lf 62129454243941) (lf 828755801064947750) (lf 62129454243941) (lf 62129454243941)) (lf 3375461)) (node (node (lf 87971467575436) (lf 15704883306) (lf 87971467575436) (lf 87971467575436)) (node (lf 114362968260748) (lf 8412697199984778100822) (lf 114362968260748) (lf 114362968260748)) (node (lf 139654084813034) (lf 1071984267011932264) (lf 139654084813034) (lf 139654084813034)) (lf 125355869110283)) (node (node (lf 26940786647049) (lf 15033909344) (lf 26940786647049) (lf 26940786647049)) (node (lf 122609976533143) (lf 8560081958509419560968) (lf 122609976533143) (lf 122609976533143)) (lf 2089087) (lf 11543969816))) (node (node (node (lf 112711552966797) (lf 13423050824) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015911276699) (lf 1116994974384062518) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369789603) (lf 7453250302382673575962) (lf 15369789603) (lf 15369789603)) (lf 3408183)) (node (node (lf 118209782145171) (lf 119859250413608) (lf 118209782145171) (lf 118209782145171)) (node (lf 7047028807) (lf 8043735291414593568844) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642281) (lf 8191291208715307974694) (lf 66528037642281) (lf 66528037642281)) (lf 3506539)) (node (node (lf 1297089471455625232) (lf 1117002670294368328) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 53331750395977) (lf 9150666042126304673878) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194321) (lf 8781650087062056714310) (lf 16175194321) (lf 16175194321)) (lf 17046683659)) (node (node (lf 128655344107691) (lf 136352864600136) (lf 128655344107691) (lf 128655344107691)) (node (lf 8120885273) (lf 8560181037701221892104) (lf 8120885273) (lf 8120885273)) (lf 1974497) (lf 119856968712216))))) (node (node (node (node (node (lf 155653) (lf 131951596797976) (lf 155653) (lf 155653)) (node (lf 97318390243469) (lf 123158993305676) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704851481) (lf 8560289124092278980616) (lf 5704851481) (lf 5704851481)) (lf 3260675)) (node (node (lf 385041) (lf 15033663584) (lf 385041) (lf 385041)) (node (lf 104466155389082) (lf 9150485880549023481910) (lf 104466155389082) (lf 104466155389082)) (node (lf 15772442787) (lf 101165405077530) (lf 15772442787) (lf 15772442787)) (lf 3473729)) (node (node (lf 13745439023113) (lf 1035937872303685672) (lf 13745439023113) (lf 13745439023113)) (node (lf 7047028805) (lf 9150539935839179931724) (lf 7047028805) (lf 7047028805)) (node (lf 108807751488355205353373736) (lf 855785095679164458) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3408241)) (node (node (lf 123156108116120) (lf 1080976072298594380) (lf 123156108116120) (lf 123156108116120)) (node (lf 101553310987325458780586000) (lf 9150593986731289870426) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132506789224625) (lf 8781695136252470034526) (lf 132506789224625) (lf 132506789224625)) (lf 1080963973643681803))) (node (node (node (lf 106663500726404) (lf 7896125281440327368728) (lf 106663500726404) (lf 106663500726404)) (node (lf 3288719401) (lf 123159664394326) (lf 3288719401) (lf 3288719401)) (node (lf 12765570287405265141786) (lf 828750302298767380) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211535)) (node (node (lf 1543675923) (lf 1035944472997576788) (lf 1543675923) (lf 1543675923)) (node (lf 4765294659) (lf 9371999931821271629878) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 855785095008075808) (lf 61029942616103) (lf 61029942616103)) (lf 3293515)) (node (node (lf 101715631349909) (lf 1117010363385823272) (lf 101715631349909) (lf 101715631349909)) (node (lf 127557309112456) (lf 9372026965513663807564) (lf 127557309112456) (lf 127557309112456)) (node (lf 61030076604459) (lf 8191291214212866113584) (lf 61030076604459) (lf 61030076604459)) (lf 3187075)) (node (node (lf 55528088969251) (lf 1035951071141085280) (lf 55528088969251) (lf 55528088969251)) (node (lf 14430150867) (lf 9150666050922397696102) (lf 14430150867) (lf 14430150867)) (lf 135255098540210) (lf 1144030862041055243))) (node (node (node (lf 738671712145571973) (lf 8634040080386325397528) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 837769598262853778) (lf 128657893703776) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12913288357932668993614) (lf 828750302432985110) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3195163)) (node (node (lf 10182981044251920580612) (lf 123156845821992) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 97926090784102505085681668) (lf 8265060189303468556360) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 127008828350631) (lf 8560036937906308562980) (lf 127008828350631) (lf 127008828350631)) (lf 3359067)) (node (node (lf 120407060603027) (lf 1144046255204073512) (lf 120407060603027) (lf 120407060603027)) (node (lf 44535388921925) (lf 9150611997831264501844) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574823) (lf 999907981276201030) (lf 69826572574823) (lf 69826572574823)) (lf 125354795368459)) (node (node (lf 12215181474) (lf 125356540198966) (lf 12215181474) (lf 12215181474)) (node (lf 14295908500) (lf 8781388844198808289288) (lf 14295908500) (lf 14295908500)) (lf 17114783975) (lf 94568470216728))) (node (node (node (lf 13423018121) (lf 117658213859368) (lf 13423018121) (lf 13423018121)) (node (lf 9076653869361651925142) (lf 136355548954736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025113761) (lf 8191291199919214952470) (lf 123710025113761) (lf 123710025113761)) (lf 3457321)) (node (node (lf 10256632912558071889926) (lf 17046683688) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 126457260597442) (lf 8634085142770878251080) (lf 126457260597442) (lf 126457260597442)) (node (lf 62129454243881) (lf 855785095410728998) (lf 62129454243881) (lf 62129454243881)) (lf 3359079)) (node (node (lf 1564833) (lf 981884785868357686) (lf 1564833) (lf 1564833)) (node (lf 6376005711) (lf 8634085150467459645526) (lf 6376005711) (lf 6376005711)) (node (lf 62129856913457) (lf 8560226103384309628990) (lf 62129856913457) (lf 62129856913457)) (lf 14227767303)) (node (node (lf 10920940892388331929608) (lf 16644522104) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1108007568553853078) (lf 999900281473581064) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1720444884026638398) (lf 1008900884732313624)))) (node (node (node (node (lf 155659) (lf 8412535036313332006936) (lf 155659) (lf 155659)) (node (lf 95119165653132) (lf 136353133035596) (lf 95119165653132) (lf 95119165653132)) (node (lf 8120967193) (lf 828750301761896460) (lf 8120967193) (lf 8120967193)) (lf 3482023)) (node (node (lf 9961593105863934033926) (lf 16107405424) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 8523341879) (lf 9371900852629469298742) (lf 8523341879) (lf 8523341879)) (node (lf 1603338648727339076) (lf 7674701303260138422298) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3195205)) (node (node (lf 1677910025) (lf 1117004865827602472) (lf 1677910025) (lf 1677910025)) (node (lf 5436416009) (lf 8486511192379956658252) (lf 5436416009) (lf 5436416009)) (node (lf 132506789404873) (lf 8560199070791429079082) (lf 132506789404873) (lf 132506789404873)) (lf 3506545)) (node (node (lf 2886000675) (lf 1026937274816561236) (lf 2886000675) (lf 2886000675)) (node (lf 132506252353741) (lf 8486529217773582450784) (lf 132506252353741) (lf 132506252353741)) (lf 974931) (lf 119859250413579))) (node (node (node (lf 2483101701) (lf 7896161310237346398232) (lf 2483101701) (lf 2483101701)) (node (lf 1450156) (lf 131955757547606) (lf 1450156) (lf 1450156)) (node (lf 120410684874907) (lf 828755799856988180) (lf 120410684874907) (lf 120410684874907)) (lf 3178773)) (node (node (lf 10134659219) (lf 1008923974744932438) (lf 10134659219) (lf 10134659219)) (node (lf 14161600707) (lf 981896881435787340) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 999900283084193824) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457357)) (node (node (lf 828750302635278484) (lf 1035951066443415592) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 99739700883462732043010058) (lf 8634040113371674230868) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630361895557480490) (lf 909831590682116158) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3383707)) (node (node (lf 125905692565637) (lf 1053968768185483366) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698602707) (lf 9372063014101892137072) (lf 14698602707) (lf 14698602707)) (lf 8121147479) (lf 1080983764853276683))) (node (node (node (lf 581639) (lf 8265123213309972791320) (lf 581639) (lf 581639)) (node (lf 11437512784544503578662) (lf 126459138850916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321431) (lf 7453250300183650320406) (lf 15101321431) (lf 15101321431)) (lf 3211553)) (node (node (lf 86321931657349) (lf 1523752) (lf 86321931657349) (lf 86321931657349)) (node (lf 97926681115943860034904068) (lf 8412670170690432434248) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870068535266394310) (lf 855785095276511268) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490139)) (node (node (lf 120409073868947) (lf 13691617356) (lf 120409073868947) (lf 120409073868947)) (node (lf 1495239061920104516) (lf 9150621005030519259220) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 110620845065368920025317422) (lf 1044946176573243466) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 123151745089547)) (node (node (lf 126456052375714) (lf 136351656640566) (lf 126456052375714) (lf 126456052375714)) (node (lf 6376054807) (lf 8560036922513145774088) (lf 6376054807) (lf 6376054807)) (lf 16577781943) (lf 1116978479696379928))) (node (node (node (lf 614411) (lf 139648446742568) (lf 614411) (lf 614411)) (node (lf 136901614297241) (lf 954865387798429750) (lf 136901614297241) (lf 136901614297241)) (node (lf 1859683) (lf 7453223280784909303834) (lf 1859683) (lf 1859683)) (lf 3309867)) (node (node (lf 10268893331) (lf 981884780365135912) (lf 10268893331) (lf 10268893331)) (node (lf 1646665) (lf 8855464086054305038408) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 936849888703545382) (lf 66528037642341) (lf 66528037642341)) (lf 3228009)) (node (node (lf 1826971) (lf 119859251085402) (lf 1826971) (lf 1826971)) (node (lf 7449731147) (lf 8486529212276024311894) (lf 7449731147) (lf 7449731147)) (node (lf 1657386792662138928) (lf 936859778536783940) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 14630469643)) (node (node (lf 10994736874783047434250) (lf 117661166649416) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8120885333) (lf 8560145008904202862600) (lf 8120885333) (lf 8120885333)) (lf 140204310388927) (lf 1144008873553674264)))) (node (node (node (node (lf 548883) (lf 7527172385566955733016) (lf 548883) (lf 548883)) (node (lf 7449485359) (lf 123159530176596) (lf 7449485359) (lf 7449485359)) (node (lf 12691900407449786056728) (lf 855785093665898508) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 3260681)) (node (node (lf 5435957261) (lf 1008906382558887990) (lf 5435957261) (lf 5435957261)) (node (lf 17114325179) (lf 9150548930943806783542) (lf 17114325179) (lf 17114325179)) (node (lf 128108474425509) (lf 8191291202118238208026) (lf 128108474425509) (lf 128108474425509)) (lf 3162439)) (node (node (lf 2214797321) (lf 1035944469373550632) (lf 2214797321) (lf 2214797321)) (node (lf 114912455614601) (lf 8855464088253328293964) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899593) (lf 891813893100847152) (lf 136904835899593) (lf 136904835899593)) (lf 3424627)) (node (node (lf 15235063971) (lf 1144030865128407124) (lf 15235063971) (lf 15235063971)) (node (lf 131955422757064) (lf 9371981940512506298464) (lf 131955422757064) (lf 131955422757064)) (lf 679987) (lf 954873077803057159))) (node (node (node (lf 4630683653) (lf 8634031073187070640152) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 125358956118106) (lf 1466419) (lf 1466419)) (node (lf 120410617757850) (lf 999900282278887444) (lf 120410617757850) (lf 120410617757850)) (lf 3293461)) (node (node (lf 10403111059) (lf 1035953269090599012) (lf 10403111059) (lf 10403111059)) (node (lf 1017928978064261315) (lf 1026943872825852000) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 128108608643239) (lf 8191210140623480274976) (lf 128108608643239) (lf 128108608643239)) (lf 3244369)) (node (node (lf 1269787) (lf 1080989262411497512) (lf 1269787) (lf 1269787)) (node (lf 129207314784459) (lf 8412724220483030745172) (lf 129207314784459) (lf 129207314784459)) (node (lf 129207851638955) (lf 1071961177267748926) (lf 129207851638955) (lf 129207851638955)) (lf 3506559)) (node (node (lf 125355399856260) (lf 1144046258291196016) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698569875) (lf 693629113969360904) (lf 14698569875) (lf 14698569875)) (lf 8523800631) (lf 1080987063388209163))) (node (node (node (lf 79791760605864921497911300) (lf 8486511163792654336024) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105015777091751) (lf 139653278580836) (lf 105015777091751) (lf 105015777091751)) (node (lf 1144037465621479638) (lf 909828289865531414) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3178789)) (node (node (lf 702645114753925252) (lf 14362001448) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 98531217785703672605851654) (lf 8043744296414825070664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 1071957877390688292) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342687)) (node (node (lf 88521223348365) (lf 15033794656) (lf 88521223348365) (lf 88521223348365)) (node (lf 114912724082829) (lf 9150666041026793046100) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485287) (lf 1071971072872398928) (lf 140203773485287) (lf 140203773485287)) (lf 100067101294603)) (node (node (lf 26940786663433) (lf 14228602964) (lf 26940786663433) (lf 26940786663433)) (node (lf 122609976631447) (lf 7010555456314998652936) (lf 122609976631447) (lf 122609976631447)) (lf 16712130793) (lf 1026904284635398168))) (node (node (node (lf 95118293049477) (lf 136350985846904) (lf 95118293049477) (lf 95118293049477)) (node (lf 136351858475160) (lf 1026922981836488758) (lf 136351858475160) (lf 136351858475160)) (node (lf 15504023779) (lf 828755800259641370) (lf 15504023779) (lf 15504023779)) (lf 3244337)) (node (node (lf 14429659287) (lf 112162668904488) (lf 14429659287) (lf 14429659287)) (node (lf 40136939708425) (lf 9150666034429723279432) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738601) (lf 7674701309857208188966) (lf 66527500738601) (lf 66527500738601)) (lf 3391851)) (node (node (lf 999903581619568790) (lf 981894681473007688) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1712209) (lf 9150621006130030886998) (lf 1712209) (lf 1712209)) (node (lf 16175194345) (lf 1044957166320730180) (lf 16175194345) (lf 16175194345)) (lf 16107044875)) (node (node (lf 129205167022243) (lf 126457259802696) (lf 129205167022243) (lf 129205167022243)) (node (lf 6510272537) (lf 999873890375729160) (lf 6510272537) (lf 6510272537)) (lf 2089185) (lf 112160387203096)))) (node (node (node (node (lf 1597573) (lf 8412616101106624823320) (lf 1597573) (lf 1597573)) (node (lf 4228243495) (lf 131955623329876) (lf 4228243495) (lf 4228243495)) (node (lf 1558297154224275530) (lf 1044936278015803404) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244301)) (node (node (lf 3288604689) (lf 136351925371000) (lf 3288604689) (lf 3288604689)) (node (lf 4228259873) (lf 8855464076158700388406) (lf 4228259873) (lf 4228259873)) (node (lf 15369781412) (lf 828755800662294560) (lf 15369781412) (lf 15369781412)) (lf 3293511)) (node (node (lf 88520954929289) (lf 1144030862041055272) (lf 88520954929289) (lf 88520954929289)) (node (lf 114362699792520) (lf 9371981929517390020684) (lf 114362699792520) (lf 114362699792520)) (node (lf 1117020816129425608) (lf 1071957878195994672) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424633)) (node (node (lf 12013887651) (lf 1117010366875762774) (lf 12013887651) (lf 12013887651)) (node (lf 5839167571) (lf 8855473108646722584676) (lf 5839167571) (lf 5839167571)) (lf 2023603) (lf 1080976068271767563))) (node (node (node (lf 11074084997) (lf 8043744270026546003992) (lf 11074084997) (lf 11074084997)) (node (lf 12282388643) (lf 136354072559706) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701915) (lf 8191291198819703324692) (lf 69825498701915) (lf 69825498701915)) (lf 3227927)) (node (node (lf 7748434236364146507923) (lf 1409064) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 55530505183301) (lf 1144040761672581222) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805324288199) (lf 8560226086891635212320) (lf 135805324288199) (lf 135805324288199)) (lf 3178841)) (node (node (lf 10537361555) (lf 1117019159478976552) (lf 10537361555) (lf 10537361555)) (node (lf 128657491853515) (lf 9371954912317672259668) (lf 128657491853515) (lf 128657491853515)) (node (lf 129207784521898) (lf 122058139484228) (lf 129207784521898) (lf 129207784521898)) (lf 1143997876691730443)) (node (node (lf 88858040197222780681601030) (lf 116560447045686) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1531270608053633044) (lf 6125057697579801018376) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 17114800375) (lf 1144039658134208523))) (node (node (node (lf 10201669764) (lf 9371972893730832941080) (lf 10201669764) (lf 10201669764)) (node (lf 100617327796375) (lf 139653412798566) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332689952801) (lf 1071957876451164182) (lf 53332689952801) (lf 53332689952801)) (lf 3227943)) (node (node (lf 954848892909928580) (lf 15435874344) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 127007083520195) (lf 8265123239698251857992) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500755045) (lf 7453250308979743342630) (lf 66527500755045) (lf 66527500755045)) (lf 3391845)) (node (node (lf 86321998758028) (lf 16107536496) (lf 86321998758028) (lf 86321998758028)) (node (lf 13758972044) (lf 8855419057754612645974) (lf 13758972044) (lf 13758972044)) (node (lf 139654084813030) (lf 909831583300091966) (lf 139654084813030) (lf 139654084813030)) (lf 128654404042763)) (node (node (lf 57727649128485) (lf 15302344804) (lf 57727649128485) (lf 57727649128485)) (node (lf 1108007568553951430) (lf 855785093397463048) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 69826438225983) (lf 102266125352984))) (node (node (node (lf 94568470126724) (lf 13691486284) (lf 94568470126724) (lf 94568470126724)) (node (lf 105015911211163) (lf 8412616117599299239990) (lf 105015911211163) (lf 105015911211163)) (node (lf 15772475619) (lf 7674611231267590848538) (lf 15772475619) (lf 15772475619)) (lf 3424567)) (node (node (lf 14429905047) (lf 125356808634408) (lf 14429905047) (lf 14429905047)) (node (lf 4899528713) (lf 8412670172889455689804) (lf 4899528713) (lf 4899528713)) (node (lf 62129453998121) (lf 8560289140584953397286) (lf 62129453998121) (lf 62129453998121)) (lf 3244399)) (node (node (lf 10805813401) (lf 1144024268058640456) (lf 10805813401) (lf 10805813401)) (node (lf 62127843418185) (lf 9372026971011221946454) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194289) (lf 8560226109981379395658) (lf 16175194289) (lf 16175194289)) (lf 918834384642424843)) (node (node (lf 128655344099490) (lf 139651399532616) (lf 128655344099490) (lf 128655344099490)) (node (lf 6510256201) (lf 7674755336560062316552) (lf 6510256201) (lf 6510256201)) (lf 139654621692128) (lf 123155503644696))))) (node (node (node (node (node (lf 286725) (lf 136349643374616) (lf 286725) (lf 286725)) (node (lf 792728653582860428) (lf 125358016593996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8120868889) (lf 8781695088973470040072) (lf 8120868889) (lf 8120868889)) (lf 3318163)) (node (node (lf 647185) (lf 15302099044) (lf 647185) (lf 647185)) (node (lf 102816283967642) (lf 9371846809433940754486) (lf 102816283967642) (lf 102816283967642)) (node (lf 8634112179769926238370) (lf 936849887898239002) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3522881)) (node (node (lf 1677910037) (lf 1117002666804314152) (lf 1677910037) (lf 1677910037)) (node (lf 4899512329) (lf 9371900864724097204300) (lf 4899512329) (lf 4899512329)) (node (lf 132506789404901) (lf 101166478819370) (lf 132506789404901) (lf 132506789404901)) (lf 3441009)) (node (node (lf 1335331) (lf 963886880033259604) (lf 1335331) (lf 1335331)) (node (lf 101553901283135817486237712) (lf 9371972930014716657754) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16174948529) (lf 1144014369366392843))) (node (node (node (lf 1089541) (lf 8265060162915189489688) (lf 1089541) (lf 1089541)) (node (lf 7583703081) (lf 125358687682646) (lf 7583703081) (lf 7583703081)) (node (lf 122610245066955) (lf 7674566191972782178324) (lf 122610245066955) (lf 122610245066955)) (lf 3244303)) (node (node (lf 1812111379) (lf 1080980469271363668) (lf 1812111379) (lf 1812111379)) (node (lf 5033730115) (lf 9372026953419035902006) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 101165807730720) (lf 57731273252903) (lf 57731273252903)) (lf 3375437)) (node (node (lf 101715094446217) (lf 1144031961552699432) (lf 101715094446217) (lf 101715094446217)) (node (lf 1663051) (lf 8265105231896812109908) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 8560226095687728234544) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3219847)) (node (node (lf 1315073083908046852) (lf 1080987067414872160) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 14698586323) (lf 9372063008604333998182) (lf 14698586323) (lf 14698586323)) (lf 2023543) (lf 1144031961552699403))) (node (node (node (lf 73735) (lf 8855401009271242670104) (lf 73735) (lf 73735)) (node (lf 1499191) (lf 131956428636256) (lf 1499191) (lf 1499191)) (node (lf 123710025195735) (lf 7674566193072293806102) (lf 123710025195735) (lf 123710025195735)) (lf 3244315)) (node (node (lf 86321931657363) (lf 126455380754472) (lf 86321931657363) (lf 86321931657363)) (node (lf 97926681079912863791333380) (lf 9150503904843137646664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941383) (lf 8781397866791225835556) (lf 135805726941383) (lf 135805726941383)) (lf 3391835)) (node (node (lf 120409073885339) (lf 12215222326) (lf 120409073885339) (lf 120409073885339)) (node (lf 44535388921869) (lf 9371972926716181774420) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574799) (lf 1044943977549987910) (lf 69826572574799) (lf 69826572574799)) (lf 128653330300939)) (node (node (lf 15436406946) (lf 126456051843126) (lf 15436406946) (lf 15436406946)) (node (lf 1745044) (lf 6494001586253917896712) (lf 1745044) (lf 1745044)) (lf 17114783959) (lf 10470227992))) (node (node (node (lf 106507) (lf 123155772080168) (lf 106507) (lf 106507)) (node (lf 9076626847213796245654) (lf 139654083887216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321377) (lf 6272613645666841002010) (lf 15101321377) (lf 15101321377)) (lf 3162411)) (node (node (lf 10256777027746147745798) (lf 102266795638824) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1035945575462789314) (lf 9150593976835685220424) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 66527500755017) (lf 101166210383910) (lf 66527500755017) (lf 66527500755017)) (lf 3408231)) (node (node (lf 1826977) (lf 1008906383632629814) (lf 1826977) (lf 1826977)) (node (lf 7449747535) (lf 8855446079352376918102) (lf 7449747535) (lf 7449747535)) (node (lf 62129856716849) (lf 8560289153779092930622) (lf 62129856716849) (lf 62129856716849)) (lf 14227767307)) (node (node (lf 10920940892388331913224) (lf 17047175294) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 9076798001593970114710) (lf 1044936277747367944) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114783967) (lf 1026915283241828376)))) (node (node (node (node (lf 286731) (lf 954865385785163800) (lf 286731) (lf 286731)) (node (lf 96768634421388) (lf 139651667968076) (lf 96768634421388) (lf 96768634421388)) (node (lf 8120770585) (lf 828753600296828940) (lf 8120770585) (lf 8120770585)) (lf 3178761)) (node (node (lf 1140957193) (lf 16644276344) (lf 1140957193) (lf 1140957193)) (node (lf 69823216672815) (lf 8265105215404137693238) (lf 69823216672815) (lf 69823216672815)) (node (lf 1603338648727339044) (lf 936833390257668122) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3227973)) (node (node (lf 18143619751945) (lf 963886874261880872) (lf 18143619751945) (lf 18143619751945)) (node (lf 57729796874249) (lf 8855446073854818779212) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 8560289142783976652842) (lf 136904835915977) (lf 136904835915977)) (lf 3539313)) (node (node (lf 11208532131) (lf 1035944474071318612) (lf 11208532131) (lf 11208532131)) (node (lf 132506252353737) (lf 9371972933313251541088) (lf 132506252353737) (lf 132506252353737)) (lf 974899) (lf 125356808634379))) (node (node (node (lf 4630585349) (lf 8265096191712208519192) (lf 4630585349) (lf 4630585349)) (node (lf 16107577516) (lf 136353804124246) (lf 16107577516) (lf 16107577516)) (node (lf 122060489244874) (lf 855785094202769428) (lf 122060489244874) (lf 122060489244874)) (lf 3195157)) (node (node (lf 10403094675) (lf 1035945572509204566) (lf 10403094675) (lf 10403094675)) (node (lf 15235342531) (lf 1080980471284629588) (lf 15235342531) (lf 15235342531)) (node (lf 108203214755541699262988326) (lf 1044936279357980704) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3490125)) (node (node (lf 828746454143238280) (lf 1117015860944044072) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 99740291179273090748661770) (lf 8855401042256591503444) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355938164155175485482) (lf 936853188446388286) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3408255)) (node (node (lf 94569074278532) (lf 1080990365949755494) (lf 94569074278532) (lf 94569074278532)) (node (lf 14430134467) (lf 7010429355525432049672) (lf 14430134467) (lf 14430134467)) (lf 8121147447) (lf 1144034160575987723))) (node (node (node (lf 1122313) (lf 8412697165899917639704) (lf 1122313) (lf 1122313)) (node (lf 11437512784544503480342) (lf 128658162139236) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 140202699612375) (lf 828759098526138390) (lf 140202699612375) (lf 140202699612375)) (lf 3244321)) (node (node (lf 117108525703317) (lf 13422362664) (lf 117108525703317) (lf 117108525703317)) (node (lf 1630279) (lf 8486457146985404858440) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 936849888569327652) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211615)) (node (node (lf 88521223397525) (lf 14228488276) (lf 88521223397525) (lf 88521223397525)) (node (lf 1495239061920104460) (lf 9371981933915436531796) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192090855) (lf 1071967774337515594) (lf 132507192090855) (lf 132507192090855)) (lf 125351036780555)) (node (node (lf 26940786663461) (lf 139650191573046) (lf 26940786663461) (lf 26940786663461)) (node (lf 5839052823) (lf 8781397851398063046664) (lf 5839052823) (lf 5839052823)) (lf 16577650871) (lf 10200875032))) (node (node (node (lf 1155085) (lf 1409180) (lf 1155085) (lf 1155085)) (node (lf 12416630936) (lf 963872587053187126) (lf 12416630936) (lf 12416630936)) (node (lf 6913040483) (lf 6272640667264605274138) (lf 6913040483) (lf 6913040483)) (lf 3326251)) (node (node (lf 100615582834835) (lf 1008906378532012072) (lf 100615582834835) (lf 100615582834835)) (node (lf 44535120453701) (lf 9150611991234194735176) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454227529) (lf 999900283486847014) (lf 62129454227529) (lf 62129454227529)) (lf 3309929)) (node (node (lf 1564823) (lf 123157785968736) (lf 1564823) (lf 1564823)) (node (lf 6375989319) (lf 8634103164865969160278) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792661942320) (lf 1044946171204288580) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 15301640203)) (node (node (lf 102815948431523) (lf 119860189937736) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839167513) (lf 891787497708224520) (lf 5839167513) (lf 5839167513)) (lf 1148553160883421374) (lf 100065759117336)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822320290746845429784) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154468903) (lf 125358553464916) (lf 3154468903) (lf 3154468903)) (node (lf 12691900407449651839000) (lf 101164465553420) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 3326217)) (node (node (lf 2214731785) (lf 1116992773615976502) (lf 2214731785) (lf 2214731785)) (node (lf 17114325175) (lf 8412724203990356328502) (lf 17114325175) (lf 17114325175)) (node (lf 15571132642) (lf 8560226083593100328986) (lf 15571132642) (lf 15571132642)) (lf 3211591)) (node (node (lf 88520954929301) (lf 1053958868151468072) (lf 88520954929301) (lf 88520954929301)) (node (lf 128106595147913) (lf 9150611993433217990732) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803273) (lf 936849889374634032) (lf 136905372803273) (lf 136905372803273)) (lf 3252619)) (node (node (lf 11476983971) (lf 981902378054402134) (lf 11476983971) (lf 11476983971)) (node (lf 131956429430988) (lf 9150639026026098540640) (lf 131956429430988) (lf 131956429430988)) (lf 1666396739890462770) (lf 1144024264971190283))) (node (node (node (lf 4630814725) (lf 8855392002071987912728) (lf 4630814725) (lf 4630814725)) (node (lf 3691405347) (lf 126458467762266) (lf 3691405347) (lf 3691405347)) (node (lf 999919527894007962) (lf 1044936278552674324) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326229)) (node (node (lf 12013723795) (lf 1080989265364385892) (lf 12013723795) (lf 12013723795)) (node (lf 55530236715075) (lf 1144037463137697888) (lf 55530236715075) (lf 55530236715075)) (node (lf 135805726957799) (lf 8560145022098342395936) (lf 135805726957799) (lf 135805726957799)) (lf 3342673)) (node (node (lf 155032951603210) (lf 1117018059967332392) (lf 155032951603210) (lf 155032951603210)) (node (lf 129207314768067) (lf 8486511196778003169364) (lf 129207314768067) (lf 129207314768067)) (node (lf 130857656139978) (lf 108863999754308) (lf 130857656139978) (lf 130857656139978)) (lf 3539327)) (node (node (lf 125355869642884) (lf 12483739702) (lf 125355869642884) (lf 125355869642884)) (node (lf 8043744303020015894674) (lf 7674539163777948139528) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7986798679) (lf 1144037459110920203))) (node (node (node (lf 79791760605869319544422404) (lf 9150593950447406153752) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101717107859607) (lf 128658296356966) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 936849887629803542) (lf 1843297) (lf 1843297)) (lf 3195173)) (node (node (lf 7822122132367603810436) (lf 14630469672) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 98531217821735768226848774) (lf 8265105225299742343240) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 7674701308757696561188) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490145)) (node (node (lf 720662262378037388) (lf 15302230116) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13960323274) (lf 9372026969911710318676) (lf 13960323274) (lf 13960323274)) (node (lf 1144046262788374758) (lf 1044957171689521246) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 109962706092043)) (node (node (lf 57727649128487) (lf 14362820694) (lf 57727649128487) (lf 57727649128487)) (node (lf 118211661586583) (lf 792708305771692040) (lf 118211661586583) (lf 118211661586583)) (lf 16712016057) (lf 1035911484024356888))) (node (node (node (lf 112710479093893) (lf 12215091254) (lf 112710479093893) (lf 112710479093893)) (node (lf 136351858475160) (lf 1035930181091246134) (lf 136351858475160) (lf 136351858475160)) (node (lf 15772459235) (lf 765696603612069914) (lf 15772459235) (lf 15772459235)) (lf 3309873)) (node (node (lf 118209782161559) (lf 116560715481128) (lf 118209782161559) (lf 118209782161559)) (node (lf 5436416071) (lf 9372026963314640552008) (lf 5436416071) (lf 5436416071)) (node (lf 57731139051561) (lf 8560145025396877279270) (lf 57731139051561) (lf 57731139051561)) (lf 3441003)) (node (node (lf 1318945) (lf 1008916279237279816) (lf 1318945) (lf 1318945)) (node (lf 62127843434573) (lf 9371981935014948159574) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074449) (lf 8560226107782356140102) (lf 132507192074449) (lf 132507192074449)) (lf 16643981319)) (node (node (lf 102266125508770) (lf 128656283091016) (lf 102266125508770) (lf 102266125508770)) (node (lf 8120885321) (lf 1044909887320522760) (lf 8120885321) (lf 8120885321)) (lf 2040049) (lf 116558433779736)))) (node (node (node (node (lf 1335443) (lf 8633977029991542095896) (lf 1335443) (lf 1335443)) (node (lf 7449468967) (lf 136353669906516) (lf 7449468967) (lf 7449468967)) (node (lf 1558297154224275482) (lf 828744804740546580) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260685)) (node (node (lf 5436088337) (lf 954873082634993736) (lf 5436088337) (lf 5436088337)) (node (lf 401441) (lf 9371972910223507357750) (lf 401441) (lf 401441)) (node (lf 15571132580) (lf 828759099197227040) (lf 15571132580) (lf 15571132580)) (lf 3342663)) (node (node (lf 101715631349911) (lf 1008923970718318632) (lf 101715631349911) (lf 101715631349911)) (node (lf 1044949476249747592) (lf 8855491109851092566092) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1117024664621465800) (lf 7674701315354766327856) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3449251)) (node (node (lf 15235113123) (lf 1026940573351444570) (lf 15235113123) (lf 15235113123)) (node (lf 6107603027) (lf 9150621013826612281444) (lf 6107603027) (lf 6107603027)) (lf 1859795) (lf 1144026463994478603))) (node (node (node (lf 10000375941) (lf 8265105198911463276568) (lf 10000375941) (lf 10000375941)) (node (lf 12282388627) (lf 139652607492186) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701911) (lf 8560226080294565445652) (lf 69825498701911) (lf 69825498701911)) (lf 3277079)) (node (node (lf 1220629) (lf 116559775957032) (lf 1220629) (lf 1220629)) (node (lf 55531042054213) (lf 1144050657277231224) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608413863) (lf 8560289137286418513952) (lf 128108608413863) (lf 128108608413863)) (lf 3277145)) (node (node (lf 12550643867) (lf 1080992560946429992) (lf 12550643867) (lf 12550643867)) (node (lf 1053962173263995074) (lf 8486529211176512684116) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1957999) (lf 127555697705028) (lf 1957999) (lf 1957999)) (lf 1277959)) (node (node (lf 88859811084653856798556166) (lf 117659958689846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1745106) (lf 6493992579054663139336) (lf 1745106) (lf 1745106)) (lf 16712130791) (lf 1080992560946429963))) (node (node (node (lf 109961364447364) (lf 9150666008041444212760) (lf 109961364447364) (lf 109961364447364)) (node (lf 105015642742935) (lf 131957099724906) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510223393) (lf 7305766419586253045782) (lf 6510223393) (lf 6510223393)) (lf 3260711)) (node (node (lf 954848893111279748) (lf 15704342568) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 127008023060679) (lf 9371927884122838220872) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498697) (lf 828759099599880230) (lf 57731273498697) (lf 57731273498697)) (lf 3424613)) (node (node (lf 87971467526284) (lf 16644407416) (lf 87971467526284) (lf 87971467526284)) (node (lf 13960323212) (lf 9150566962934502342742) (lf 13960323212) (lf 13960323212)) (node (lf 139654017663206) (lf 936853181466968126) (lf 139654017663206) (lf 139654017663206)) (lf 12214255627)) (node (node (lf 57727112224777) (lf 15436562534) (lf 57727112224777) (lf 57727112224777)) (node (lf 999917328870719638) (lf 101164197117960) (lf 999917328870719638) (lf 999917328870719638)) (lf 1720444884563640414) (lf 900814493675225112))) (node (node (node (lf 112160656171140) (lf 14228357204) (lf 112160656171140) (lf 112160656171140)) (node (lf 102816351084699) (lf 8486403093894271664182) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504007363) (lf 8191120065332397817882) (lf 15504007363) (lf 15504007363)) (lf 3350935)) (node (node (lf 963870386017198226) (lf 131953878499368) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 5436416069) (lf 8486457149184428113996) (lf 5436416069) (lf 5436416069)) (node (lf 66527500509225) (lf 8781650069469870669862) (lf 66527500509225) (lf 66527500509225)) (lf 3285391)) (node (node (lf 15100813469) (lf 954875282731991116) (lf 15100813469) (lf 15100813469)) (node (lf 62128917192781) (lf 9372062999808240975958) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191877809) (lf 8560289160376162697290) (lf 132507191877809) (lf 132507191877809)) (lf 963870381587218443)) (node (node (lf 97318390292645) (lf 116561923440716) (lf 97318390292645) (lf 97318390292645)) (node (lf 8120967253) (lf 8560199052099731406856) (lf 8120967253) (lf 8120967253)) (lf 3162371) (lf 125354526933016))))))
set_option maxRecDepth 524288 in
private def p29313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14da747c335085d3a3637786a69d17173c07b83e09d13051c2184421887a1082743c0d307893a1623d847900493a0e1d3842e9d0301b4035852a9cff07cc29c4e7d88ee126273dc1f305011ab635686ca9cf301b4033834e9cef01b40358e729ceb1c7437b434f86fe0d3a739c4710a5939c61cf84229cdf00640d74e279c4e12b2736c35f067939ae02181b49cd300bc04c81e106120152733c47d0a6d399671480529cc700e403f4e61875a10ba725c0711c9605ea71ec3ad088e10ba712c09500663892263c4851c79130601080b101660bac26084c70b490abe15782ad0b49397e2c382309cbb1ba4364841c9cb705646f54e59873e107272bc0531c17382c0394e5588ee125a38bc03b0e2d3826335863d1c11394e10c86430cce04dc00981ec9ca3117c1c24e4f854a0b4a726c17b00e6392e30d864c9c9311dc29e4e4780e20304722c6310c3938961a580729c47049c1374e0d88be05ea700c4b905d537be6d581b48e5b116c1e6817b1c02039a338c671037d1ca631c862c8cbf188c32f47278c46388a392c3bb01851c7e6da81ae8e2f049c02e471581ce385c09d4711854a0b52385c6c5083909a60918de284c309842ce82688e03026c71246ff843a37ba37cc0671c191bce02181ae80ab011c02a4051808e014202bc04700ad014e023805280b3011c02c413780d204da0dec04b037904ee034813a85ab013416a407180ce01c2197c06d065d0b4e02682d285b3013416c42d7809a0b5a09cc0690271070602581c0837f012c0df40eb809203aa073c04901cd03a602480e8865b01b4196407380ce01ca376c37f069907b603581ec8dd31c7c38a46df8e3e1ba233ec71f0cf91b6638f86de8d531ca435446038e2e180a350c7170dd918c638b86308c471c9431145ff8e4a17fa344c7250d411a1e34486868daf1b6436b46cd8db21b3235dc6d90d751abe36c86ae8de31c2c37c46eb8e161baa356c70b0d591b8638586e08b2f1cb42cb46ef8e5a1bca372c72d0dc919fe33f87008dab19fc37846d38cfe1b52361c67f0d851ade33f86b68d2719fc34946d18da61bba35fc6ff0da11a3637f86be8ca31bfc32846018e4e180232bc7270d19182639386568b2f1c442cb40178c12005a302c605002d180e30180168c03180400b45ff8bfe005a6ebc04b1bad039602480e49c8700e402e4e4185560b8a6f9c0391be538fe08a817a9c7b120c0124e3b874a0efa704c04b0492382271cc03f01a938de1d68434932f10fc4cb4e35807a0172715c03b1c5538ce1c583568c871c943214e3181ea0f8a717c2df07c518a601e8060811b18a40464da1807a3682716c31700c138ae08c805c8c671bfc3194e298d2a183a713c7130dcd375e10b8dd68d471c9c3514677811a19dc073493f927624fc2a589449c4b0c0c1c24def80d202a41248dee9c471ac41c3462b8c560232710c0470212039a70fc0ad01b9387630986b48c47188c04647138e521c4c2cb4e1b8b0a08c233ac6130ce93866023802f0612014a70bc63d0c8d19b6369866c8d1f1c5c3474e15836a384e0c8820a8d3f19fc34f4e118082080c707c191035d1896312808c9c1b011c047807100a6382e309861c9c1302a40724e07874210ec20f4e0588762e3a0f5c06b03d5380e0f186650e41380631e864e9bff1adc33f86209bfb08141164deb840a37aa332c70b0cc937ee2d485d29bf31cbc363c7290d8d1c7638f871c8d731ca435c4df78b6610fc2f14df589ba3652395c72d0e563722317c62f0e4e18426f9c11d00b9199e39286668cbb1c5c32e4df18c9e184e38b86129bdf0124046867701d536c601d8db08c371c9c30d4ded9b1a1b6a6f5c04100f919a639386689bd3024c1154de7807201f2305c69f011a182c31546278c4e023234cc7170d31379601e8d9e8ce7186c39386729bc700ec02e463d8e2e18f233bc63d0e2e189a303c6070ced18e639286389bab02346ea860e8c931bfc3244de18a1606d232cc7250cb1191639386449bbf06440fe46958e4a1a5232fc64b02f518fe31f86ff0cbd377631c87250c1d376e3268dd98e4e18ba330c6070cc11bd639781b78e521bd20d8c1b1003606da6ebc18d0379375639286229ba7063c0e24dd1831e071a384c7330ada183630687089b9f007401181ae9b1f16a46c74dcd8332066c2d24dcb81ee099a6e4c5a90bc5371e6d580248367064402081b29b8b16d42f14dc38742107a6e0c3a51b7f033c1e047158e2a165a362c72d0d8936f61418285048207e26ddc5df0ad636e6395872d0e0536de2da828d049936d60c98191050d2c8e143819103f12c6e1558338962b0aac1a04b13815a0352003c0071626136c2768b1a96272c8c26e8b18800f2c5c58a84e3162500060038001042206fc338c22b0cb21c943384da99b5217626d9c2e50b960b8a6d8c12300bd36be34d8dad8dfe18fa25ec2e5096612f42d24dab832606542d24da98b7a170422a4da78b32167c1f04da58b7e17626d1c43d08c13686094805c9b3f0c6403043e588ca0e621efc3e50b360f7a6cec31505c9366e18a82e29b330c541cc43d587aa04b26cbc19703ed36562e9848f1b271c6c36ec7290db9364619584229b1f174c2f087191b1b1cb43954d8b8b3e166c0e284d29673362c59c83ed16cd362e1f983ff165d36261d483ab0049361e21d83a10839) (ReplayFast.packedGroup 6 0x40360a3815b0862168c805c16505053fe62a08b4e98533fe4614452f88e6152c2974c29985221e2801c4d7099e143c17150019b1a3fea614c4310b460a0c14580df03d20c9c8009003185217e44458891111a14ac2a186f10e6617842d485b3145d30a6801828b064e222c44888851852220437890098e6637da803c52b0a861bc4802c7330bc1400e2fa85f11ffd400606f85fb0bee3ffe43f8fe9110930d60d6849c985f30bc61c85dd18693ff638e8dfa9ff715147724ff9829621e27fbc5a91b2939d673a852a9feb0ff41f489ec9fe705e43e34ff1832e07f27f7c0af01b92b661fe83ff07d22b627f6c3fd07d2206265dc3f3105932e652c854b14cd30a6446852b1121309e613845908be32ec1dd8c28984f309c6b8845b19713fae2d789ce9fd30ffc1f48a2e987b0ff41ff89fa984f0eec61e845b184d392e0488e4a9e5b13747964f7f8b623dfa004c09b00113f9e1d68e8a9e1f13a47874eeb80963baa71fc0971c7d3e2e0538f8a9f23012c7c84f7585fa3dd278ec5431e393b2e0548eca9fcb00c40384fe3843207aa37cc0290df136a62fc8da89f670d847d94f8f80623e3a7f0c4db1d693e961468dc4896b12d47d24fdf807201827eec4730a593f6e0a384329fb3051c7ebc4310b460a1a7eac1471f6d3f4e11d82629fa31abc3864fcf803e00640da4fcd831e07227e5c2af05c93f262e682671f8f16842694fc58b46099a7e1c5c7075a113c1ee4fc180860372685cd4d1ab6149468545b78b6e16b42d98ba6820b04145d8810502162eea7dec4ef1f793efe7de8aef09f6240a7dec4fd09f224da249c4931e2215b27ddc0391b3d3ee601d80ad0232035a7dbc3a708613ed624080249f670a9c1a2832c9f6312e41724faf832e07e27d6c483066614da7d5c01d1e913ea60f982089f4f15142f087310cfa1b7c126859309593e962cc859f1f4737340e34fa187de0fd41fd8b3a9e5b16ac2378f2d0ba53e7e0a8807e9f3b196c0df4f9b8a9e13427ccc1af09393e5e7c983929f2b0f440734f938bf60e527c8c06b031a18027c7c09100e53e362e7826a9f1700c40614f898c62191a7c3c34900e5391601880911c893e1624b8f838b3e0f127c0c475092d06f60c481bc9eff15142554f7d8a8a0a347724f7b9ef62f841838d369ef70bf41788bde9ef30bec1828bee9eef0bf41868d429eeb0c1c1888d6a9ee70bdc1788bf28e571cac6fd4f7197c20bdc5f14bfb97f60bc45fb4f6f828e3d327b6c1d1199d3dae34d86991b5a189c00680e69ed311d424c4f5d8b3e16641f14bcd9eba2f327b3c5210a3e135623a849c89a313542cc84d09ecb16a42ef4f63866a14da7b0c07b06bd39160398e45018535e61638cff8cae184233ac675045533f62cf83be983f195c162463f82162ec2082c1050212043c60f4105984a041462240eb838218fc0754cf99af233f467c84a319fd35e67b08d79094a35ea7b0c4a7095236127afcd45095235627aec1cf17b53d6e0a381589eb307540e88cc89eaf11d42694f5583aa34527a9c01b0389002630a869b05f20b4c00480529ea314cc29a84cc9e9f167c2d181a09e9b08ec1414f4b854a0bc4169421f8312087c0df4f49877e036a7a3c03900bd3d1600e80231e8736241e14f41897e374279fcdcd03893cf620d813a9e7702a40754f39875e3cde15985a49e6b10ac58d4f3380861272298c5311e630acc19d4f2f8de21b2a796c71b0dba1232795c3a51e53173c2d24f2785d60c82792c03b00c53c8e238848c9e43173c1f04f1d887a3c742c8858d1e3f149c37a85de9e3b10f475f8f189e1b11d47864f1b8b9e0f72755c4711d56149a78cc43d08393c5e2a084730a4d3c5603d820a9e27088c2b642f59a822fa417a8d489e231b643834f0f837633c2071c43b01c53c3628584969c4f06ec7134f0b86fa15aa071c0e318b13c266c685e09e0f14fc2f04f0589ea3652717c5cb1c5d3c0e238848e9e0313ec2e94eff8656149a77ec32b08393bee195852c9df30e9c21a4ef78052014277ac43d083d3bce0148e569de31ba43984eef832e071a072ce191bba03920cec19d033e1692776c0a90ced3bae10e86269dd300fc7734cbb88b2117c65d4ee784020202772c5b10bc11cae39587189dc713b42498d939b26174a770c2db00493b7e1d68e889dbb11c42484edb9cea14a276cc56d1daf18343904e659cca0b4a76acdf9083d163e20a824f8d86185a125c24b0b1e093a769c41b065919be33f866e9da3010c06d4ecf8a4a0cba09bc0a9026d1c9601a87249d9b0eec208462f860e0eec029862f018519de02486769d9704dc70b80e69d9311fc763c5cd0b493b161b884a305a919ce339822a9d8714a4760c28b03d20a0275fc6cd0e6a1b2c37885430a4e162c2ef4ebd84760a0275dc07b02bd3ae675c8ebb11c613c45294ebb89f613b446d4eb994ca238427a8a509d6f3adc2e0859b13ae17e44ed83c107d2275275bc5c113ae21e406789d507d217e44ed4eb588de123a06fc3ad0861036606f801901b13ace2a185e09d633a641df4eaf874e0efa756c2ab05c93aae24686d90ded3a3674683509d5318342b94ea785820d42752c3a707893a8e28984969d43051c0ae4e9f8b9e099274ece8d0a553a6e378852c9d33167c24b4e97874a0f0274ac4391b913a4e0f982868a57150c2954e9188ee)) (q (ReplayFast.packedGroup 6 0xa4c14150b784760a4c14050b5807e01f2859c4d9092d42c606783c696b710f45ad50af851a37da856c441087a2da2855c2b1077d42a60a983c68a5f41b429750a780ee0d7a0fcc1f9050d429667681d517c5428611d8f2a85f70c2c18282fb1ad141062208b60a0471684140501f8b961692808c3a71f33010c1e246c9887a1b2439884211e0b41046e4452fa04614bc50d46f58a96421c37a8ee48a5f17dc2974e9b8476170c2d24d93a0220f724d9cd931e4514be2f989b30a5e0cf480f8f988a5f408c5108a1f0b52285c23890a1129e408c74d852f00f6083446981a31e0942864d9833ca13f421c37a90a0a04717cc8115057838a135a811c5f70bf6408c2fb85fb1366415c84f8f999f320d02851c28b1d7942862a585b10bbd427e82b89b3067a407e74d89b3203d415e82b895507fe257a82bd05713660cf474d909f1492418c61e509f8b523a6c297807b041a068c1ff8a4111b211c47825057a0ae29a284ec1e9026a426e11a8286a13307a47395097887e177a4d9c5f31365410e37287189beb11bc2d58df4a01316ac4e349b3a08626cc804909710fd40262fd83271366286c43f8a21142e28540a38edf1fb210c450881e90b4639cc14186f1051640224d9d043136621bc84bc1470862167c2d18b23093942562d08b22a1270eb478d508d885a16924d9c5fb211a410c84985f71365424e8469043064e424c43781471dbe3f642fb843103d2168c73982830de20a2c3998a49145e37dc53450938bee294a846d0430bf64232848c5cb211f0b7c1ee508d87fe255283fc5ab20fd422e29f90589e6f0ac479b508987da0ffc5b04f99804600747cc508788e6152c2934f9985663e62842c04100fd41de1118208a0eb0acc2435043a0ea17dc821907710fd420e23a8507092d420623a85070931410e83a90770bf6410a83fc4dd0ba541f62e584cca0934124531507b85560cea83cc5a3050541de0a3843105620cea83ac52f1fb23a6a17aca6914b60bd44fd4e9b8bf63a6c43f506f82c2059414248ad87da22b27ebc23b05220a0274dcfd70682008400e80dd0a5e41bc0b28e9aa0df0a140b08e9ba0de3a6a839c28720e305ac1404fd78a5e052c7eb506f86aa161c1055043a0862212836c3bf07520e9c1a0506b82c60f7a6bdc4ff09ce24ca5cbc5cb09ad2de6065802496cb152c6bd4af388821072572c4ed09e627e2570cd89077d207640e8ae1081e214a40ec409081a207240fcaf316ca2b94206881e95e72bcc5cb83f116f12d6e21f8b5a9ecf1bdc36c8f2296cb10241fb8b6498533d9c24f452f985214bc6c150698ba217f2833c021003a036a832c5f914c140462cf84cc8a5f30a4808852ea0c70e2c7b05061880627f282fc3ff148d404603d83410042007409f9010a0bb0ffc521505b8dde1c0a82cc5b5051a1782808c15d2022056a82bc3ff1495414620189f8a03f01ec80f90508dc70a4c371452f8a5e21e282ac3750ad51b8e2e485ee8d770ef435d86e2a0a7171426b4e6d9cda07f2828c341208b0acc24b4e6d833e064424c4d8383fa008c1a0452f985207a41938d831cda411443f888f11162244441852f11123c34201887aa09f138c8188ffd9ffa1cc2826c3b1004940fe07b83dea00b167c2cc83dc8a5f16c42a5852f207e1bc41459004a07f0e7c23985b10a5e1bdc37d86e90d9a08d481f8e70a09705a41325049851a2722736cd831cda07a4193904511162234448852b0a861bc40db87330e0a223c2d485e10536221c823c4ed0ad941162fa888510fe410e1ff888e9e733ce41a05041851640fe09a8282a07b14247c0503b826a0a2c3748235050540e60db90378e0a15aa6bdc4411af540c62d885450bbd40a67f0856d039e12b25a8d03116a1360e6148e6d1b060d542fc8341056640a424b8515073140a61a0801d03de40a2817c5c107b940a60da8e278462083a6c1c5f90be20c9c1af8d83110a40bc4484d83962a17c42ad834105660c9c0f782b104061274713855b206617e418d8d829c4f17e40f484d90baa0f742d28235047640dc0e284d7110a21fc8148e26a06f221443f903587d228aa819c5bf099935ee1688d7aa06315145a442f58a960bd2817c8831e3a22325a5c5430a962d2a7f6c4011fd940b62a1854b14b1360e52f8a6314ae28e452289f70a8a10f41c18d82a0570fcc2048ac8a05311c429688910df6220c366839f1e31409e1d885a4a04b0fb45125023948a0ffc5305021881227aa80ec43d0e553fce7f988849cdb40747364e2791b628d452a8a4d138a0e7c23985b10a96389a80ec2010b0e0d7a736cc2906820acc7368497093a3ffe101901e9cdb07bc6148341003a06d46148b1506820ac4010801d01ba39b42fb820f06aa17ec7ff501b9b1a3e927ffd01b02ca058c141859d07ce3ffa80dc87f1d37309c4424e6d98520d041598e9b040207fc736849d0bee0d7c1c585f320353a6e6148341056607bc74d820f203a125c80fc58106bd407680b8340a03716044418885111e221c448887b087a13cc6ba82bf10fd40661f98a10a02f00740da4e6d871a39b274dcc29068204d415983270406127474d500f8d8a39c274dc1e9111621fc44188871ce211c474d86ca9853403c614501585be3f0a809c043041d403e0a0900f00f605740ad84310166404400d81fca02305f406d500f80f6) (ReplayFast.packedGroup 6 0xfb45b5515f828e0a0a8adc4070fa5455e2208f04a28b0fec42c40e381c62552893c39f1e0b1c6c38c86c71b1a3c1420f4ac99592381a071c0e307e610341ff8951129e37043ed50e787e60ffc4c350c186561b2284dc1b909ad40ae03783509ecf0b7c18d4ec9875e3b226fcc43d1dea37e46e24dff9bfe0e12071c0e312bd3c267b3819e925b137427a892c9dbb101c1f6883e9b7b456c76e4ac585820afc56243f9905e2c9c1fc8aca8e171c2c36d46bf9e121c0a046c08d0d7e110a5aec07702bd038e0718954959304d40ac42e7874608e438940e3a2ae038c2f882e716b9265e2c6841e85cf449c4ad40e385ce255c8ab895b15922d7421e80e308e2150c815839f2136265c86086c7036e3bd4294813503d236f41438947046a16d438950c18e0a1cbc2b6829b0bc9426e20087daa05738ec4a74dbd8b8208ec1368dcb1f5e0a1a5aed02b12a525a61138968932f13c445e496989e215b2071c0e3026a17dc8158ac912ba265c4a989510b66381c36687351f4a37dc2ef828b0a8642f44b4483d887a10fc5ae40e3a2be17c481580e3107a2b224cbc43d132d20f641e823b0b8642c48a2483da1de17dc4ad847112a6251c4ae89510b6a3e942a183a10e5e06dc389909b033d07e621e843f1079038e81580e303f2090c2d183bf221a036a564c5f112c107e60ac81651b79038e0fc80e3003e439c00d8f4881c7038c878419f88e214a2071d0e7205607e4011859b0bee0a0c1458287033e3ebc0f485f105ce156c148816f20064524860837512ae256c2fb845508e209bc2ec84d9159214a407190eba05a150452e4ac9836e1c14378873321d6445c56450c19bc60c72815d02b08a23b7a815c5f1205617dc858814722d6166c2cf85a307660a1c1418faf051643042ad843320060c9c8b6916f87d225428b6ca2114361bd450c502ba2d60e9c815516b828e430474446858ada1a14150516988e616e42a09167837612b28b2cf370681458e73891619e5e149a8afc2e712ad3be60a38ef8a2bb0cac1a6514583f20a1c00f9144a2b71b1436d5149855e0baa8a2c023076e0672896c37d0699443e0ac815b007e036a564ca3107ea2022173c2e7221d20b64168ac907ea205a173c2e712a942568a48ad707de206a173c2e7028e44b484a85152289450e2058ad08d0b183434242e7a2860b9a202c40513e102e605c80fea2b30ebc16d82b485cf256c1738952a29717dc51d50d98ada1c148a5870285cf25541739159221a44b428a90d8a2b344b489391578bee25728aac3af0b49454e2a190c4a2a313ec862514f864e0d5a8a6cdd90d2d452e0db8d8d1d850b9e1739146a2930fac202883e905b0fc4205882ca28f25544a7914587fa252a815c1472055450e2f8912c9187089c46150d9a1b2125a8a0c54320b144fe13685d8a27b3e94544513b84aa0a0289cc32b1e2d40ae2d183b503f2006c81551378b3610d2372c6e50e05231611388c4a26b063c26951338a8616d42ef51318a16133a896d12d12bd44be23a9124a25b0b9c895c95522530ffc4a7512792c2433c4a651218b964482191c2df064507ae0c586030cd607aa892c2df20f9426e0f4909aa247053c098512185be134a88fc13502ad447607b8f8ca2370e7c6c8511986fe445e2a1856a9d8f11d47634ef5873e3bd286cc47b08f2436288ac44f1dbd444e38f849c95cf2b9c410511187fe100c203881a9db73b6c2e9510f85ce253a886c01d00ee434a573c401080a2b9a885cb3d08122b4a883cb3d081a20ea882c24105013e9e2da8fa6a057036c87350218b56297261ecc3d13f629241fe8a1e987b40ac61e9020a05727c42018a149043215c41083fd10712b668838ad920564412884d0d70501441e8859109220d442e5938b3b07ee2b2a884c3ed08062b5a883cae707d62da2882cb3107e22b42881c5a90b5e16ac551510187ee27c287fc4090fe543f61bf838313d143ee20789f0a1f343e420483f1145d43e64fd90f787e627b2173c2e70be243ca87acf17138d43ce71d83c7019e43b45248a2f07ea201a75fc4730a8214a2591c5af0b5a26fa071ca2d1476201407189ca85cf3abc1738b23216238ec2fb8ebf077e167c8788515092d43c687887f307ea27b2878c40b07e21fe2877d0ef147e10ec51850ef887e10f45114b23878e2c8c1df42e79c760b9a75fca33144a28145228a4b148e0cac75f50eda1d21ff41fd8a24a1d728b46fb8a66a1d310341f987f8a1cf0a0c872c16502b1438e87184f909f6233a871c8e109fe27e2870c4fb09d22962173c2e70bf92c8e2cf85a307521274591815321a50b9e17390df8a262d9624b881f8b3e11ec23c83c505eb032c069802485cf420c85883bf078e167c1d4849705ce15d45b28f2504f2207c86d82f496cb11545198a25148629145258b6513e1437686b8282a1b710341f984091031436686b8025028607e26b1cd6307f6103c56b4d6390360fdc41f4cb5a1b2358c22f8cb4a1b3116c22c8cb2a1af09041218024a1ab11ec0d050d386820d72868c5431ec9433e1958f1c9d8711cc2a58ec31dc9433628485d896f32de41e250cb826a364284ac497212a127a864c39b077d431e26c8f80a18b3b646fd50c38a8a138c2b550c182e636f285fc023003a2b8275fc3a108823afc20e4af387422bca85ec23b217704fc14150b98476))) (q (q (ReplayFast.packedGroup 6 0x49be2fb8230a4db1ff43fc843f1011383618c83989163027c7064895912a219c0dd88b0a4d711d42848498a4d3065c0e2526782c60562589c03b1625499601d80da967f2e3459f83ff173d498e15582eaa4c30c540304503894a087c33186d50a053e762a28ffb09ca089c3844e5185ee39427c8cf911f3912be26e84aea4bf0cd421a525d815a03fa92dc0f70261496604c867500a9495e2e085d8a4ab11fc17084d2a4a716ac2a585de9e63167c79884349de33bc42f147e58b4616741f047e1a4a61f941ff87e0a4a71034203898a933b46844ce46cf888604ec32286cea4a30df415e8f118ad63c44246524f8a8626cc8c483450ad5493623e84cea4971bac399521f866e10ba7f0cffb1bda3f82370c4710dc21bc490f848ea07340e4293524986aa0e5a730c44f1cc102d686e80b50049491e20d8c708d4b12a42528d468cdb19b43525245854e00dc30252438056029c04b813b241e014a408c3cd102149061b78f4aa47f0d8c1e78f4a85530da415482d2a47b029c09d4e57860e0d2472b4e3f88b638fa317c02b0c5d48ee1dd82c4a47314cc2ad523786aa01fc00e8338a46b11dc29c52338aa214e2258c1bb096148c62e88278a45f11f473f5079828e41e2916cd35095234aa915c3270a6d48a61ba831ca44f10f4893522589da411c76bced70ba5488e5e484a917c1488611d8e7aa43f067c0d181e9041140a6237872f0e621ccc36e86df0c1a40a27c1cf830939487673f81f32045486e2be820ea43313240e3400986c6002290bc10310213f9603d835c9f5714cc6c14f6b81223f92732c2b11f550be60248f6a82130c0c0178052800b042400482f91b5a388400a80051cc9485621e8dc4a42714e46cb84d6a42303ec1334bed93262fb274fc0f71d16168c74f51bda1ae00940638143076246f2907c6450c2142b62e684d2970b11ec0d5849895cf42b45738b84a41b05940ab520b8b9e03dc1f149b7851a26da904c02502864372903c3af056946f607880bca2ab173c8aa45b78b6e46f2879c5fb21e5481622380dea1e743cc61e5203819e3a92900c54f0a7147fe836835ca3fb177466650278b96409a8fdcd291a7a17746a051f982da05cc14151f793263ca28fac479092d47ce268919d1c8147c62c3835aa38305148e04f29875a3ca28f7c5a1092d39be00f8e6ea3db1b1421051eb88f212728f4c0e7001a188a408c0a501cd203e40883ff101d479e29281eca3cb0ac419c51e384ce05bc13151e18b3e12726b1c3c7019e358a8efc1c71b95477609e815902c602f2776c3d11dd915d62ba8538a3b70ed40a2833b086947662ce85a307b9475e0a0843082eb04fc148817d01e605d28eac5cd21b7264c2d24f598056014a473c28d11cd33de67b8bc11eb2330a6b1d0db1ac52fb62e79026935325dc1ff8970932708f45f6497b92f626a41fe8992a39305c4098514381de04aa67bd1d523912fb611f802496bf34845f681d519ed2b2e5af8817081a2b2a5afc40707fe206a59dcd2f08be3292573c43f16bd2086573882122862cea8eac1db039e2f228e9c14102fa05628e8cbe71a36075467851cb8b9e0ec411f85a49feb3fd450883f113d52de66c48b78a21705f40af4af995f2472c8854f8d82e611540b88f8ca39f05f40ba4dcb8b9e372a8e6c5a304c529be1468a6e96b30ffc5364af995f22d641fe8b9aa397100c1ff8ae8a12b060c2354fed8ff611043fc43f9a12a0fe2426c22711b107e60fc884d088220fa416cfed10592146428843b1095472666f8f5917a529ee1468a7aa38f05c41304af795ee0dec59251c5816202cc2d2517b8b5245ea8dbd1b719be07645e951c382ce056289fc5c3227d36de0dd8db6a3830ed421851bf880628828dec5ab16ed40862e98dfb204141560c1905508d546ee1188f14a37308c410451b783ae07845e451ab82e60a128d3c47703e614e424b857503e6469c8d551b594160dec4fc51b1851a37e28d5d1ab08ee07cc29c85fd207a15728d5d1b108ee07cc29c91ab092d46ce532822711c546c623b81f30a723c542be8230a35f0a344df51ad8742108a7fecffd1ec946ae2fd85f5234a05cc2ae817f08d6142c1ca51a983e63f5a2f6c5ed0b49469e14a91a5827e0a128c2c5431b752d8607185fb16c145f68c28eb296c3256c8be895d16c225842a184ed218a211614d8d8e906b20d41f68407108920de1fd883690bf2d5442f83ef16f5468e276828d1b1d25ce3fb840f13d51f7e4b98403080e1f7a4b9c971081e1f823f1d1a312e6103c3f151a387ee0fec3ef51a1a3420fb420387e2a343261c1fd87e0906b2cb41fd8834a33f467c20183ed12e5467e4c383f712e146567579194a33b172c267499d932626741f787eaa3370f8c0b883dca33316a42d78aa6a32f13742768a58a32b0e241df83a906820d5a8c7c1e9231d464e0a38434a323166c1df4dbd9b7a36428c7c3270a59463613c8260a317299427789faa31311c429351878bf6038a8c2cec1033d460e2e684ce958f0b045635181888e3b7a8bfc1e91e1140de36e9036a2fb45e44af517b8b6616d454a46b38d461aca8bcc5f901c53b562d9844107423b542ef5177852a42ea563c2bf158d45d61cf83a116612d862fa80e290a7214c1fd8b60a2e70fcc206884096530fcc59451718b460efa8b6c5cb0b4a3ed623f8fb4a2d7) (ReplayFast.packedGroup 6 0x40c44a3828b08723a7a45fcfe726364c6426c89710a2a143c4c688bf131e26242f88994931311bc2d88545205215b484b90310e0e261c21c843d0dbe17044c48f7f075a4aaa7f3d12912bd113e2278fe6a637089c45e531987fa253a98bc033058a188631080729e0f11b42c58f070a71182e026860aa62b4bc426753139c2a06c2988c4c70a79490e38485e4800b0d8c0024f2182221c9278dc10f248512ee25d81ca9dc33c8478d80fb1dc13b3e1b68ece855f0abc17152ed93d20b044f5419f8a86067a957c1ff25d90b4e1b7845b07960b4c957841099ff077c245805719fe0b22987c3071c7e37c49724ddb822222c46ed87248c5f029c3174ed386d63b4a986c15b007e0562985c04300820572984c1350872106c21b87fa9c1306347048fe29ea307cc8394d01807e01fa5cdcae71735112622491d68c1748641b8860a80c700f40314cd9962a4b649004cc78be61152603c1f304192f3e1bf856a977f2efc6808cd903a2301a5dfcbbf179e077c6634f01a516480458d8f509c0713ec78082271c054c1e2e185d8a60b153c91753038582123224dc4750a16126a7d0c5f50b5228fa76ec3af05c20f8a65dc043007a04ba5c4c44d07bd2da616f8f569663008400e80d4964f3e845988407081a2c9a42ac355067920ce42a883296633e845988b6897070e241af4b319f4210045984b7d88762df242bcb83107a2e2241cccbb10ae20e41f4884881cb025c0724cbb99763b744174cbb87fe32ea788c59b0b46099255fc4db08de3c4231fc63f157d455e1d09156a6030cdc29b52ff82860a1c10181568e2b02a438a52fd864e3f9297dc4f5123d3c4e8b382090a7e3c4a97cd0f30bf94bde8fc8e88a5eb07cc29e52f380fa0d72978c5a10b32098a971c10101b20412409c09d25c5202e405828d102548360b5920c9d9f0a9c767444588ba1112337c5250cdd4bbe9348dd304194bb601e8e0ea5974b2c03052e3842a189a33bc36302160bdc1e792e3002219da971c10b05ee0f3c971471186c60bbc38852eb88ee1272974c28303f9132e26284cb0b494b9e18982e2a5cb025c08a8052a3cf086c8f352e385f20b4a970c2ef1c9d4b7e31e864f11614b762bf8398a5b706740fe52d988fa14cc2675277813249da8f4c4bf038d0b5e320869f05ad3b5e01e81b508ea49c270bc16d05050cbe1b082a7065d367618a8ed71b3903ae006800f01d51ac635a86b10c7a47a234ec2af1b3519861558d9a843f073c70b84a90d3a198410f51118d8610527a9cf5300c119be10d81ed0cde153279dc0f304c9385e25482a506e20b62565cf3b1c2e04da410c8210f972b2c888840f081220ba3e4c7c90f960ffc3e652d7880e103459a52d594820ffc50b4a75851a29d253bc28d14ed37361e983d91b993126623845918912afe5dd810d188929ee53d8abe96b329cc1468b58895f11bc25752d381ea04ba968c0fd1e414b3e1d09160a4330a9476244c9a432132401182eaa59b0f3c07452cb803a0b92779c08f1de54b2601f80dc92472dd427a8922a49b0d5483d51d1a3f214ba8dbc54f249919de33b82f9198300541694bc79782334c67881d117cd2f065e381d903a62f025e3ccc303be2f225e2c18108d52f0e8db91d0977f074c0ec8bc48f87219c3e14a73851a29ca433c17910cd2ef65e18bc719822ef45e18bc719822efa566c48b15992f1e5e181dd03be074c5e34bbd83ae2ef280fc3a5203d4b1e9388324a58b0e5c192528784f209928b0c32b22c2107236ac59d0b421332014c0290a0a4a1c36a8616998307640f081df19813f1e2ce8fc6a5870eb421b52c1840205ac14352bf86620d720a6c02103e6090c7248287029a0ce295ec1f300fe083295dc47b257306ac24e525189de494225aceef096a14e295bc2c11e454ad61008de6a5634ac450f52b382c604ba958c2c114194abe34a86bc9c5338a415452ad86aa0e52955c2cf07b93e3e30d8f8ea5531a54345410981360422419cb37081a20ca42ac3ff080e2152428c7cd1152100445941f983f2214442c52a78b9a09aa8ced19d172e0b7c290516788fa14e22dcc5b922cd3b6e239854109c63b6a952c47d0aaa14e283bc1e920ed1b8611186e0a547471401252a182de099a94ec5a509ae373494e529f83de0a1a94ec25b0389338e12a8f3e99970df42b94bed97da0092662c5c50aaa133a5e6c3ad23c92f0e6628bcd1785331666281d503a2332a662ccc503b6338a94dc22713214a6600d9108a52f0e949055295887a3d92949c03901014a462d489b28e170e7c23882c1091a0cac3854efd87423bf2846d08d050d4a3e2d78f00a40311f4900528d89b615142d88dbaa517153c73351cd8b364732944c3cf242d35e601782a7069235e4943c08f00a94a166648cd31a36073c6784cc9999207740e98cde999333240eb8cc2932f10f46c686c5132e177a941c2bd09194a061718ed7803a01825d0c2f10776227a499c933174224dc4a184db12792e7676b857292672e74940893509c624ca940c4dd09da24ea5cec4e909ea13ec5ce4ba1a5022e842728b9ea50313842788ba4a4ff13dc5d05277805a49da31fc1150c7d09660e581c704b2373293ec0a901cd49ee6d58e6aa4f302a409d527783b6014293ac3cf082149ce014805290330f3c40c4f91842e3e42310c6930c4149c601e84970369)) (q (ReplayFast.packedGroup 6 0xcdc6c3888f0b562ea205dd2e108ee07cc0d681ab21ae44240128e930aba02ec2f64d8790de21e47a8859d0b4646a473f853f25ea07cc76a828502e617c44418877064e22440b790590e5e1b1c2fc88851b0e4d1276ac8830b3a168c09a816d02d217c44488ed5268b0f844405343831a085c0f6520fa47a483c4c85341890a07c429c533f83e6082a92cc51524ad20de1f688369cd30f3493e40018422026400092588ceb02640f086751cd14106525844114492e3e8208b8ea67b10f421d8adaa6770d1429353398a5e3a0a999c40307fe25da65ec45b08b232f2951c03b25454cc61d683e0a65b356c3528cf0a64b28c41f68a209c8f029c723530f879e0aa25d3cdaf24f926460158097021e014245fc98b117e26425d1cba3174d41262899048a5c307cc91a4c5f87960f3462f52db8b3a168426752d1875603528f0d1e1077d4b360f8848503414aae2d8843d0bc5101696692ab080a2852966c7f30ffa0ff43fb52ab881610044f5411f823e0612939ce3b1879496e1bf8572a0fb03dc096907d003e0ec40588e2f23bd3cae4c98025090a3caa92ac5ab09d2174a920c2710259308622692d0975f2ebc0868c20a093412424b5219844e21828c5c8d3143a3e7450c51118042007406e509781f602f283ec0f7025a496c01d80dca0933a140d6849ea06b0c4c24b4fc59f8a193a801d1110c813f1631e927c9def023c77b405585da01527b9cae523153bb62d089949dbf34bc68885671a693aa602e832084a7094c1f14dc781e23d726bdc21d0432336a6b4c279132933162ce83e294eb29d455d4aa98b3a168c96d45bba2f616ec5544b8b95ce2e2a5fcc0c901a200925f7c4db25552c4e017930e8cef027c33b4adf82164b3256ec5b3212d12be2d584ae865f0d141974ac986c64b82117c201045d06ce10181b294c304645894a5f88fa331252bc08f24e5293e2e592549023041c4084a45879649022dbc5d10b6d28e61b78eec945716fc80145b78b5216da50dc5230a5d27de2798d7a887f2b5456f843f15b91cb60218dc68d6702440bd467386d60d1422e8fb30d661c02049c10b0e5901c6049867300e12786179921891bf166c7e2480390060bf47b9480390060c1c17f8bf8900735a41868bee8d0b034c0658fb48ae30e241ab437986323d820bac37914c205d4522857107fe286a2b8c8df265912c611183750ae50b4627582d0849b19f412643798bee297c4f0880306f217c4258437993c2200c52f8175148a1a1451c88df145617042f885d914c610f42b88a4f06f2295c28789f707fa4cc21bcca630b620de24f0c175148a237c9928a2a8d0b05d45228685100610047578a1a8d0b237c51589e10bee297c2f88a630b8212c42ec8ba50a2a295c52785b106f210e434249e191be28ac0ba8a4513ee102c1fe9331100512c613684b091bf05d452283f510060fa450d90b111151cde2a286be896312c45318175148a10e421f843d145628e4342c88b1dbe2782258c8df1392298c7d287370d0e05d4522888b0e5e41241138f9d04de09c41508a5702ee12c44fb838309fa3aa2258c6c702ea29142588a1b1b824ccc0678a2b159228e2258c175148a40d4287933910062e9446f82270be2298c13689c90b6a41242b08175148a0b7c99d8a4f09e21a1429f84b120fa10e42cf902e8d0b15bc921845d0d094cee2df8f571ba63da299cc1750802291299bc56719614cd634f8710a667480c445533194363704445532f81a20f0a993ceef050136e611d85a48ae305d452284d90a2a142446f89f714ae089c1c190310a8a36e42b853259c76100450d50bd83860682258c175148a297c53183fd13ee12c41ba82df02ea291420083ff100629845d2850f20660c8c0908f5c896305d4522840107fe200c5308ba504da3aa44e4437982ea291453184db20621514847846f251a4aac397873106f21b7436f8eb5091a12b401b92e103121a5c0d3c609034d0b462dd82d109613aa67d282271d521cca847c545205240c2832c18302b105d60ba90649db305a41414bab8b9242e411d8293209505d60ba85f514c52ea676c85d282eb17ec52f932513c205d421c872b051637ec2ed9049111608ec0ba84390506051c51c91571e0a28ac1cf8ba882eb17ec52f8bab02e9364e2e58bad85be364a341c5451b1d05d644590bd0bea298c2fc8a610b5217ec0ba82a10d061c7499385d282eb05dc2fc8a610bf6297c235837502ea27245d687210c1a4c942b941758bf6297c2fa8a630bf229842d490bd13c211ac1ba856f0a8a295c0ba8803211e103c4fb508f8b9a101c1fd8a1b14560e9484750bd911617d44f0828b217a4122996ce3b14554cae0bb846a8adf17846dc856ea65311bc2dc532794be4c9627d88de975b297c94788de9757089c46f4ba99c76286a5d2c50f1b492e8e5d18ba50a962ea25d1c5430a8a2e8a5d3cba7175a15045d553238b960f8a990c12900c94c7e23e848103f94c7623b8ea321e54c66599840710954aae237903124963dfa81bc543206e3c8a8b4c55d0a6d1afe35f856a905b151455f43f9905a0fe2800c4e522d13f9e0fa81a09f2310e474549959f46099a4c7c18d1f21263680086da931311bc98148bfa6323f9c45f898912ae14544a549898be20fa420089510bae22f426c894b12c21f6c28789590b62151481490591ff6) (ReplayFast.packedGroup 6 0x97e1328a8526fa09742e88e3b04f217cc933825f0b9a091c26c838f052205940b58fb701ca13349c7887881cb0c5431f81f918b22f9469e8c8901ca32b2933c5cd09b24b6c95042658ba2097413c85cd09b24bec36a84cd04ca05a482588790d0a499a97dc5d109b209e497d937d04ba070c16e84c50b9a174413c930d209621e29cacd8923a94e26192803b078d4c369bd85a504ca36240b4816326194c5643c82f585ea0f1a97dc5cd26294a1e1c78b3484bb2a149be825d250e17ec59ad2fb264613d4594cb2916694c8e48783f312214bee84483ed07fe4bea943c4d905be03dc856cf5d215a070c826918d80b60c8212ed3890ba220e48c6937d05be4a1c2d1825d26454a1e9ca85cd0ba203f40b99286a31b4e542e8817302e246329cfc4d906354e7626684c506354e569ca93890ba220e2072c0a901c94e6e2e6829120954e6611d91e2a72f01e48695395a6fa0b7c07e83dea7270efc1d48bf9078d4e36240938ca72311540b68434a71f167c34283c0a71b167c23f83c2a09708ec825538b84123b54105538790f613fc430537da7124df42049386a71317ec5425387919e13d44f95385880e100c3f953838e5a0f129c0c40f15b54dfe9bf87f707f628429bfc3ed080e1fe298cd31907da0fec41d537d93e213cc5205145a28a2dac206884aa28b0fcc8a2537b8b463a1c4c9537981961cb29bbc0fb1825424e2239092a52f3b64135504ba0960a0a8afc23b21720a4c0b4826a9ee7070c8564a8781963d0a542c5d11d712a0e16f929695030ebc8b64975887a3f544ba4a7f815e035a422c9f31ee6258c4228a7f13a1241e38c8d8d0e3606dc0a38fa508723a247ec8fdb0b4607a4193915f1ce60594986890702e929fe4fc8dfb0e32363482c853f051a16bc7be8eb3129627d453ed22f02e9258e60c89fc908b29f45428a831832274454385a912c629fc4228ba894ff14fc2a2854314fe48bc5405331888e4cc256bc43f087a110456b537580f6056a8f9d26923e54dce29f919ca6d7150c3705367a6ce399a70bc20b1b563b526a5c23b1c2d2bae2748aea98334dac43d4c179a9630641a38345182d306669c834b1831352e60d8d4b069234ea9aed35d02b94dae2f8936b26ea17d46e0937313f512c62588f6095870fec56153758bea27ec3f9840d13e14dce87b89f0a6e307c429e536f82de0f9a872c16b21c94dae2f8936aa6db051c85c470b88721c2a9b5c5f518794da62638e7ea6cf390426b536583d2088c78a521388fa484a755c07b04191b8630686e10ad92a1654184ed150935d62fc8404920b13d426e89049adf0cac7554c919aea35bc20d8c9095ab106c56a4e8f82e63a3a811c1f320464bd283ccf3307892bbe83c919295a3168c8c94ac795a22b1c577521fa66e487c0125363898e16929b0c555245d4d7e7ec8e8903de4cda9aec16102bd4d6e12a9268a6b32b84964535781aa036405983bea43307cc90c92f4a6ab01ec75d935382c205728c1c1c323054d4615282c4998b168c6624fa7837613947d3534f844e411a99dc26b0b460f8a93fc28b22bd358627185ab0a822ea2631cd6118c543be03d820e9bbb377493e4b9f88fa2bc62aa9052927b3d8c2cf8e8e926f11bc26d848c920f168c99b84f783ea0a1a275c1f32355137e26f84eb173e13dc57844eb89d6138457744df920e24dc26f893ca1cf16842ce85a31e7e134a820ceef1fa53efe28a8eb08dcb4004372856c9ea74cec2b54e9f88f6063c24c4999a1ce26641f6898a95eb00ec030494385c6250c7a9806101ee00ec57a816702592bd67a98061007603dc74f816502592bb687790411465250e030801b038a09b47ef8129024e057c9a7886e926b250c5728fbf15da13fc49a4943a6a22bd493f8942a6a33ef47df84f1120d4d3e7ef83c71bc2083c11885fb187932fe65f845f1b01132e12884ca9bc300f46f080609817019c0368c0aa69b109c8f242d785ae039a9a5c69f14894d26113890e9827173c1f18f5d0b462c9a5f6c06b00ce01b46094b27a2aa2fb241ccb27107128e60348a389ac30f341e78d60928315044a0534787760b4a6f0cde1031e3b5c6e84de1831e37840e343c397f20f0a164c3bb006a0b226f0c03d1bc1314e1e58c52989310e422d8c48a66f0ed499b504d9c5e0ebc826533787660092859d337193d391e0188e469bc3063c6f04edb87da28b26dbc3ed07fe247a6c3c5151ca919f60598fc08bdb16ac76d40bb817617b423e8d870be622322f6c0bb10de21e40f98e7f246615549a440bb90de21e40f98891268a21dc14685b5268e39fc29f85e10e6219f4839823501764c144448db710c102ee43c886f268e39fc97a888d0aba17b444390b301754d266c3888ca68f21bc43c81f324314d1643791a910f13b5602081b49b0f2224437887903e6158476a8d87243316848394ed589ca21826c3c87910de4bd473f853f111207cc44680bb110e361c2b687070e3a157414a907320fe0a14447814b1da9361e43c886f25ea088c99f8fa90082068c6fa888f1ea2361c19b90d68bdb21e4437922f0aaa224429f85ed047621dc82c87330c1a48642788860a43348642b645ed90f23d4443740bb90de21e40f9888d25c214fc43082270ada1c0c05d8d8d0aaa224482c8fd710ed02ee446886f10f24bac430822725c214fc23b88890176)))) (q (q (q (ReplayFast.packedGroup 6 0x474209ec13d21260f54831892c89932d6c264413d925a0f5409e8b3b212641242fd87d0967704f4718486b851a232a09ec92d07aa424c43590490042476c8409093125a412426c8b850be6174407283d50bf607145b4845516760a6441c813d01da473a5acc04302ad066693481c5033241ca59ad269038a24460c7820890d721ac84985fb12212256839813f040222540b2815a8cdf17cc250856101ca49a40e281990046061c839833b15760a646978d2d1a6a34141b3866e8fa303942e887d090d724b459a80e521260f54824838f0ba2420c3e8c7d1201221aa59dc1490286090c14381650406056a59ad093071e130c2c39093125a0e3c26c8b3b16b22cd42e582df1b16120489a4d8b83fa4e2a5acc0e509b20f9c9434b3ba12624b41c780e509b208249348b3523be03d4754400180022f721f3c2df07cd2cce98581611f912af659983ff22d5244626c8f67166922b60a588ad0866168c8fc48ad829610d20a4c0210032052486e43d58bf60f54456887e920b14bc219489589b2225496d8282912b49a494c81c487ab17cc84983d50bf6225478687d0912b424c49683d52092225412180f123f2241244ac5d101ca424c496827109b20f545c2904900323c340e482990abe24445ac8ce51cda362c03f820b0b0e3b640b38b3b112929de53b8abc9db324b4849904901e224126c5c38b093e16246fe835e87ab24b484983d51c62039426c82df0bf642241f3d0e70b9647e483981ef1b160f9c0b78ed8a113061407285d104ea2aec14c8ca50f8613d444343d5a12603942e8827107aa38c62fd84c287ab136416f8e3101ea0ec46c583df0036059c06e83d4a0bb13744205009818e05f40789240965342245944b958b5e40225a3cb47080e21725a7cb4f07fe2e524fbc4dd09ea231a48ed05d1431244648883ff123924166d38ea2898727dc2e88905098524b696b88bd09d22562261c92d09854c8e0718948a337172c16f83a523354b5e84192d6a62b05cc0b783dea61b374c2684ea985be172c8cd8d8b00363aa296bc8bd09ea255a718c5cb05be38c26c9c4391b252aee96b8abaa5f7010c01252d781ca239c27a8a749577240427a8abaa543101c4505267a26a362a8efc4d9166a46662e582df1eba134a5b4c5cb16d1372e1c58e331d5e372a5b6cb6d041121ce0718872a2b717d48cc514397f23a5a871c5a90bc1424e84990e2a1c30a3475950c78ba230f2849c5d121e64e1a7abcfb5099d3cee14b8f3a90b7216c7ab4fc98082010c0af4f85804a3a148aa4b8fa1c22e3a59bc4d91f0a127c0658b369b6f08ec76142599c7a41ec84940e584b236dc07290e09b972c5418d4db784b203945c74d6981ee3a2c232812a99130ec407d83e2971f237427188e09703008400e88b496732ce427d8b3f9b6e4c8a072d0c701c909662fd8258966f13648fa84970b3e16649c1490f88ee472a45ac4d909cf3a1424b425989ce039426c8259116a243c75191f50b3e16649bc83c4961b136472a493189d22c32488cb9509d224c245acb3f01c9096645a84e701ca174412c890f1d46167c2cc891117020f12488c4d923de35a2487c259116a1f4641984e9121e244420687d0921f0ffc8ad425981ca0f0c45a825910d721ac48783f3122121ae1ff83ed16c613a448f425981ca22d426c91ef10d603dc24b859f1b4e09640b9911c863f0bac18f4911966e13a4488490f965613a4487491d969e13a448e4b3d818e450a599cb3d07e62cca456c3ff115a22825c6cc8906492e0605680d500862cfa273c8b50ba2139a5b6d08504150f0e26c91f5092e167c23d83c2967f136424f406380c6127a575c43b172921ae8ef8e9f1b95139e879887b09fe139c43548b5a106039242dcde10641039654285fb01c91f5e11d8b8081cb03943eb80e510b6130c57584e9116a0fcc5b648b5916a039442d8aeb09d217446e08b3e97034c9c88e48b581ca216c57584e911692bae42d88da8aa7130c1f9855290b7039426e84f511b91f5e42d84dd09ea24b420687d690b7216c20684c2898b24b41f984c4920b0ffc4828b3e93ef137427a892d07fe2452491ceef1ba20822482c4e91225130e261892a90b71f54274885a92073c447d14553924213a45b644c9971e2e02262c5d109ba248a261c4e91719099641984e909ba4b5c3ea425d93ee24144fb8aeb120503be1d385a481cb097407280ef0522097e858887881df4df412e80e5150a38ec26c80ef0af603cc18d82dd09924a9c2d1932f132503be9be825d01ca173426c80ef0386097c9c69389099a0b749ca425f81ca09742e684d904be4df4072825d01e603bc0e182dd062a2fe409590b1078605842d1828310f1097e9c684cc81df173426c84cf25b6167c135932f01de3ed2072c0e502e6131212dcde3063d03969be84d901ca0c6c2e6937d04ba174471d825f098a09e416e84c9273205bc132826681cb13142e88a8526fa097471d825f0aa609e42e6824709b20e3c0b2816f273605ac7db80e51f92070c261825b0b4a0ea498a4c899c860d7a262d37d04ba38ec12f8c89098a13249cf4c89950a15ec12f44c58ba24df412e82790b9a13641318fd31f8e0b74132d37b10f1097e12f817304c9097e2e8937d04f2173426c826524ce097c9ce85d109b24df412e827924ce070c16e84c527124e52082c10503f1) (ReplayFast.packedGroup 6 0x44544838a20975b220c173c32b05ce07aa10dcd8b209217f4730907b1f85011602d804483d739dc8c48e73043607aa412c82508060fdc508482593da0fb44f5480f846e209440785af0002174c38c8d8d18aa0fb42fd8bad1459209685883c7104a0efa407c4c52162203a48cc5af0002174c38c8d8d1cca38c448c4d91a1e63a8c1c58dcb08f6429c7b081ae98ab13142fd8a1d175b45042fa9324898b131450883f314292ae62f98a20904b0ea44124a87819e2ae2412c87910de20563f38bf8901f22141f988808fdb4aec9c947e9a4c60c723f3c2410f8b07bc839423782ea1f1411b87ee8f8b101c3e2823713791f1611b8e3b0f891f764e29291139d1f161fd89be846f08dc41287c5104a205411b85af0002174c38c8d8d150e203c3ee87df0bea1fb482c853f0a9637f43f447dd846e20943f38b610fb9203e071880e950f205411b91a0904b101c40a8237129d205640a82370fb5205671d82370ed30fec4a84595858235ba139c82507ee205211bc273046e1f1a139c237080e21fc1fd82371c76220211bc5af0002174413985d30e32363411b85950c8e4dfc3fb85f5270a20241468fa520b23acc21c853f0a96201440085cb0a1a2eb2323c7f707fe1ff22cac5af0002174c38c8d8d0ba20d1c2ca87ff150e17d440290e11011165600085d30e3606dc36384711b2a068c1e38e3b077e3abc4d4925d0ff20ea43fd833f0fea3bf419583cd18a908de00082370472101c2d785d30e3236342fa8a21051a3acc2fd8a1c847310342038a14846f08dc1e383bf01a6167c95c8ae0846f0d1c20783fb0ba209cc2fd84df232a38ec2d780010ba61c6c36383c1144e28043b4876b08e2423c4d98d950b2a08e411b803705720efc75786030752288c323833f0656364409b8c54a11f174c38d847121921c4a831d06321e5422623a901ea053409c8b65025846243ba0ccc50b033140262fa88909f93034c0658e84950f43cc2898dcb20922e140d68a869e7f075464f4ed983aa3442258c4b121dd3aa61c189809cdb0df41a94e658fa2416453346098c1206a272bc1a313510a2697482889ca336240f78f4e9c6317b49b28d60998f023c6634d4ba64621ba422c2911a95137e2e8884484bb097426f45bb8b5a16ea65cc5b1197103ae04480ea888b0d942224b6d813e2db2002c097000937f6285912e9b97144c24f4b698a162da26dfc48123052f162268bc49b1700848ed4c0b80d2302a6aec0211cc933fe0168cfe9a5b0c9c98446b180921ac2664c4f12051331e0198e56997313c48474b8f84864bfa317c1130c5d2db61b18e50931701b4922497b931625ea4d4ceab231e3f924c5c9a9266610244c54b5b803a4e5a5a1c2e1240d2cee6fd936b0e412cce1468d329077100c207883a9573060c44a400180022e3c5998f0d212523fe47f84f515712cce0008a849577038c4ee4853a2e6214a496c54315b924660ba914114b92256920884782d2056241bc7bf1cee1eea0a2c14524091f4665c81748f87081404043c181fe49741d583c08e4f2d0c27a89188ce30eb422390908cdf20dc5978407108d154e1ff88d28a07270c1ff89bc898b0ffc81243c5945a0fec40243c3948e0c7e1ff8a1c84b749a41404199970a07145b4413d98a204345ee4001800224b426c825b027a424c0cc9049078600648fa8e3b00ba0c7a0ccc001027a17ec0cc425ba1260e3c09e825b07860d1e71d90ec84b7424c1c78001027a066671d84c50aa50006496800121263c342f984a101ca1744138819904b62aec14c850284b7066409e892d21263c3412d84d9000215f49c481b5068e05ac6da4347a62606d410191048333096c3e1892d00021744072827121263c342f9819915760a641a3425b827a1f0c49680010ba2039413890931e1a17cc250825b15760a641e285038afa19c21e2c0e5125a00042f99093027a1f0c12d82990ba209c47868abb199a15841768d35078a33940e98503091634a21e2c0e5125a000484987c30ba209c478692691d5619ba12dc4d9033215f490d820900ea07bc5bc8d8905ba0f146df825a833313642c483d50332134416e88948ce334bc2b08d11166a362c0508ce5030e084433843479a5e13642b082ed0b124c3469a8dfd03fe374c1b38c151a0a339403380950436012c393834306960d1c83d8d5c8f8721e43e1857d0002136449680e5027a0f54849907303de4e2457047c3800204f48498f0d09b21f446e587c3210a4c4a3e8c92d000204f4849820903de2b843e1c4d927110f562d1859d1e7e4b6a000c92d027a039426c8001271e161c2bd8b35020b464426740018b0e0394082892d0be60a648498f0d15761744138838b09420bb426c800107a919c60eb867087cf010c1e34001a10a34442b08b6d262649a401e8bc300010f560728105125a17cc14c90931e1a2aec2e882711a220e2c250856105da33340ee8d1116da083c9348e63000300046724105a12604f44968f0d020a161c1ea8b33036a4c4c8548db487ab15ec2c3938f0412083c0f7807507a904164969093027a03942e882710b0e0e2c1c78f0d0be613645b6926903de0f9c3e18fcf036a00f40219011178604123e1c38b16da49a41c785f3041e3324680807f1cc63a9400c8105998e1b543e1818501fe041465646d5a56604ca1eac4d916f2362416e82b50daa)) (q (ReplayFast.packedGroup 6 0x43fc3fe4af188ee3fe45784fc983ea2de27c1c49d1f923e0a82ac52f258541461be90fd13e14026804840921ed410e9758198a01344045124ccd999a33940e78d1090b30ffc42c50019dde46e27fcc4b916363a42569ceef227520ee41d8ad3080e208a7e1c4d91cfa0002268c54f24024a2c9348b1b09a12fde5fb857710053de62598f5c834316940d08d889133226444e4f7788fa4d9a7bac50d0b111f0e02087c29ee315047b1c32b20711f263e4840d25413cee2aa8f1fa4d2459a6bfc50b1afd2e4e19a925f0866167c2f48f62967f498c18d480f9d4a203a0e4c1c91cc23a7a497cb3f125e24941f4891a96eb136472a800096af172479d4b0585d22d5a563cb05158d2d365ba8b4d07d22e4a6dec2c11b7917be0b5816d0bdd381629c853b09060ce255bd2bd007e301a2b5c4c726020092281c56b06ea140a3f4c7e906ad29ce5398ab69aef153c23e9124916705e44594d73898e03ba6b5c38b06bd1aee16086bb2605348e29f8f1e90bf11f429c8d97099d19be337885e9807044c5ee4bff851a29aa223c447243d2d4619985709697111c1ee4b45968a2d2c5a84b578b36166415a4ab389b61b82537ca6f156509362da85e1049a1cc25a2cb571ff22d4a17dc2fb168a35cc17b8d6a968b0bfc1788d76962f0aac8b4489991320fb44eb4b05960a2c5c5a24bfb95622e6e1468a6c962f0aec15f8b16960b0af415f8b04970f38145c34b8b8b3a168c0b9936e8e6f16c439b4ae7866614f242cc40710b120f65738b9b171610ec5bf45698ad220f2124cc571a5e09246764bd797ae0c1c1868d2297af2f6417f8bd697e7106c5ff47d98fb20c44182830b17e52fde7ba8f7917f52a0623e9027150200923ecc7d9060e0bfc60147d997ee0c346b947d39ee21f6420487d29ee3103c205892e9ce7153c94591f3240139962a792129cc349a425d92349c7b150c2b74e31821a312a251c4a3094a129c6a444a399d2128c6794d91a40248d428e4d858aba14e26bfce4109723a42687c4c70a710bf618382fd1a6d2b5e6988c59049233ba06bc021003a035a21fcad7087e4cf45744bfb9eea2fea62ac59f0b36499a5d6cd851a1e14946bf4b7d8a861afa42bcf771ee120f641e8b671732110442b483d907a2df442b4ab99a9233cc2538d5a950f071c13349c998ba315c2b38c4e90bb173c07b93309083410c2e9480f9f063d1486980411e864aec03e47dd96e60fec42e47d1881e0fdc4204503836e453c8c4421ba71e42820ccc21b0332272211bc5430a962a820ccc21b128e086c43b8503046e086c0cc8a8707123d820ccc21b0fa2140c3ee85f5046e203c0cc8a87937226fe20189bc901f086c40785030fba000488185d30e3606dc4df89cb1376271c89c89c0937f38f48c0832721ea278a407c5fb0a051f7611b821b137e0fb44de47d18002086c28182370fa2271443b8947157216a42fa89ce8fa327142fa87dd137a0b044dd4237846e086c28188770ba22a1a281c21b10ee086c28182371b82086c4df83f313850b9e36e86b9091a16441de421b843605d2161cf83257606b47a1421b8fa217d410d82e70b5e000416147d19a96086e10d880f05ce16bc00085d30e3236343e8890798aa1c4a10dc21b101e2eb471d82e7120d24664ea83ff13b5241e2d780010ba61c646c68d910bea2464786890720a245048304d918ba2398482f8e3107fe36445214e618ba228747188a191b233c3461e4bad9b222eb4173800118aa17d42d785d30e3236344469141112136465d68713101d2eb610d880f05ce000411b85af0ba62ae46e087191b1a294496a91410bea2952173c5d1101e086c1738d911759395e7ef8bc8975b1c4c2fd8c5485cf0b9c2fd8001046e203c10d8bad1c7621fc5d68c5587fe22125d6c5af157217ec6e092d49573174c38d81b70dba1d962388e571e050b9e2fd8d4a84370b9c10d886e8587174c38c8d8d12c245044ae421b846e086c17387650bea16bc000896112ba0b0c2e9496f88e6152c2dc42e78b5e00042e987191b1a086c3b282e70fa322348a0900885cf08dc407821b0eca370417385f512de16bc00085d30e3236345d69181157216bc00085d30e32363438d81b718aa41648a087d10332414262aca67147e0cac78b840314ba06644fe4bad93ce45044f1496f8b5e00042e987191b1a241e50e914114410b9e000880f1c7625bc000880f043638ec3b285f505ce16bc2e987191b1a241c55cca0f2282282a483c5af0ba61c646c6871b0dba4adc483914114a10b9e17389fe92df21fc43e85af0ba61c6c36e92b7110d241e2d785d30e361b7495b8a548ecb17ec10d42c38e323634390860d0a860b0c899473f8a861c847fe860d058710e482a421b843621bc10d880f046e038c6e0894f07fe25ba10dc21b101e16bc11b800110fa22142e9840907fe1c8443d887f0dd60b0c4438e9703320324444904910c2400444642c38b5e174c38d81b70dba1cfc23889b31e063abc16182b917591c4e71d887e843716bc11b880f1b8200042e9871b036e1b1c2e88c3d120e1d9410d8199123a11cc55c83ff13b628cc1cf832b22361c4c84e852c9573284c1958f17210e2ae41e1490793fe0ffc50247658b5e174c38d86dd05ce0ffc95b8a4085cf16bc2e9871b036e1d9450b89d508e226cc6ca80370572241c1738a12920f) (ReplayFast.packedGroup 6 0x89c4ae4fe79ba2478a481c5c3120609827e4c23f24212cc65988f44867f3cdc19f42b588fa0b8419982b49f5b168c8f14f75857e27fa4c6c98d126d3d4e1998fe485eb42fc17a4ded9bda24da739ca491fd2287a732c23b052639ea6f8c29102912f9e804840d21f52d4607b8e2f209a070c46f4b3fa51639047324ae5a05a05d2527d2a926a11a162e68e9705be034c34284d303862b824fbc1f122d925161d89096901703dc16f8e2f207e05cc78847e383de44123f0cb3f06ad1f4e6cc83588dcf01d4843458980f22e0a281cfcf1f810d762a18502868f2b9c199820306b90976373872f1fcd08b61df92d1078d01c60cc88fd068e08b403d8071267e15f410ecf510b4239fa038c8fd045a01ec1a385610ba212242f982990b120e2c4e884f30b02161c8778f150c5249a4138825d178630746998cf11a36009c10e80708b1323f47b0822c871b01ec87790a72625097603d931321dd08b61a381990ba21224116838b071a13643ef825c871b23f40cc8347045a0e342e8838b12921f842c3857b0b1209dc0328be71a36174413b84890362334c0ed87d3129516267d6838d0716293c4a282e50b3e16241df8ad88fc30d1c2c0822c8fbf11f473945898b4247e4802422d83320d1c3ef84d913ee153c11685888fbf0d1c2fd89490ba223f40cc83470912202c5a887e30a3a153c7d687e1214e1f7a3f1c5d104e223f40cc894912aa2b9485387e322012d4640588fd03320d1c853822d16a2153c7ba4b51891206c42e882710396017411691da901712242e8827111fa06641a38949149e202c28e895515ca34cc5a890a722012d467d6857d02fa346c14e8cae95cb354c0b98d5708ba0594657480b91fa06641a38949149e12240d890b1214e202c4cc4a4f88fa153c4a2c17d22e5202e88391bd21ae072c7a947e386660d5a3efd0d71f9241ca1a3c8fd09120d1c3ef8f6108d23aec11891348fbf23f43ef87e3216247aa3f1c7df068e23f4858880b23ba1f8a405c4890fbe174447e8347216206c413b90a7046611ac2fa84390fc638ec1df83c106ae168c02e863f063a0c9493184d9097205cc8fc84bf101633dc76f872b12891f7e1a38a4f15ca0e243ef4ae5a3be0d1c23591a1149f0d1c527838915ca12242e8852111fa08cc13881b11a36334c0c18caf07120404323846300c2355c5f38e3f1be249da527c3470332174424485f523e63eb45738b510aba49a42908a4f233d47ce47e8347212a060c323894921ae47e28f5c34707121f8e71d87e2a3bf0d1c0bf88fca3430d1c22691a0a3bb0f1c0aa8b82a3b733dc45e51cf83e23aaa8e3c143050d460e1998024868f460c1a38238a30723f4858819911fa460c03d8919231f08c499f518391fa42c489551738c8e45ac5ae4b93828e2e4a8b6d1c1243d441e199848322b1216642c9106a2d7050c0638158962f0b7458b485fa4260c4c42f514f9b124d8a89dd0170e5944d678a90ef032239aa5aecfad0a7207d40124647819a2d7211cc2390c8d44ce19a88aca02f008c80b5101a2024822897d2a524d2297a88ccae721ae41ca881c1f31f52301c573807921ae4b04884510183ea442249ec439127942760fa9072a1330c9c84c502388fa155495282df24d2414a78cc53f245d3a3e94a909d1e31241e19a92f52046167c74748fd8176066243ec4fb11f91c4e38985b7110d1c4e43e87131102241c1f98884920f17d41f6887f0bf6223405d888b08e222442a190f51d5e220a389c713120d43d622092ce8e2721e443790f501ca44042fa888b112216a44d982c10e250ef616083bca20308ec6038e7b25823ea287bc47d23a943d687a887c9f0715147c150f5833221bc43c8fa903e62adc111887f05823cb444492a522ce4c14448853f111a16a491250e1833e416c88c50bd9d5e28ca830ca4b07fe28827f3d03107963dfa4b9d38512e53e0e27093289ea712147f34e85890241826bbc50d1aed16ee1e485ba95cf120c573485b8a16216a305c03f26b10bce179860a99ff0c2467f4ab783e64af455b801d1d4a36dc2d090711d2536de19c92f4951b16bc5464c218a863d4a574c5451e152676858886e8b6f13542db484b847625222dbcdb71f0636dc610899d0b6e410c2e88ae925d612742cc847b21ee20e442580fb03fa3a1403a820c9f8707f48dc4ae99b6e30844ce90430ba23f0c14990b715d2011413c90409f8717442db85fd1b962672610c5b725d6352a4ced0f50be626724cac0fb132926762e885b725f236da2dbc5f50b6e3e0c6db45b78b6e410c610937e8b6f36dc2db90f721c116de4a492eb20863f0c2e885b7184226722dbd0ff0b6e174c11d90bd12c143fe14887d6a1ef12742d0859f008a3a1406391dc808b01d40668044a1eb174461450e18ba217ec61450bd8e32363438d81b712b63b0c4ac50a99e1644b484ec53f245536de43c90431b6e0a4c11d85c9252e2b4c5d54db79122410c9758fc31b6d212e13c8ada9047212c1fd83f71045212e9c0884aa12705cc8e350418b920a4c82090b6984312742cf8c209b6f36dc6fd508f85261f5a6dbc71b0e3206dc6c6888b112221e46db88889ddb070c1354ae983de47ac9044adb8b3e3bb2561cac307e6102456d4ac395862ba2843c0d326b9418611e90bca0bf03dc0964ac387ee2daa139c273081e2b0a804d0091b82))) (q (q (ReplayFast.packedGroup 6 0x2b2434d88278d1a214c20847eba4fa312a2b4cac900660d2c52742dd9c76041418d82dd2322176216ec7eb0192034427387eb019e33c40828ced19ce0c9475781231936117c41382dd17f224c41df859b06ae2c5466c8a5f25b20d7c22a8f4f1bd633bc2b48cde9263398c58d8c171622242607288fc904f498c4998ceb1c660d14484893116211fae08287eb104d307e0b88c4a904f33b40818ce71d5e0c6c58d8ceb068a209c429c45f08b2477c64d47eb99e2041408183bf1c763ac49c4859b19ce0c942ec93571ec21fac71a8cc28fd7122c42987ea94c3390467541f982120d141538c1f0c210416082839319ce3c9467582a7020a0ee408182ed03f2033c6808c0f00660d24162868b0d261a5430b8a5717920c545308ce9261e312a0fcc1051d5e38ec0fc505d99d2414e18a8bc883f307e42f983969f5b0f2c67441f9820611540fc8cee9e4b04147578e31a3ca0efa714d27d18e121267148a56820b041406783b9020642fc6738e3b077e21241768e31062a2f240178f25022e05c40b78c9b19de473422d92e50c2a1a3447e84169e4b040c62588df0262059c0b08cef18e20f3493e86410d863eb2718d0bf19ce041471d8eaf10920bb41df859f019e0ee40818ce9054a38c462588df079e3c94677899b0d7a3eb647e84129e4b0e2c0b38455026217c42f49053063233c475889329c63040c08b8e2199360b4c083484985c633a4178884393da20661e783cb1896041e0b88cee820b041c64d810319ce0efc757859b0b3e168c1d280b31f5a03fc6258819020a2f2401d8319062a139c67885d919d2134c1e7884320ba2122082c2ed06860ee401792e50c1e184431c865726a20b146748015054e0c4c8a48e2119d604141e6906d0a6633bc95284549033040c79282af19d23dec40c41079c76058c625810302ce33bc1e687f88207040c64d81071c61484e1348c9a820f040c64d810704d230aa083c1031936041c908c163189538c60b18e30a3e717dc4fc4e319c622f228f5c16118e1477e0b38cee8207040408a8bc923be312c0818de31855478e1a59316a3bf477c0888c2aa3bf04548eece2b179137fe1a58dff1c49473e0548c4a800b0f3c00250df9e3631c21c3c367070d429e0c892faa1230bfc673506b860e339a831c16d18e1405622d8cee9d3f3a7c0e2500588e201ec1af837520093f661d690909ea7144c879444f8ba2113c4198821889e40544104f49828e07cc7ec4d8381ca1caa5dfd13301c527de2ad84ce8ab3083c104807513ed09fe2ac8bbe82ff418c8dd8f4902fe3aec9ba80af1ea601ec8358bcb257e3f9479b827f1b0541ae877906304613d262cc849d20c646ec0bf8ebb26ea02bc7a9807b17964afc7f28d8302fe04fc9ba417f9e92429c7a9817f08ee4714063816720c6032c7b08e5507321754189906b10713d4e7a98477186a2f2c8e78024a14f01ec9a94f4982fa418c7f28f490682059c8e090a69e933f94010801d05623d249aa50a797964092831c5f720c53f662758fd892573f3c2be8587214e4da2490c2791f5921a686f90f28fab21a4495892123ba42c41fa87d4a3bb0fa448951db94f601c453a51bd87960bc4522869b0d1a105205ec59f0b4202f28dbc3ef07d21ff2843c3a1210d0e1e2b18386a343106422a511988361b3a886c0011b1d43de2e88be7187943362df90cca1574bac88650a18a7e4582804d01706713fde80b8db69eef00047fb4f018002454a776cb67044e247a6cbc3a70b3e143c8198b1b1ccd33862d1859b1dd92d7e5af85110a2643cc43d4bffa5c207cc2bc820a97ab2ffc5074bcb835a06ac0124b5f9caa411419d41e196be2f2c0f081d919c12f2e5ea81d71795358e751847908ee0cea0dec211039e06f25b9c5cf267524ee66b8de119e912962b284a503ae24ea59fc15f02b602bc932490182f22552268c3c709a206642e883bf0752033c06982791f5a070c5bc44d188fa480448085cd167e07d411d85a501de36245b984d10716429a5b9cb3f08fa24042fd90a11ac52cfe480928b21562dcc2e6847d167e4dec07784d0967f0efc2e6854f074a3c0459f4b738a9e4a2c90083331eee3c046cb90090a1a2dca804ce8721ed3c0623e93411e013dde945833308fa153c8048dbf1e031b9c9ca4b738b360e947bb490188fa153c945920124d201c47578b1b2322135a268c50d1e02173426844c9920213245b94f3d8a263952754c5f721e537b66f690309d1f3a4c2d092f4868f06ac1a38bf90585332e16084f1206d2ace2a08ab2998313f46654c6388ee07cc61a911887b30f641e98daa83ff11f429c81ff0361317e38d87190d8e36347474bb389720ba25d7ceef1b092e1e2fd839293170d841a287008c93262c3248f3c933718e434a83d106de33047ca490189922e1a473cc5f18c52306473890086e70dcc4604113975e044c0838bb286e7089c4cd437186e60dc46a24985930a0dec1be89a6930b3aa44c24fad8b363eb28cfcce906de33ba8b0c0e51b1d44d695d9105a1320efa56dc59915b543ee0f78e84932b167c23c85cf132626540124c29835a30a284cc59f186a362284bcfdf06b13f262e78fc8a10f10ec8b04945847e251249ac4771b09202e499880b126938de0a38287213238da788cde70fd10f8e78883e2a01317349008d97236d401697e90389fd3) (ReplayFast.packedGroup 6 0x303c00283190df22f22002c09301ae0e5c10a8c0f0052045c00282c71936053c13483970bee161c63882ed02062f241908bc314ae2c6c497860f0792037c1ed86390fd50b1e67381170126035c0148397042a0b1c6748103064217dc7158c4b079e0b741ef816d1d9631c216ec00504c90b1e0bb831517922c4c6778f3502b509962628e72842b1584014809319ce045c0aa8153193616042c38c7119e215ec66f806919e6027410a867505e64172014c0d7012600a41aa8d008053024c673811705da303c0148bc906320c546788ce91bc6048c64d809104ca330c24582c70716372c2fb871311710b1e661848b054a303c019839706861884163426580522f240028de3022e024c18a8ce91c56312c1e7831919e200ec13282dd10ca2ce42228b7b09e213945b88f0d169911165d285d90b32125c45784e109ca22da16ed2571eba125c40589331f8e31548144265822e024c0148bc9062a33a40028e2b18960f3c67382a5063233c417681030bee099449783df02da31c493e86410d3e3b1467981730afe339466f829d1936048c0c2426580522f240498117063217dc18a800519e2035c1328e551f36130c52d84e1117109961c59111067500a66078093005209942c0839684cb045c176810304c907fe2b085850aee337c67982151bd100a608b8c0f0126339c16e81ff0052045c17681030126035c222838b1ac63f3a0ffc0af18e2045c176810314ae183c31c80ad189649f41e4802119e21a54027809301ae339c5e18bc70ce60e2c6b1857f067633cc0ff89e124c633a2339c11705da040c049844584ca0e5a16ec04f000a0b747e08bc685bb024c6738117000a3f04014ccf105da303c0818cc3091600a4132c3431de500a61cb87130ac200a206bcce701ae38ac5e4802f022e0bb413282dd181e1114972828f02aa326a222c0d71c562f2430a865102e2058c6778e3f1935110e05692c885bb035c7158bc919ce33ac0818cc6855305a4638426581ae38ac5e48ceb0126045c1768103062633a41328c0f10920f2c083426599ce035c7158bc904ca055464d8b13020d099601f80051c3e035e6758ce70126045c17681031896035c189831919d22f241e7802f05521a6c34f8dad0c2e49f49728c7102c2326a06bcceb19ce045c1768cf101ae00fc01d8043181e2f246618bc7091635e206bcc4b0126045c002826507920f341e78cef19d20c5416e80d702ce04c206bc0d71072369417542dd979233ac67380050206331c607815502a604c441c8da9226e1762132cc4b19d6339c049811705da040c132831519d20aa434b869b0c3636b493e8c7105ba053c0a98c9b181e00cc0488f8685bb040c08b82ed01260c5467482a90d3636b493e8c71000a29fc0918c9b15be091c08b82ed05521a6c346810311fa10540b6901484cb312c6758ce7022e0bb40028103179200bc132828f0c1e18e493e82dc851f2f24081805714ae2f0c5e38deb181d0996673802f022e0bb40818cc7181e05540a98c9b18e23774972409399ce33b408b82ed0ce633bc1328c9b0126312c7158b131791024e04f836508b20f342218445051e31c40548092851f040c36983f9070a05ac35a86b119ca18f414780e88da7054c6ff8c0e8887027c08186d30ca605ea132d1eb0ce633bc676816318960f341b28459022e0bb400281031cd2163c3208dad19d21b0c3698615082a110c084841908362f246758123062e2c5441f8cf11ece39541324673865a307c8318103104e33b422f86b3181e04d440d83f9022e19cc5e489310d6a2db442149319036040c4138ced08be1acc60781350ce62f2408b8699247e210e674831702e633c4672829d19be37ac95a8cc3093e0a142458ab4904f33b440d83f9022e117c04f82ed000a040c327864d0ca61a6431e861b0d6e48fc1c28ce906ce33cc0b68c7124fa38941e48c0f09824b2240dcced020622c432686450c3638946078153026e31c2339cced08be027c08181090c2a19440bd458f974e2b221fcc343069634046074117800a30f400281170b1e0fe457a81672391163e08b85d119ce040c1e485f7073233b417f8af51792042430a868d082a117c196c1671935045e2e88cef065a17dc08b843f95ea2f2208bccef022e11641cc8cec822f040c67783c919ce00bc183843f1936206c20a81170d7a312c31c8930887f116c2c792e4865b17c42e88ce7087e326c2fb832c887f36c40b18bc918960c1c1e689ec865b339c081845b237a33a47208ceb054e0dac4138bc9005e0c1c04b8053087e183c20c86890ce60cb467683430725209e00283f919ce04646cc8c4b19da0f3417f89ec85bb3fbc638410587920b8a002c8271792041467682dd000a33a484883b919ce214c08181090c2e1adc30a868d0822262c1e48a60904f0b7457a4005820a33b442180048013058c64d4005904e0f240828ced05ee0b746258005179236c464d845f13e100160818009000a36b464d8931a4fa47aa421c853104e0f240828ced05ee0b741dc81031036104408c868d00122f22413c10519da0bdc42182dd820a33b416e8e3b19ce3abc4988ce91032209a498c103062e2f2408486170d6e214c4c58ceb24c62c6c25c834319e60d9c380482799ce0b74176810519da0ee4081893119d20c5c5e48109104e1852498cce705da041467683b90206)) (q (ReplayFast.packedGroup 6 0x115c0028c2b0056040c67383c7060e0eec029860f0c2a1a543468a450822105c67483c920f60aac17192e7071e33c472a84fb0e4d00566768ce705fe33b46738103000a30ac712861d0c6202541dd8725002a478a056c005185602940188103242e18ec6ec80c08103001461580811792025c043c62f19cd02060028c4b1856029c0818ce70e4a18b431c928924fa33a41e4866080e700146158029814e040c6738a45229a1c92004c1091c3a262a002c0050052312c004816302e211aa004c08719d2339c0048073010238ec1df859b0b460ea434e82af25ce2f24176802f051d02060148c4b015a339c0048fb917920c1c0834073810e33a40148c4b19ce0024002845702061854346807301020b8c1e48e3b1f722f2418384150162242467840b199ce00240148c4b000a021c67482e31c763ee45e4830705ca02b42598fc10bf6036407b849d09bd02060438ce900120ab41df911080e7002400283891a02303c30a865108ae040c23486b3193500a60438ce919ce002400284570206035c01080b1016602bc638807301022f24017802919da0384147860f0c2a18e4328927d1cd20414677838908ca340464d86b3181d038618984bc805302045e480d7015e31c40438ce919ce040c014810906ce183c679863909820f2493e408181ae01cc0578c710042007c0438ce919ce00240818de30246326c0708ced07f2027c040831719e2045c26082eb19e6128476b8563070e330c35a8037091618f434786a1059a49f41f68500822f035c0708de30246326c67680af18e2040c1e492df24f902060438ce9000a002405780b10042006400f808105ca0b8c6078a81240a340458a835681c3001406b80b3004203840438ce9062a366c6d9846307c101ce05980b10042021c6748ce705da0c1403940d799ce035c1768307087d035e070808719d2002400280d71936045c5e4803b01ba38ec1df859b0b461a7423585fb02e608c4672829d19bd045e64d8ce70012001422b8103009e024c09886150ca21acc71c8c0e81af001406b846719dd035e06b8c71000a115c08183cd1cd219046d686c30c2a10441dc810704d22f22083c0090206295c9648c0e81af05840b68cef079a03840438ce919ce002400284570206326c23580d7179204c404986150d1a10441dc80d881af00ec9304093805e4b92043cce7000a115c08182f101260ee406b8c4b079e49d435e8639010d035e04983b919ce0a94178810302c63882049c0090126303c06b84431895035e06b800519ce0bc41678103079e041c4f6838919da0c742c78de318e2048c0b6846a820f03841678b890009024e06b8ce705e20b3c002809319da0e240838c4b079e2e244f640d780123404607809319da0b3c00284570206041c62583cf01ae467c2328c9b20c63f14359410799ce0bc400481031f722f2452b860f0d2a291408340d78012339c178800508ae040c1e78e4f0d3636b4346927d082a31c438980af1f81024e67382f10012001422b836307f20254014838517921ad47158699247e312a040c0ad189602cc05880a3000a115c081810501ce18f46d6864f0c2a1acc64d8db11792295c1888073897a33c2014c009000a115c08183f9021238743804009800a002460780810bf6040c673807319da055464d815318e2115c04f817b0c9e194c35b86990c960bfc23585f50052024c67488191591024e0498b1b070a0d1467540298206339c0398ced0012303c0aa8c9b02a631c40028457013e05ec327861302122f243268645083249e4014409386ce0d846798ceb02e648e483d8ce519b6148c72940818206339c0398ced0012303c0aa8c9b02a631c40028457013e05ec32986b70c9a191432583430bf611ac1ab82ff16da17d41c28ce906ce33cc0b9923919ca336c72985230272106458a407399ce002460781551936001422b810300e62f24017809702f6193c309830700a501ce0048c0f02a631c401f800500e60c5402f811918963e4c054845706aa33ac2318cef08360f341b586ce80e7339c0048c0f02a631c401f800519d20bc40398355071233ac02f8463023233bc21983df07962b52039cce7054a01340048c0f02aa326c0a98c7100d200fc002808100e6081477384631986336c67780370316291434b86011c56473a039c4570206337c04e817b0c9e1a6452280728013002467340299c56312a004c009011e02449098bc8801300a462591dd000a115c081830714ae185432886b3001101ce2318cee805300cc0028457020600a41e483cf079a33a46778093029e326c0bd864d0c3601cc1a183491e6a33aa049cc710066024c03986190c8604da049c10306960d246768ceb0cc239045e482ed0df100a600280330206024c34d861f005238940398ce919da0d0c1a48ceb1636106406b871518e1035e0028f35029e33bc64d85fb1626414c1ca4093800a115c0818dad0ca249f40bd8c71029e326a014c03308ae040c91f8a4519da33bc2328e4b19350016081811705da024c67380d7000a0d0c1aa8c0f0066037c5e483151c5633a462583cf005201cc30e86190c7a021e4cd927d20c633ba014c1170126040c1768029000a0d0c06b8355181e339c01980df17920c546748e2b18960f3c04380911e96326c34d814f1b5a38a206fca57011e382a002c093022e0bb40818397042a) (ReplayFast.packedGroup 6 0xa467582a7006a005418a800b193633c41828fdf181e0d24162868b0c7220448ef40319eb2026472f8cde802b002c0708c9a802709f40fe400b99ce00c40098015181e002c676845d005233ac08180091cad00c6005801319da117404f802919d60dac0028c2b05da339c01a82a7068a0e1435a868f2475004e673802919d60014615800b006231c4043806d06d6004c0498bc902d2017a043c02919d601b4673800b06d6004c0498bc9000a30ac1dd82a702060bb418a82d319d102161a18f968063029c20d8f211f1248f2009c00b00620f240098bc9010a021c9408ce8810f0f2c0054085862a3eb2009c00b0026021c1768005185620440428c4a810f013c0484085805233ac0b49247016100c604280311792021c048cbc919ce05dc0028c2b020604cc1dd8307078e205a043c0051856339c01a800b02060bb402986150d1a116c7664031805233ac67382a700160014615810300620bb418a934719d100c60188c4b000a30ac04380a70551021e0188c4b0122337c04b8cf30442021a04bc02919d6002c1b592dd02d2115c88c8c708123084c043c16f19c900c667380051856002c90b8013179202b46078fdf000a30ac052802919d60dac08182ed062a00c467440139b5a185404280051856339c08189911c3233c41128e1b19bd002e673817719de00a4675800b06d233a41b68cf3002600146158087179200ac97286110cae0eec15382c506523c6c831408799de00a4675800b06d233a41b08ced062a339c0b8805f800a30ac1dd8177005233ac0818c4b025a02947a380df181d004e00282ed20d62f24673830519e22ecc7d883db003a04b402f400b99ce004c679800b20d62f241768cef05e20c146748cf101ae2ecc60783c907b602b4625400b99de0014615800b1792025c0b6808718e1002e05c8ce519de00a467580051856024400580c1042635ec66f92af02da330c63880a7020e386c6788ce709160a9c79082c90d2618da083c005185633bc0b68c71014e33b46ed8ce6801733bc0148ceb000a30ac005811719da339c1dd8345020d045e0268ce90092312c1ed800518560c541718ce71e8a0eec3ca409199de05dc0028c2b0206027c048809d19da303c66f8fbb02da05c46788e5b025a330c24f8ce709160f1c1dd8830818302e4672802919d601b4312861b0c46192c08b8c0f0c4e1a3c081829d1162337c6768fbb19e203046734117800a3dac615401399ce02e46728221005233ac03680051856040c1dd80931792004c005804d19d2037c60780d7020e0d1467683c7062a1e52083c02919d60a9c0028c2b006a040c16281058d22030e31980c281bf0d247224013805233ac03680b919ca08840498bc9000a30ac00980d7181e02441a48f8f0c49035e1768fde802700a4675806d0172339411080931792001461583bb0026027c048809d19da303c66f8fbb19e20304345869513c233a418a86291986127c1e38acc818300a467582a7000a30ac1dd803505920b1424583430f86330a009c02919d601b4110809317920a9c0028c2b077600d408186270c4a18c43478669058a0d0c1a48c0f00720a743928cdf00263b9c8f38cda8127011c18380971baa024a05cc17319dd026e0538c7081033f7c60740738d463ecc20c8c1908a9014620c834080633e541e886410d3e393a014cce700520aac02880c118e2020467780051856029c0188c0f02061c9431686390c86204409d8c4b08320ce41aa8ced1bb6035a014c08119de33a40028c2b018200a46384051810233bc0608c710062303c1938051013633b405c807319d1035e6f98c9a8103339c19680051856030463880a71bb6020467640c1818205b467740c1818233b40188c0f000a30ac081845901ae054464d809f02f6193c31e881102d2312a06bc031181e0c9c0608ced013600e422c8439000a30ac67383c70776228423585f90bf6058c45488a710c6312c27d80df19e238b4674409b9792026c02840c1818210b40188c0f02da33bc1aa91d702c2398c64d8bc91626339a060c031181e05b46778355000a30ac081923716360ce40a88ce719d20a8c64d83bb05e20b4a018c0c1193600c467790630182326c0188cef002a02060b8808081830c9c06b80c123bd035e0028c2b020603841558ce70776005418a8d9b01ae0f24625816118e23e2c394927c81c3339c0b18c4b19d2001461591df01bf20446d78a4481af04740324031864e03040028c2b0062040c048845b1c9a00540bd83430c9e339c34c8a4519d20c547cb40c19792023c02840b9800a30ac1aa924d16363a9405c8313062a339c6788e5517920eec04c8cdf0f86330c5e0848b122502e61aa8b8725590146675800518562f24015810300a233b4186845906ca014c30786170d2a18e435b8811070a312c1a18ce7148a33a458d841901630014615816302d2437c64d4051800a30ac5e4802b02060144058839305da014c30786950c72204462580051856040c67383bb148a33a458d8ea502c6326c099845b105d02c60028c2b0056040c0584051800a30ac5e4802b02060144058c34306aa303c673830701bd014622b8439000a30ac5e4802b020602c4028860f0c2a1a5431c868d1022312c673830707762914208841719d20f2458d82ab25ce106467880e502d231c4218920f0172060464d40b19792))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15f42c1817323f211447a6828507aa09c4934819924c60054002418183020cc40bb842b0bee067c6da802500f240441af838b08a22b620cfc20f041201e40f78024830305dc12191f882ef241c2978357085e17ec1d68e830bee0e2c56c4151828e150c0cf918903d20c9c0a6cad1050d04ee2a19004826f272c0dd88e08247278c014c123147604dc09d817508ee257497a8e7f0a7e00a45338c631ea2479458d859d16ea3ff421c844107ba28b2014c95d026e04ec0ba92eb11c206ac23b92f50ba24d847328a59038e272c0dd82710051052608183c28277040c1e18123147604dc4ae85f514ce148c0cc823b000237ec8ab8a2d0e32363438d81b71d86296423a90271d922f2c2db4123911a278c0918a47020628748c08eda827311dc97a81ab035a053419b8024826f040c50e8edb14a204ec4fc813914b241fc5288123148e2a1409d89f90272296423785ab0206287438d87210e321b743759303141601c42fa8a67080e201442e8a3b073e165c11a895d0b1204dc16782db095e12ac0dc853f15ca44749a0828b004a1cac1d88f908277040c2018a1c8273040c50e8139080e201209cc2df0b96048c523813914760eb45a541398ba229440918a47150a0b7c0428103143a04dc4e5915b00e206642fa85d31416299c38d871905820a3436e8d8d091a278c0f98f06826f040c50e903f241610e422585a314ce37ec89389e28247040c18f4117873e317a083c175000226ca082d22f0109040e71d888d21620f1203ec07d21a503c60bf895c81ab17cc40240af807e02bc0a980d481c317dc40340df83760012060c28b051a0302062c8071b1e468c14580c18fde48843f840ab8fe203040cc8175018a42043ff80010ba209e466984710be620246fd871b036e1c646c680d70a7e36fc2d489b30f9e069439c80df05161cac21c8a1b1a9a342c0098c8b1a5a19241cd80ab0b2d037e2e6904a81af438c294828b0fe207a475e40c5818205d40d190830ffe11c47bb80c38be62022060c7db260a1fc205ec5a31cf61f6a05cd1330fe102c611387ce815b16ac42084ac81472a9c5518541154900c6018893e813701d4105409797d2075468e4093a4462fa2043c541044e1b92042c95d2636021c4ae895f1d7225440428b9d0b5616bc2d48959128e25844378949043617d4895408586ea257c75c895d010e22f44a8809312aa17d44b08dfb218a454c2a287210a7e05d44ac866508fa46740dc81e5009e0214191830d129502164aa895d1d72257c04285208127021c4af8951012338ec894408792be02440434085897e0212048c95f07da26744a7408787f61f6a042c8bd044e02145ce85a90bea2582042c8bd06ea021447e8947251e1c646c680870fb6101c4a7919b0ed1021e84a85f508723e944b04085917a089c2e685f5245225840278dfb218a454c390853f02ea199423e909b03c9005600a8a5a810303f404085cf23de099a040cf0d1ba2127a005c00b093d01ce65e8cbe8017002c01e84e680bf007c9bb40158d4a2ae2005cde116d2002424482ed1caa00547e48e35020203c40cc8a5b00163a8c7ae8da7062a059c09680c70ac237847e480a30792017c0398085010205cc2f9814914f634ba042c1730be6052453d8ca48103117c20a86c10da214140dd889680e7354c62d8073195d002e71a80f10762002c2e3845307c1002e0048de116d200547e48e550332296c71a80f10042007c8a1810101460f241768557174649c47ae8d5b1a82317418a800b1aaa0eec61c8123196201ce22f900301cd00c62a28543127100561d88021003e378401e80150b9e03ec4c98ee102e609aa015cd8313cd0056004827080172d54272891a801300240058f5d092d002e92b800b024238d424f400b86420026004801501fa002a00ad25704de002424b80f51b4d002e6d3849680130b6c2e083db07a6127c1ec800b02e605b400480430e5a437406388788013059c095803d001249c2005c49f0bf2395400581ad1a95002e2fb92570bf2002c00a935702fe1c5c9624015893e0b6c24b83d907b60022005c49f07b206ba004c16d017a0092002cce700120bb40028c2b00be2f240158015005233ac08183bb03f233b4189800b0c22015c72f8bc28017001461583bb0206017c5e4802919d60a9c00a800900560bb40fc8ced062633c467f8cc30016326c32b8dd9058a0d0c1a48c0f210a054404d87248013017c5e48ce7060e002408180051d2e30ac67383bb102e017c96940098016326c018800923bd00c6673805f060e2f22004c00919da0014615805f1792040c018802919d601cc67382a70016326c30786891da647aa039c009010a33b2004c02919d6339c02f8bc902060c0c08480090c1e184422b868900e630647d9933d19dd017e02f8ced002a00a467580051856040c6738035054e0bfc1a283bb058a1a2c34886890d1a0cbc2918081062e33c40008853082d02060028c2b19ce00a4675805f19da0d141dd82ff0102425c5604081800a0f1a02fc00b193648446738015062a017c3148cc30102001461580a500920eec0148ceb054e00d40368103010e030c3024087805233ac1538349000a30ac1dd8035010e0b2c052800b1936040c0d280c50c5a18d431c8607102207fc1f28cee810f001461580a5077600d4081810480bf00146158ce70776) (ReplayFast.packedGroup 6 0x4b8473f8e931482167c2cc8df503460834442814300ea4d8a164c4730a9614a46c781e92146276a070c2d3149612842fb8a4705923df47fd89c313b60c8c11d81751d8606dc382829b01c10b2616887330c1a0b4c2fb8a4709420b240ba884d01c10b26525832305910b46399860d05a228542fb8a4705a6292c4aa89c30652290419689f115d20b74502432d85a6292c2fb8a4705a228544e183291482145472a88d9042a05d2194c28d0e66183439786dd12aa3f844c481a3110a12c450242d185a6292c2fb8a470652270c7be87310dbe0b444f88fbf14823e0c46c42d18e621b7c2a28e3b144a0b4446c432992aa0ca489a8a4086530b4c52585f7148e15142d888d9044e3e74664856d13b60c8c382823b02ea06dc761432392aa0a2c91089da85a70b4c2f98a46863f469c4ed42f392aa0b760bf888485a717c452489db05a629042d5895511b2089c6b08ba902ea14fc97042d392aa276c2f88a4920fe37d438d872103461b741698a050e26262450a8e3b216243b2169d103156605d2166c72d1d2d0b2e07285d10ba616b45128f0d24e50b267ce88d8817b281405e82c9110902f62a18a4b0be2150c5258a05149222141658a2507da285485880bd13b50b2e2a18a4b0a82290c87b82df1c76285420387fd089e40fc3858a3285930b2423888d9044e15b438281b70a4e0cac85e42c9942a4adc16089550db635bc3778a3313b60b2c0a88a4a858f04e497542c5871242d41af42bf9f6a27da154c93f00622502153c4e51a350a8e1138cc0843717c453941058a8a138c86240e1a1d615b206bc279150d03561df83c70b460ea484e8bf8818b28f451782c51419030e11d9157109d030600a8340817b09e45d540b1817202c406187fe816302e405880b90bea0b2411c40b9817202f440380ab05921ffa05ec0b91c761f3c06b8805101202f41ba80c10ffe17e43fe926d07060dfc65c87f30fea20042878b8c818302f405c80d7100a3efc3f98383020902f605c80bd0ffe3efc10d40bd8f9e02e406b8805101202f44008cb91d5e3fb205ec0bd0a1e086a05ec0d7100a1f3c27888090ff216cc05c85bf0bf249b46dd853f230a05d423e84cf20661ff473385391c820aac0cb9269272a03549c4828b01820efc05e885e817303143ff80ab100e17e406287ff0fee02e43fa82c101ae201440487fd06fe20b440080e10fe103161518973018a1012151c7cf01ae201411388090546201c15491508547002415f40b981720a8c9bf880685470afc05cc0d7100a202415185c1058e0a9c6c387ff0f9e17e43fe87f101721fec21e8cb910020b7c2878da508fa134c137825524421f6a153c7cf058e0a8c06b880500121ffc27882a6858f35d415142a79012035c40281750fb604ec3e340098a2a0022151c34301ae201440380ab0ffe0a8c15342bf8bf20afa06bc5f7100e17ec06b85f7100e17ec16342bf8fee46dc3fc429f8a16395212ec2c108de136c49b86dd04b9086e2fc90f10ff904162fc87fc81ab1fe46fb87350dae16cc2ed845724da11848788fbf0ffe4a34400829f0ade14fc2a182bf02e903162fc8806818702ac058c5f1100d02ae2e880b10156035440440b18fb602c440280c30ba20312058c105101202c43ed8e650fe102c62e8819900e202c43fa41058ba20412058c0b1101204163ed80c5818a1fc2058c80709da041440085f50b561ff41bf80b11739041640381050ff61fc43e387db028e42e47a48198820b17d43fe837f100e13b410d8105057f1fc491787da843714fc2aa817508e23d8a06ac5f1100e035440081058bea06643fe823921d21fc410d87c681af1fe41f987fc8157201c06a880102ea11c40cc80010b5237ec083871b0e3206dc6c680d70a862014055850d0fe60afc3fb84d10f8d03560ba8471100e066483f871b0e3206dc6c680d51012152c06b40d582ea11c400085ab1b2a068c3ed80d51ac241dc2f640c5900e030408287f5018a200426e8f2d1bea1cac16081a308721fdc3898fd5059903160f98807260a459c402853f09da0312166c80709ba3cb439582c1059a3fb2082c071120e03948b08d830ff637ec29f843d0e3248bc3fe8d8d100217ec7fd880481c304140708804820b1f3c3ff84f1044e04140ba854322a615b440387050e0617e436e8d8d0ffa4adc49682d2820b1f3c3ff84f1044e158416e925b0ada1ff429f85f902090b7638287070e061b7438e8d8d1bf6201c2fc87fd0fb607cc0608f071bee4c0c169c7f9059b38ec3fb40e1859a1fcc07087ff057a0d0c2d48403020e1fdc98284d103621c4a166c50d01560382165ce65216e45fc0ba42c9a26a1f6a163ce3b04710b1677e8174855314fc2a288010a1637f475887f907da1fda153c7f307ee25cc71d87f885471fd41518f0d21da0e241af8e430fd10a8e78688010b560a8c2e987191b1a1c6c0db8e3b047215c41c4835f0bea0c9c4048f170a8a17840ba828b220e4bac7088041221203044a442a389f2138c27687f310023c343ff428f87be1f9425c8fca84cf14447a9426385220662112c9d113aa0fac4eb42158a9625bc92590588427166c2d18fe683ff08ec94b41fda3fa33420edcd1d19aa076c5f441f99db22f720d2c4a3265900562fd8015177e21ba0c0c263223a09e20bbc199111d005645685fb02ee10ac19a85f70302)) (q (ReplayFast.packedGroup 6 0x1c85890e88123001c04884ed09ea137408b814907da23da0a4c8f9022f045c4cc83ed02920ffc5b14117833228541f98116829306649828148822f2cac5979305130d02460038071017a44ac04883f31401024659185d30e3236340cc83ff142227544de90af14424d842f984d2800f066400380911c76139c08b8d7720c213a46fd87191b1a13e40a4894f13aa0cbc4de44f987fe02f2274c007012238ec0cc84e7022e35dc26744e79e5a0b045108a1520fe1c646c6819911fa26f41469215129e284c7a489d4822f38ec48e40919c7602f400380710122283c47e8071022e06641ff8aff15121374146872b087a2bec7a48aaa822f0ffc4bf409180e225340cc8d77017a001c0388a0f099e11f46fd87191b1a024421e8117227902464dd828d1b8a416421c853f1fb248bc5564007817a066404885f31c76408c00384d3833217445ca8337232e0dfc1ff8b9d1432088c6fa81a31f522752003c19900e202442f988fd0ba212248118007172a0cdc50485d31bea1c840d1860d13a644540f98fa9044615b429f8e0481230664811809100e226044d28f2d058238ec50a44cf89ea13b447044c586ae0d7c03b918289870ce40da44c18b6a2df225ec19913c912ee70b820889672e440dd8a988963384c10744af91fa223a256c28d196911ee1388a5b182e243406f8a8a8673008c24281f101f50bce01290d7253d08fe133887881f70ce429e40d781f608fc00f85cf01ad0a4e45987cc830306049758dcb09360bcc2f882790526352c24e900125e10a4e0c08dcb25d60a4c4a492bb1f850bce0c0849b05e61f5c0c08dcb09360bcc4a4849d0b42400488e42f381ee06042f58da70939060614b82f3030217c423b8d4b08ea11ec0d6827913290bce0c084750b42374488e4181895a06b400d85f105e6212c2e481c7030112b62f884ad05b60ebc2e483dd05b6481c1d785f102da482c6ae8e9723861f2442844ada39617244c98025031e0602255c7e301c50bce2e782df05e5128e01e831c892745ec2dd8b7e891b063c76a448b980233ec0ea8d248907064c0c890711b6912061e3803b0459119e06c8e4304d22cfa232d3030b220ef209bc13714b1118623e84b9163614da221c16d07bd10fe7e78ed087cb148428e854f1b21030e06183e5133a0f9489a80c307ca42c4443843f0bea222c21f800111222cec2fd888c87cb0f9444083ed10fe0f96221843f018617ec0008175264a0f9409144438bea10fe262843f033101f685f880f01a23abc03e443f8186352c1e380cf10f210fc0f79392887f3f5c43c40c3a6fe030c89a83f98ed202c2061c43f08861f741fc819905a6289c4ee83fb0185112e0d581ad15c110fe0ba8443087e0004225854322a6113e14d910c889728c41fd80aa888b45c48ab44438bea43b221fd0ed082b1744208c5fb066d0fe675785d1107217d498c83f9000210446fd87191b1a16a48a9829b1d6510462fd866e87f33abc41a43e58e7e37ea1f0c4ed14b50f667b68be2829b051c0a643d182ea000478143c5a3ea405a1e1cae702d644221c7c80f23c2010c116438781ca174a1c2c22724b5021e272808686db089c1b442ef8c7e02c210dc5f904350306060833a80bf0bbc2b440198032017a1b5c4bb1d3d0da62918f00856b0e9415a43678b3617ba1b2cb81202d0d861238070869312047b9433782462992191caf114bd09461288ad2863f120c58b42f390b6126a169c0e51bf50b2e120938a81c311cc77f40bd91b2038452082f302ea0b2452382cb1496150c169822709e202f42b689c30e0636348a040e185960bcc1648a4702ea292c0708a4308ea23641138f011492142424b42cb8be2038452185c505e605d41648a4705a628145248001033202f452084750b6e0b2c46c81a30e42089c332860d03c615cc2b681b920a214fc89842f3910a276c1698a0505e6285418f8a4105820384521847d12aa0b245238e7f25ea14fc19388d909e2089c2b684930e0a068c354902b180d0c7e18f895485e72554179831f14810bce179832317ce2922191c95505a6281417989f1057a0b2452384ef0be20c8c8d489da8647292c16982c90722291c502905112aa038452189c30b6a0a3435f853f245e0a646af42f38646255416480e114860bcc2fe432385a642c40708a4308fa0b2452385bf0be2143c52585d911b209bc278822706461a148b885a501de365c576853f24850b4e16988d8865f450482c832d9e3205d2169c2d30592291c0708a4309fa13c44f88f0d14810bce9b089da85a7276c16982f3110a0ca611d917685e70bcc520832900e22922194c5f105a50b76384905885a7292c1648a4712aa0b4c0ba888502fe04ec52042d38592255444289db00f6463a168c23104150b264aa80e114860b2498289da85930b242fb8c3d0bee0b44520886911090b462fb8a4901c2290c2688884859305d41648a4108e225540708a430be6292c2fb8a49000237ec7bb871b03461b740db82d1140a26a444242d186864c0c38984d114290b260708f0d1485038607082c91492236427285f7148d0b2627488d881c312841698a4b01c2292481087191b1a0b244e190591f4a14fc21c89db12aa06640f992e11cfe29042cf88fd00e23a2470242c9894203841698a4920421c6c0db8a4b059205d419191610a7e276c4aa823b03e6) (ReplayFast.packedGroup 6 0x1d32036c0670ea501ae36383b9084101a61dc875304ae01b403486c71ce21d4c354800302821c4c035850101d5095e03384e883f70504269876e80231d4c3b080110e3236340a081fb017a38ec1f9876a83f7000c0f981410ba238ec2fd85f50ed60cdc3bd85ad09ce0a2c14692210ebd0706001806900da38ec7a4876b235a1db2087d0d709ee0092008c0110ea61b1c3b18067084103ae3cc8f490f11019e00189070ec10046008875300da01a436387671ce20d0c033806b800605042db87130f523d243c7406786861b1c001876f084204e43b040118d521404363878b0842000c3ac8f490e85000e0018141033201a403681751cee1bdc37d871d0d9a0b4c1c380c31c7600442fa87a51ce2101c7d0885d0e7900460a084f90ecd000e0ba80030282066400886f70e3a0b4c1c387bd0b56030c3b881411e1a38ec3cb84030f4900460018141033200441da877a802300443b8877521061dba008c06d00d63f72001c06700221dc4001871b036e1aa40a0806b01d617b43ae85f50f6639e43a3817f0f3503ae2f9806d00d63f743df406780221dc40a0806b0f7217b42f987ba8023000c38d80110ede05040cc80eb00ce42e40a0819904763b1c1cd86c700d201b40878439085210943b6410f828206640db86e30a7e3a043b94067828206642e887f1021e3b1c13c8141033247347f88066821f2aa40a085d104f2019e034806700d631d46088161015e32746168e43021e2f42075c141052e0662008c141018617d40a08199038238ec8638140800705040cc85d1070e16ac06187710bea0044001823b01d607040fd9089187907ee0a089f308121ec20e0c14103022a0c3d883ff0f4103ae0a080eb0302149a075c7cb21122072008c5d11d5e2082001c14103320e1c2d587710b5a1744041801101160224034806b05ae000c74280eb038207ec63a8c7904ae09e416c8c4102020be20fdc1410886030a0e0c141000201b40358b1523d23432075c1410332030c1c385ab0b5a091c036806b038205a42218b15189a03ac66e41c182820664123800f011201a4036806700d6302463d8c6f162a21540e08c7718f231f499a8662800705040cc85c9000605a47f88aa902d609aa001cff105ae05040cc83870b561dc4061824703f64c7c0018b151f562e5a001c00f00060224034806d181631b463982010382320432d81cf0c110b5e6ef85f5028206641c385ab0ee2000406185ad00da01ac2f982d702d2110c1708b151a1a2fb47bc84b900820d9c8ea444382d2110a16bc141018606642e8800d011601a4036806700d631d46048c7b24922c5413c8c7718fa31e408080f705fe0b5c62045278e7610343d84509828249543b88dfb0a1235dc00045218be61d42284c1410b520b4c0a085d324aa136400087df0ee1140603680671d4d13a6363842180d201b421044e78bc23fec29f91670ee113760f9893488431d9c738876c876b0504036806b1cea0b4a0a0c7410ef217e40a0875286f749241aa8517072505063b0837b02820ed47f2806900ce01ac09f8c0926ea05740f9817d068247fc83343b5876a0504906814106f6108419e8c07234e48742988ff68843050421043b582820ed4210c13f18150ed61bd8141067a301c19c91a71cd50dee0a08761028e056c0b3900c869f056c0b38fb6828317c40a0429583e60a5414241418bee050403d837b076a137421089db00da019c29086a7069d1376034806d0f6e1ebc3cf85011cf238ec353900f0f4910860a0837b076a01ec05e806900d6108474781f3249231f4142816502e6319c22e8c7e884301b428487991e3a1e6a1dac06900da1ed43e087ad0f26108421e86cb0d9a1bc439a8fa50f0a08ec7a682871d260a2c1018837255649ac3b8437b828201ec1da839709ba1e743e084e713f20dec274828b051a1e147a6879289cf05041da807b072e13743c98141076a01ec1cb84dd0f8201d40368f4926be362c3df843905e6427c1d98771086a143c27344e980f60e5c03a806900d631f46468203040213a40b9935e89d313a40b9855889bb01d403d84dd00f6149c1bf87888a4f01a4036806b192631f41009239190632642b28c870bae325a26ecf4926be362c798843905e60ecc74d877b00da01ac26e879b0efa16d4146900689bb39e426e86a720361e0a1dac14100ea01ec036806b0f6a1edc1da89db1e924d7c79887b3269a150c2958e9b0de21e043999058876b10d41da83b305e6276a0a0c1410bee17c403d806d00ce04fc4ed85210d4e1e4c1a7c34f0f1114863c686c500d201b4210877a8a1301a40368067069e137435391ed0f55141626392f48a0301a403680670f821ebc3d3834f0d5a381a274c7930f2213743bd44e7a0f6492418d44dd80da019c0358e9d069d134e47e819900e202440a484d311fa0244003807109ba259c4bb85af09e60af42e98f2d0e42269430684d1134e2614462857289bb0244003894711fa122427384091832137c4be84d1051a25e426e872a89cf10e447e84e7081227444ba897c89cf102460c44d380e2253447e809100e206640a4c3bf022f0eac1d383a906721b9c012409180e2024450a8007158a06642448f2d080625dc26f8ae3260a2742048c3ff000e01c404884091581024620480070332122460c84df13a225c42739305159d001e05e88fd0122))) (q (q (ReplayFast.packedGroup 6 0x369a0ffc17723e900460bb8011092d07360bb84968023166400881cd08ea167c7d181ff0bee223a0ffc1ff033107362d0801105b20a0a008c5a108ea16642cf852f0be605dc5c285fb229217dc217855f0522098c0e6801082ef08fc22584cd02ee08ec24a81ad03562c9c8fc84a30a22144c2fd933915b105de22585130c52112c251850702ee06ac13381c7210a144413885130a0e17ec1c984211d5a215c5af44e79e7e2eea266c50702ee112c0d58267038e128c24a81ad0a2614442fd908507260cf42108291047637c40ff8b27160a2f2a251c177089608fc8d3908517fd05de2258fff02ee112c24a857482ef05fc43c8177094602ac0bf85070be608ec23144a38a2205fc447417782fe21e4631851102fe05da23dc9cd0376238a231c7191b1a1c6c0db888911223b0c445444f82c2402a225c5110b6e099c447444981ca3ff405e843d13b10d4e50c8a0908920d4c1dec6b9073e29341de80bf0d8e17e452d84070162256444489df20ca060c0a1813502be39c488d8075064e14140ba4353941211245268a1905821aa405e891d14b617dc52c837f22ba0d4c4ac89df02ea01bc8c744499432112405e891d07d20ff452d8a29001227d2224c5fb14b2256444489df234e17d42fc817514ba296c816844f06d10be6399860d12d10b660a190491d5106f61ed847504760d9c61a8b26815b15142ed84db08de091c17c80ad020a37d48b08721037a1bac306865d1efe430c1b180a105b110ae22d8cb6884b27548d3887e8843066423d43f78bf602121f2d09907b706ac87d43679e1a0d9c4a883f712950d9e1b38475089612721dac387088223541b681752442275a1c3c8d706da05d491089d886cf3c3441240ab870e16b405580c305f2254473289d685f302ac0728dfb070e16b451840ab9c7602aa11cc5d1010902ae1b3823905f202ac1b390c705be114c81f43678bea02aa17cc0ab0bea02ac1c385ab1066423c4ef418188122852055c36701ca37ec00680e51bf60b7c1f2840701560ebc905880881570e1c0728f0d07ca101c6fd83db030216342c580ab076a2d1c17c85890e2620ac03a86bb017e4d7217cc0e51bf606041ed80ab076a0e1c2d382df1912009474281ef05f10ed616f844d207d02ae0d180e51bf60f6c1da8a3f07ca101c0c083870b1a162c210848f0db61b1405582df003240fc21c89e7083e118c09a84a305e5108678680e51bf629521f2c0e51bf628821edc0e51bf641821dac0e51bf62174338883a830306040728dfb12c10d9e0729020830317d41b385d112f6060404243678bf617cc072836701860e1c2d585ad1bf62b0c55e914516ee14342a78dbf27250d9e2f98e3b01ca0e1c2d58dfb0ba22be442c8b4f01ee143416f90ac85f32ac420387f08007000c32f42e38006204a046c00301190b660018eea802f000c00b42d780061802169c0030c550ade001860284af26d411388c8849748d41f2422b8b9a156c26641fba1fa46d20f2d16714b5070689082df1b8e3ed20dfd2ed02830af47ba41398a2a125c2cc85d881d7176c2f88a3e81cf28fc2f8808a81bf17d4269408b947a022c1ff83f3142638ec511408b8bea02f2024c2ab0566135a013c0491aae018401d802700ca3f7c69f8c370776040460e808b023a316c408863b1bb23e2c0b08c8a81173074657845b1c950126030803b003a0194024808b1a8e0b8c1ed817d0259022e030803b186e34fc1dd82f1078e27aa024c00300c200ec61b8d3f0c52334c013801d00360194080808b1a8e0b8c1ed82e52286316c7b48943009202941dd87251146001444f862d03120adc2ff408b80ca018400d8d3f007630dc9c98ba081132a5406f89248107355c2538d4480db050c4a2406ba0b62f3a034c17f1e2a24ac75540679e5e3bea023c4e521b1004641e8cf914b5003e025804703c900368df89fc800700340a080110e36000c1c385ad0bea02f41ff8066801b0504008871b00d2000e008871b00060504006800f0b5e174c26c84e30ee211f424b800d0282003c008871b0b5e174c271877109da1d8439780030eb64d84917908b0f79003e035874a801b01ac3a5806b0ec20044397800300da0a3482c8fa50a7e003407592e10e91003600886810cf6000c2918083001e003404580890a9a1bf433f863d0cba19e40df824b079a039c085822b054103ae0a080110e3641fc3a7406d80d62384290806b80221c6c001814124aa1dc4035806d0b5e174c27a84ff01d61ef414f879681d70504008871b00da16bc2e984ff09ea000c92a877108fa1d8439790590a7e39fc3ab829f0eb501b6036806b0282004438d87870f0a14242fd877f07e61e02036c06b0282004438d84fb251e37ec3c3406b8282004438d92550ee21d84001936100d64a3c3aa406b8be60504014876080cf1d9c71d876a80231d8403380110ece050447e87530d8e0702008c7530022000c0a08e6500d30b4c3bd40678ea601ac033806d00d2000c3a980eb08ee06b40d5874122da17a42f392351d2215ac101842b238a0572075c0eb0d52095a075c06d0bea01a43a980031cca04e40fd406d80d21d4c354800300d601b40758f4902721d8c280874481d701b435480eb04af1e3c280878881d701a43a981ad03564cdc075825708921d0212bd069028103ae0088141210617ec3b8925507fe) (ReplayFast.packedGroup 6 0x253a06fc8fd2162037c1b580711c7609ca06fc1bf06d613cc06f845d1bf61c6c36e87210c1a1aa426982bd250611b40cc85fb2152040a06fc0df06d5117671d882286d7221c1b5840b9c7606fc85887d086d706fc2018a16858f241c16341e386d63c7a075c3fd037d000e0f18a2301d606fc00185f907e202f20f1c0eb037e000c441840b1b82078a205c003016217e40758393837e102c05e40eb81d628d40018009144603ac51a80031f7e284c22e82f987d202f20f1ca130bf20ff405e40eb8006452c46b81e31382000c0758a3f09e20e4c4b487050e061b746c689d908ba02f456e8a2305f246a44a942f9800603ac51f888302ea038c09d8f231c760be4501445d8bf2000a1c9c00301d628fc2a181750a8a28dc29f8953245e27620f1c1e312a50c8e2a1817483c7078c51d88d7000603ac51f828d1f3a085429f8543146e29f44ec42f98582284a10ac2f920b1078e2fb8002813f138410a408b881606fa001c003011628fa001c00303c628f404f81991106135c51a400383c628f404f81990006220c98e899e83c728f404f83930005027e4ec800303c6027c291801106450e1e03d823b23e23c54258813f05224ba2191c23b147a02ac38c8d8d0e3606dc04f8ec3146e28d404f8a3d01561c6c0db86dd01ca000c44184d10eca284c95b8a0283c7027c29180031106461c4b6409f813e254a067c07b019e35ac0df82f5268212c428e80650afe1f62073c28b2141027e4ec800fa35205d2001c00302ea039c51d8a3d0006066405587191b1a16a4759828b147a254c00183870331000e46b8527147a14040f18883000628fc2db81a3138216bc7018953037206ec0bf8323146d000e28081e31106000c53891a712c9000e2938227147a13ec6fd87230d0e1c84332800f0e3236342d4828d20b23e9415085470a922e7422e809f011a0fec00145278a02268444191a713c5140651d8a350a4e140451e81e309a613b47d085f50ba628fc38c8d8d044e23b482c8f7d0a7e14a2293ca3d146a13b40f18a350a4e0212294c8fb245e24a2293ca3d09a617d451f81051f422ea429f8527245e28da293ca3d09a63e842e987230d0e1c646c68b9d06ea29c41468fa5054210e499541e383c628d4441895309af469c4ec41e3891202140f18a3d1476149c04884d7147d149e0f181a3110640940a444d7947a02b40d180ab0e4218340728a371e2607cc4ec41e3891228f405587210c1a19940728883010a149c51b88d71476173423e8227269e15cc0f1853f06ea06e429b84d71ec22c6a293cdf5147914860dc93728a2308ec14890ba83cb14fc2a281e48a1302143e293928a0b243c23b83a520f23caa280c8c3134113de28c87e0858b0b141e344f583ea090483882d889c7091c47e44cd89c61a0a25ec13b16c10bfe17f81be87c300fc809436f89b60f82169c36f05a62912210c857037d0b4e34f82d2865f2a7c2a28a9c80cf019c77a41bf837e17e44f88c1913fa252c19789d1235221ec0df85f702ea13344f7894b097a27cc4fc90cf13d2108409d44bd897a13d44fa44cd837e17c40df84f7207a133227bc9f3119e0cbc0df89fd017a21ec2fb89f909e2274411d8147050e07a44a58f4902ea04ec87089e889eb40f40df44df887a137a197c963119e26e42da828d099a06fc4a589d110f613d44f991f3065b0cbc27887330c1a4dac196896889eb06fc2fb817f234e27e40fd817509d3089c71e44cd93ea12f627484bd1296258c4fc84cd119d12f64dc84e913f212f44b144e98bee06fa26fc39f1de113362a28f9d044e0a2c4e892210476011c0ba44bd851a3e9c467442189e2233a0fec1fd19a906fe4a581bf13a246a443d81bf129627448d389fb0842137a0dfc96310f627ec25e819901561c6c0db86dd000205d42388f03034627440df89a916c106fe4fd89d1097a066405587191b1a1c6c0db817504763b0c4fa86dd00023c8c2d487210c1a27a40df924f09a227e225ec17510f627444fd84bd099a27cc008819909ee13a427a44f78b6e06b40d58091095e11e45bc44f593f612f40618e3b15f113a64fd84bd099a27cc00889f902fe00046fd87210c1a445c0fdc1fb01791336439896a897b27ec0ba85fb13f217d4467836d13f907fe2a181fe80d307cc03440cf819e442a257cc350122172471d849d06ce06ac28f8d8923ea436a24fc51f16c907fe37b873122f905de0bb8e5503fd10864f983938bf6134a128c35725250246048823f072606642108879208209448af444b8a3e125a210c0910842112c2aa886f25c221e2225c421012217d40cc8d4b037a21e2210c09107260664055871b036e222c443887908e242dc0f485290a7e2114371439381220e4c131c26310dd0e4e2e88091095d0b6612084f681230b642f9809106520e4c09f8199172617440428421261642aa210c5d1010a066423b911287270b642f980910652174404285b71b9e39bc1c981471b6a4c2c012439385b217cc04883290ba2021413881991caa39840028323128e25640dd88bc8653066414ac13f0529024604882d9033225242fa84f9084902462fa82d90122277216cc5f5065224620c0c4030301099e1ff89d484c7399443c423f8bea171c2de826483ff004425e41cd90f200460bb91ef23f205dc008849e816b05bc05a4011802207fc5e581cd01f2)) (q (ReplayFast.packedGroup 6 0x476c6984007800e1322027ceaf009e01cc0648f4500ee3d0c065807b01c644040b582d88197057c8698165220101de03b813f02b903260278073015f3abc17a80d3004602bc86981f507860b62057c07b02a60b640714073809e42c48ca83c707122e0c06584c5015e0b62027c04f078e0b141df8b830fce0eac305404f9d5e38ec027845500f201cc41e80c904ee0a4c0c28cac81934e4c3f3887480e701e4039407d89c62a5c1f98a90809f01e42fa804f00e7066427a939300f2001c71d83c104ee06141df822d0b3e120431f80731e660f1a039c4e31019013e027807301aa01e445c8f0d039209d452d847b000901ce0278073071e22e2039c04f00fa294a027c48900e602c41e390bf102a03240278084819301cc1df85a30162167c1e380d1019212245ae85510a1101ce07981010902122403940f381e64d8443a40f38be604042448eaf045a2d6c04240799d5e01e4103886e80f303cc03c8fbf04f2084a03cc207078e0efc2d18079029e059412940799c7603cc103807907120e2c12584550fb60944001425385062522128c23312c22554480843d19420fd41b9424b8be20212109cf0d077e084c8f0420780f20f1c079838b03ee08b411883e083ef01ec17a8197846212c20c9c0bd07e6275a03cc19306be01e47b080f30459064e0c991951a95064e1df819706ae0ccc079835f1c8638ec2cf81930a71065e0cb83c683e30a440fb4197877e0d7c01f83570a6a14cc19980f31c8638ec6c487e9032e28ac49040f3a1620f1c06483bf01a2166c2d1824b229e03cc0fa81f110e103ce12580f306be0f1c06890bf019242c471d8d0f0242379c0c9c31d1c020c92079c3c701920efc2cf824b01a2166c2d1914f216203cc85a835526e103ce1e390bf2162081c0c9824b078e032406883bf0b36168c8a781911a1e063c1c581b11e1a03cc2ae829704d5081e125838b078e03241df859f01a2166c2d1914f093a081c0f8819701e6021413688de840f453c0d08e85175e08c45ab820704da0212125d0b102420efc2d1859b078e0344757916525e506be85f8bf8833742fc75790b11c763c448694193902a21e2090d0bf078e205412f4073a17e38ec79387e907161462027c0c11c6500ae87f891880330064015819b024236849188127078e039405587210cca013c2e88337034601cc1f6819310ba00f49a281590a22057c22189491c2201ec58d8e49098501ce03988d2824348c400c92eb03361744015805b0252049c0908085078e06bc1c4902508d611348818898835f4bac2e88085078e17d419b871320ca04fc8e9813525d602ac38d86c700060ce44ee89d313aa279c05683bd073e413420f816b0769066e01580bd081a02c409383c70ba202442fe419391aa01ce11381e68057006401580b100b6049c79e85fb017a0fcc1ff807303260f1c895419383261c4c85891a91231064e05e83ff078e4d5443f4073a02e06c40da819113264d04242853d246614fc8398073078e0cd42248a2080e706d424281b1202e130c8fb8ea5142100ae20685fb0179006691880c300560e9404883ad00060ec41d7839b0032002c1e480ab0e361b1c36e80e5020203dc02d8129024e05d403983df0872064c791831b033628841dd841f1d96308a0cdc3ad00060e942cf87191b1a1c6c2e890d124a63d9419b853f071644941a9419381561c646c68a5524a600941a48a4c80e70c541e9846b00e602f2015c0190186002c2e79231241603dc02d81271d1638bc16d8e97087202444c985a5090e066c88e828b052200aa00cc0c3062e00642cf920b24610066055871b0d8e0c640618317035e0e6c1d283ad246204a409380f707be10e41d7834101220064125849d00b6174460981930386146412885831245092e00183590e26447c20f4193862e4c545b940198032013c05587210cca1c6c36e80e5034637841e88b730516360c52a88e51d462f2c0c941af8b9e094c2d24133835e11a40994245857644b20d7c0df12e5064e7f481e681bf040c31480de8283064407d40df835e064c08180df001a17440cc8e550a3e050461493570585050672a8b311cde09cc0a041af820600340d78199048a0f1c1a384f50de509160818193001a0d1c438407d8fda01f20d7c1af02060efc757859f0752066407d819115c106be1f38102832742c4006819908ee0b3408180df0ba239540d7801b003e008c0c881930a3e092c07d84b71ae506be0068e3b0332395412285d104ee040c0df81af1b1200f47bd41af85ca040c7cc81ae85cb06640a482cd801a040c06f85d1093e18a4138800d020606645b2817f037e39bc6e78f7b04e735fc6d983a5059909166bf82e8844b02446fd8a8d0ba5040e821800c81bf037c0df85fb0301037e00681990206141c06f8477093a373c17281bf0c520f1c23b8f331c1e2fdc91a4141837e09d47bd4103801a39540cc40df801a17440bb400d837e100c06f89bd0ba206fc1b58103001a037c03882770122134c146814113fe34a414c85fb00520e541be8d3a8207037c0df810301be06641b588fd037e09cc06680c7098e13cc038800d1bf61c646c689bf20b2050429f8f2d268239fc4ef8225048a2a02006c0df01220032139c4d311fa060c0818ebb02be01bc4df840309a617ec27985af0ba61c6c354814113fe39b450e41038806) (ReplayFast.packedGroup 6 0x55a007c00f09a617ec2678019001e134c2fd8071005200640488071141e00fc00c800f033223f40a080711bf61c6c36380951e92486400183271cb239c4220813501a6280204ac019001e01c4535800f003201c426985fb0122122409588f4807f0064007814109a606642fd809100e22a245818b072346151429f8aff245e2aaa00cc00f0282066426985fb012200647a885a11cfe14fc04a803f044a1c8438c860d1b1a28748238a210536438a04ac00f09a617ec267800f11fa06640a080191e92000c1cf82c124320c9c20380e90e361aa436382e706a20d3421180951c8d006600784d30bf60244244801914da2abc09588f6807f003c26985fb099d006600788fd09a60b042fd80910ba2279c4f185a909da174c203871b0fe20b9c0c180bf1129003e03881410912003c01f80ad07da101c8d487f10032275a083c07113a502b6038800f0156024401f80ad0e3a274c11d81750052283c073c5a903fd00a601489d2815b02ac38d86dd01ca4c0c2c582c1020d00fe01f8071001e2c0c5558091160e02b457f85a901561c740a0823b03fe2c0491080e7245d00fe0078a1d10fe27540c9803f000605d404880ab0e3606dc0a88a20807f27540c9823b012202ac38d81b70d8e1b740728197007e1e8c5a984711e460cac77d8037057207a40f582870746432a01fc0ab0e42183438d80e5007e05d20cbc00f13aa064c11d80ab0e42183438d86dd01ca024424485d11e06123c75a8b4916a611b42c59157165a245c9a785211c05003e2fd80e501561c6c36e819703463c0c0a0800f1231065e2fd814100e21c4c055871d123208ec8d48197017a05d40e183ff0392430400141c9847602ac38d81b71c6e40620e1c71b036e27fc91383e9000638dc500419781224182067cf03111501c6067819700e2064c43c40cf8282122403d80cf0bf640949aa814d8462010c70a40cf8282065c03885d1017a070c2ed814d0bfa0a2c9108267028212242e880ce838702f40a08197091217441ff81c30bfa2884067c4d1019d070e048800717cd065e03880ab0e361b741e881a3036e05d40a0847101ca26a40cb8123167606ce44881af8122066e71d80c2832f17cc0cb807101561c6c36e83d1034606dc0ba814108e226a40cd801510f1066e05e80ab000621e411d8891244e10f443f90c91e09065e03880ab0e361b741e881a3036e05d40a0847101ca26a439085d1082217d4306835d1121064e8d48140829b02ac38c8d8d01ca45846e4901d0a7e05320bdc42f0005057e7db800282af20a41fd8b0a8283050424485d107ed05068958157133a0fe443789490bea46040a0800282af38ec4a883f312a905064b0815702be05046fd415f89da05762fd895c82af21bc4a484d312aa038c07280ab0476407421e915705163c144a882830736173c0a18e8726c505064a48e3b088a2542095d28f0e3a0d840ab85d1010a04ac0a0415791fe13b443e4141848e174413882991666279a095c2470ba21c1c0cc84d90a3204ac19b814124d23c4a0a0c24704e20a644f388cd051a08c4666412b8b5e174c38d86dd048e174413882990e621c1c0cc81a313ba279c19b89d3119a3b8c247828d044e15cc1a58f070366305207bc00707ce2b840118485028103a604885d31bf63faa00cc019037e0574015ce3b030100660ab815d01ee173c71d8091003204ac07480cd00563b7416f8e2f209a264c1ef83ad03863e32015c15d1c7600aa074c5030e2500662e8815701ca38ec00c80f7048e0f24080905f20fa03341188b510a32316c6578d1b01d2027431e864f02f60a7422d8d3302e6355a0aec0f702ae02ac38d86b90dba039471d8bc5089a0e5481f82df062a43fc09580bf13ba275423289d282af05f443c81570476113a0abc17d11f9053649e80028027082c0098156827b0fac0df41099eb6000a079d1d1070d03560f992f50a7611f42ae40d389d63a3c7498b1b23b103460008ffc819728740649105047606ac0f7900121a9032611d83e51d8d02be2fb8390811334f469c841b190901e611389b080ef2ed420d8bf080e7200c18e81be80bb0ea423f929c809f07a40a6403f836e1b742388c211e45001e003804f0be200fa027c5f9000d00fe03c803f216209bc0038079007e013c14c8e3b21620f041e380d30bee01740fb87db027a29bc1fa8a72809f02bc1e3403f800e0efc1d4859b078e00fc068804f174a176443c80d5102a47fc979837b0335013e00383c7007e17dc71d83bf0752168c2cf859b024e013c793887901aa41cc40a8faf13ed013e2eb8006807f12040c280791c760f0413782ee800f38ec027803f0326001c027889c807f001c1e3803f035e01cc95d82c480e7013c1c4800708ae01e471d83b905da04042fd85f5053213dc13884a123b634bc69488fd082e1af434686950c2a1c440848d2b17ba0c5c75c8d32807f0f1c5c1803f045a001e02780791c7642c41e08007078e2e0c13b81550bea0a6403991db194a314408587f080e70f1c1c490b11c763c346f187e8800f42c40278eaf00f238ec03b84550112001c039408980ee3abc71d845505ea01e485883c1009e3c3440f849d04ea063c71a87e9206a032441e8a5b18b235141e7808881931fc420680bc80e70a6403940778be60bd403b807b032d01de0278948800f001c41e407384ee)))) (q (q (q (ReplayFast.packedGroup 6 0xa2c910889a809f0004437804f00db128c72a404f80560004437800b09ba21e2015c8fd04c60002014c227135d002e014800108fa00ac04a806d25ea0ccc027800b001e0dac8818f511f9e168c2ce90d7227616249aa807c80db000404a847d260a07cc8dc800f0016405c6db8f49110d013e0008095245e14fc0f9847d25ea4c14027800b001e00ac1b585cb05be01b40408bcd21ce090c25d84d9044646e489d90170f8636dc75088b7218a22ea036c00108fa025497a800b001e0dac199806d0b12435c7a8406d800202549829069009f0004005800f00560dac048912f000e3cec5cf8eaf08c100ae015823b012900ae005804f047200ac00580010bf6173423e85a5251617cc193839b01561c6c363800f00da03bc03c8002809f002c02780008103169497a808123c90256007800b13b9020697a81f3211901e6264841c80db003c594402b800200ac005804f801e46a44ee402b800211f4005901f1e5217342d2839b0ba200ac1fb800f134500ae000847d00060244055800b001e317c4d54029817e002e000847d2106002c1b385cd121e3c3401485b7005645542d28f2917963a6407d8ff91c1e00f41ca80728057002c1b380011e1a11f42d1823b0056264c170920b037e103c3f8402b847630d44a4402980160d9c000802b1e1a11f4014804f003630d424e8041007a010c1af806d0b4635a44b9406d9caa03f478685cd00da4a9c25f8b8880db07c491a8173051d013e000800b06ce4bac487847d009e08f44c991831685013e72a85cd08fa16945408191246a12e407e931519c100ae1b38f0d005606fa014c2b50a09002e78681bf01be060400c8f0d037e13fc00081e321061744138800b004e08c45e1400b9e1a037c0df90830002006427f8403044a1c8433285d104e2002c0d18231009e48d425c82fd03ce00a494d404f81be06fc00c84030ba209c40c880291c1e1bcc94d803d02662f5a014c0df037e100c21280008017126c0814001801617440008029009e352c00880bd10d2099a027c00b000200a40e68d4a801706bc83480018016013c0008029035e05fc448404f800200a40d781990016013c0de89e6809f06bc0368199000217ec055871b036e298c5338a5d1e2e3afc44889e7064e013a036c1990052000c00085fb035e00642e880ab0e3606dc036836700f20cdc0ba913914b901e65908b25163a089c6b0406d805216dc00581ad035600040d98001035e00a42e889e7047606f47c280d7018e01b2005c001035e2582000c001001621ba000c00b10f20664014800b000237ec0d7823b037a118a005c0290bf6006403c8199001606fc06889e30806032a005c0790052066407385b70ba2030c0d681ab012a002c24a91cb17960cf48ac400b810247bc005827903062cf47c2407981d2057401485b70346006407885fb0b5201e47018105037226b45b4836681e305741b6801881d3039c0ae801906da06fc0008dfb0e42183400c82a31305039e073802902fe00641b6895a81cf00a42fd80f0815b001c06f4029805202b2072d27f000500a60d7800f14aa0064014812301a30db40ba40298bf600a205fc00f12ad00a60cc81af01a200a405f80e5015608ec38c8d8d01d2039c0018f6f028e0a2c74a890481d3003c52a40e78e3a003c21e91570d92449c0738e3b16120cac5b740e796820cac57e40e5833208ec07940d1801e2aea05fc00f148102b600788868053003c4ee4019917a00644668029017e469c1f980ad1caa144c28584dd012238ec43240ad817e233400c91a7015a21b40488e6501bd02fe0cd8553005102b600c88cd005202b407280e7058e00040088dfb11c21c8430680d101d22f3c05f810708b2445a083c917000e242a074c0ad119a006407382c70022238407285db0062150c07440d1919a006405680e7058e00046fd87191b1a004447080e50bb60344868803101d3245c78680c901bd039e00c80ad0bb623340148003087a039c00880d10062102478681be81cf000c21e92e10a7e2c347fe40e587fe00a2056c02907fe00642db88cd0052115c2e8886111a6038c06788690006238421e80ad209e06fc14f88dc819f051c03840bf837e02b6204802990c2003c46d88d90bf6238445e85f5119a469c01480ab0e32363447281750b523acc14d8368812b06b40d5817f028a111c12c4071a6161c7a014c8bd0332006443091a71199006646d800f828201c400780950b3e0ea41d38019005202b407280ab0e361b7403880190e26068c0674019817e068c04a8141001e00642cd8071074e168c08b833f015a03941d2859f0412083403a8d8903423a1480085f30bf6160c2be845502ea2bb45d6401983d2006405680ab001e02541d38003028201c408b871b036e039c238817481cf3bec0ba40bf812a003c0a08071022e02b4055871b0dba0f42056c00f012a01c40a08199022e23f204ac3bf001d00a66db88788033041c038800f028238ec00c84ed00520664055823b0e361c8438e86dd0d8e025478180e703461c4c50790b926da04d400186e10a7e1b8c21c8dc3140102560ba80298282003c0388193029223f200cc01900e217cc0144019803201c4507403f874e4bda00cc107001e38ec0618019001e050401f92210516363c29f8cfd1cfd00fe20a84d2803301c40078e3b01ca134c47e85fb2162) (ReplayFast.packedGroup 6 0x3afc03580bc801b003419b807d002202fc03e400d80fa004c04080670006158400a8001018202fc0388175001a3ae42ca40138056158400a800100fa02fc009817480cf019c040808d00fa05d404a8067010200ac2b080150002006425e84ef00ea06fc03880c5010a16cc1ce80aa818b19c42fe409580ce0204015801500020dbc046817502760062046c335120e3f94067406788320d0c046806700f9023603e802b01a2151400a800106de020404a80c1017e01c4065817504ba20b46f6898d1e120dfc1bb838104320232060c0810056158400a8001017e05d400684711c76021487a80ad9d5e000a033ceaf00560054000808100e202fc0ba856100ce02b40df80c10ce202f41bf8ccb001d030603880850b660e7400c80ab88e2054437b86f10dd21ccc11a927f1d65019e29f922f001900560158015010201f40628337015611d405f8175001a034c03c823b018203241ed807100ce000c99b8f29035a126c09e808480cf003c1958f0d00ce06fc7858fd10489034e23a84970b6a0cdc04084d90a1606fc1be828d0d7d031603e8011235205da055c0d100fa00ac2b084dd02ea003c2a285610156021c023823b00f1030e23985b101c20cac1cf86f722c640ec37a40c188ea17346dc406789b213947c080d0802b05fc00c401380323ae425e4011803217cc01580130bf602f400a807101822bbc0018011050a0a0409a823b236201e2008c01301822bbc00185f30bf6005403884ab017a05d4008800108e200ac0f4806700f216d414684df1bf208d409a92e880cf004c0608aef000617cc2fd801500e202f40ba8011000211c40158f4d070e04d403380808183004c2fd84ab02ea004400084710be600ac19380c10a5e0acc155843902da427c1418f4d01a2167403c90570b6a348a05fc1f3017e0cdc00991a5003102fe00c8561018602fc14a832701a9030e06182950055030e38291a7000207cc0738969001d02fe05f80030ac207cc363829500562bcc0428e3b00e239c409a91bb01a502fe7a48018815b13bc1be802b1e161c0c6c682bd206e05d4056828b20b201f49108078815b13bc1be92510b161afa03ac007037e2cdc7de406f850a051c00c406d924e0a34475406986360bec0df403f8fb206fa009c5f3007e004c2fd801480270a4401f806902e6004c0368f491c624862036d085156d004e01f801300d2301c83985a104f614f47db8177201101a60348018807f17cc05680191e92004c056920101a201b4975800108de083401f85fb051602fc03a931120e62c6c5c5806e815b004c036820d007e004405680c5067a006403a8291000641cc13885a102d605cc86b915901860222062d07304f605cc82a40ad802602b483981730b4609ec2978436815b17ec2f98013051600440ba800108e241cc037c235047601bc015406d8be600fc00985fb051602b4036802b2402034400081a308de032c05e849100321b6c7a48d8d2556000a056c011003202b40a38db5261606d2056c03f034605d40088001000602b409a807101020e7c6de40ad8032004c0b28287015a01d45ac40bf8486471a056c011048206d2037c003017e02b406b8ef0807f059400c816b26e9004e009820104fa05940744013802603bc001401383e60314008803f037e07bc0b28019000205d40f48013041e01bc06f8080818b09f40b280c481df07cc13e8173120903a60ad801881bf11c41958efb057a3a32062d375003100fe00c803f03e600440f7816500260a4459a8271250a003a009c203036a010c009403f8a1a3bbc068829104e2037c0024015803238ec01f807d002a11542978fe4807f01f4040803f1c7603a400082c902ea11c404280d7018a051c7ea8ea524060d3c0b98155016209dc1428179194a3ba414d8c9e818b05d400180bf07420cac72e8235018900fe03e80e902ea000423880ef1c7608ec01f80bf018b000c0ba80c50056020436586cd0b660cac37887350bc63b0429640ef9c760212074c869039900060008a5281cf00040f240df800211ea06bc0010925031600080c481a3000452d40cf80022272065c0012561030e0008ac6817f000441e40ad800245d2055c0012365026e000895e812b00043bb40918002104a042c001145d02060008a0c80fb00044f2407980022732038c001143d00ae0008a6880330004447400f8002238a006c00114d20c8c19b400ba382000a000c00b00e2003c2db81ab000211dc61a8ae08017002c00689d4801701e4015800d001600644ef89e7044e041203cc00d00f2278a007c00f001a2772038c00d129100ae0068949005602440008071015a0522038c02b012201c400780010be6102c2e88477095d01c601580010122001c0a4400d80560004038800d1cca0ca2006c00d000200ac03880910be6174404292eb019e03da038c02b000201f497591a7027e01c203ec0bf001a00ac00081f300fa02048398f4900d2168497a8e7f163615e42bf831a810307cc78a8fa901363d24261407d8ba2002c499800f0a3201f40e5801904e22934787832f0aba356a03ec001235202fa027c43d14290036015804f0a220032027c02b001600042e8847721e6112a015c00f009e00ac091808100fa289a040c02b024617ec1f980bc80fb38ec50b80798bf613e2015c00f0056013c52a800b149a23f44378001099a)) (q (ReplayFast.packedGroup 6 0x62401980bf01d20c5c69d8be3006e00b40d38610802f000405f801702d200cc2878515027e23842f888e518ae010447888eb11e60f341e78bee8083000409f80bf0066143c0078017117a40040b582488067000409f800f017e354c2fc925700822e942ec80330b321262020c13f001e333c0ee810a801f00042fb8001017e2e9400085f1002e003c051804102d20f7a020c001001e38ec05f85c100b6354c28a8fcf002e0c5c69d8be3008206d46d583d700a6036c8918fee80a703a409780b0808300bc05f83c901d201040218c1b1866023c1dd8053049e0242051c16d002d003e00b816901d202c400080bf00b6354c28a80a71f9a005c65d81b503220654007816d1aa1003e0028c57079a15745148d550a72028c0dd800e8147028c11b8a92814f00042e180a7197637bc0da818f11bd029e00085c301d204147f3405b800213649838365002e05a47e68c57000a000426c925705d6350c2538144802f000405f80f3174a005c92b8d53227e016c1b28fcd000a027468b81d705d6350c25388dc813b49bc000405b800202fc07980170bb2166489f85f91aa6495c5d285f7199e126401981d3019100ce47080e70fa9005e00085f7002e08cc68b931b12b9005e0008033017e17c45d285f7002e34247778005006a033c00080bf0be223942fb88e1174a015e2a288dc806b015c6674017800200cc66785f7002e00d40028057839e042a01ac001006602fc5d285f72001005e0008033017e2e942fb80172002001200bc001017e17c447285f711c200cc667818b09b2321c074804b006a183c32a802d17c60c5c0538d3b1a8600dc15281a9131e005c9a5928c805b00b402b4033800202fc28a84d90be217dc07490171f9e06c402d8025030e06440c78d09000a00cc5f1811111c2239401a860f00b23bdc04c8c1b040a345a01ac6670cb23f8c9a184c11bad00ce00080bf0a2a3f3c80b805b004a063c002804b032234240c381b1190e0c5c69d8d43054a029c01982b705ae19ac34b8fe3148a02a2019cc8701e6085c0748033006a306c6198205023209a468b8c57195602747048a39015334bc0b98d50814f02a4053810c822300042fb90a5021708c468b405b817e03cc643805b0082010c5f18d3b183630cc047862e81e703a405840cf8aba355205fc0010bee033c7ef86291c4e000405f85f91b4a17dc11989551a2e03ac00a88bf1c760dca05fc0cf259602fc6a140cf97c6033c69d40bf817e34ea074c0f301d22f8a079c0f31956042c088810d98ae38ac61940f38202040c1348e4326ba0612074c115195604340b18c5681a7030457b40d1938a272c41689c68193072c00240c5834a03ca04dc02f00a901de2f880008033026c06980770192031400c8bb6819335b420d8c8e80ef0344064807681a7034c06880c917e9034e60080c51ae1026e0748c9101a6026a0bbd03d0001057647588ef07d223a20adcc5d079a35620abc0051ebe0f34629415594522a3c5b38b6b1f4e247a0a8c43b07d22d146ac414f997229e20a5c227154d05262ee8d18828f2ec45f08093028b0f3c5144141829e061209fc5f7000104ce5e980cf1a2504ae000850f2331048e1fa83ef1429041e2ab831f05d502be0008fbf015d041611d87f0820717e400040fb9d3203bc822807481ef24449c540f39452110457540f1a5c61f1a077c33b00e9030e03783568137325c6c0841b1af901f605e84ad10ed00665fe841b1801000603e80010135002e005800300320bca018c0130062000a027c32b0186013c84f4079805601e2074cc0517e62ee2073c4db11b9038607088f3154213c454d40e181c213942708a9c81c3238426d88f081bf310c20d8c5880af0bb402b405385da014a02cc2ed00b10246176809081af0bb416a40d585ee06fa069c303037d034618781be819f0c1c0df40cb861606fa064c301037d031618481be81830e0c0df40bf85e206fa056c305037d02ae18681be812b0c440df408d89fa06fa042c4ef037d020620c83b6800710c400140798866000a03ac435000501c621b800280df0cd4001406b8296000a033c42d000501762138002809b0cc400140498852000a018c451000500ae0a3800280330ecc0014013875a000a008c04d05a5003e25082a8801b176c0184001803200342fa80011d5e44541324001801a000405f800f047e004400c8fe5162a3ce42d1845307b90046007800d0bea0992007c00d000217d405e8e3b000e43e2000c0bf001a17cc0078001002202f4009802b0a7e012402e8e3b010a0fd405890b100310176040817500060cac19b837f00e2032c1cf83fd07d245740df80850d561a9c36c86c51e46107426c8d92809300340249115003101260428011017a01241f4807080930034009802b0a7e02fc00c83a70b8a464c9b6833b20f6012402e926900dd00ae00685f3066e020400880bd017e05d4007800108e200ac8c486fb0d5e1bb40658e3b010a421c056402b801a020405f8175064e0cac001801915de17ac7ed4013801a17cc19b8081002202f41bf80bf02ea003c000847101a224cc2a08abf1ee240e40658003064e3be400c400f801e004405e400f801e03440098e3b1e1a43e200ac3f1037d004e0388f0d01d500462fa800c801f0204007800d0be60cdc05f817509ca004404380788023150485b81e90bea) (ReplayFast.packedGroup 6 0x35c0078103149606041bf8a0f06f222420c0c07714cd034e7ef80d300ee083c4b040d39fbe01dc09f8de5001e040c1af80d28273040c00a4133826604fc0b5413380ee23945e18005012e045409f813902660c4c00780770206292c22f8459193e059c68c413980ee001447281d5020604e40078313073104e62b38b9908be11645dd816717c904560028097012612a47aa40d780ee2582056c3270a7e14ec002801501b201dc09f80ad01ae159c6818d130a4a4d0c3368ece81af2c7c592854b163102b61a28d070a4a05d2050cd591a3201dc77789230a762b9412b409b894a12a46ab80d706321a7c5f28d3d0c2e075404d401f827e0e5c03b8015027e036401380ad022a003c05083630302007c0028211030e15740b381390cee05c462e41878aba356200fc0d91dde04fc0e3801b003e008c0b58d0f0676353a0c0c00f00ee005409f80d9004e02b408a856711c2061c0028923030200a20c3c567095229620c0c00f0ace04fc254800512ba005406c8922827332b40b6817318d232940b880e7188a072c1e786ff0009045668c839702ce15740b9800f193e34746888171044219dc62740ad827e02b406ac4590179004600a80d9004e0f2c514813f06e6004400784591dd9004606c813f00ee15744918005034a0844254831917d2350404c8010804f04fc01380ad872e003a013c0bd08be116465481671a8900560c4813f015a0e4400780cb004e035417f8fdf1a6e344c7208bb3182e04e42b38b0b002a2c3a056c13f03123f7c0c081150159060672087d2822b03540c040ad827e062469b8d1505fe02b4007802700ca367c00d803b272630c408a818707764d220c4c13f0305061e08a8b2f01d62d9a0c1c12503030e640074107820e0ba20b5c0770ab904f61468aa082730bfc6a0412b82ce0f7a092c2ff01562f7a08fc0771a6a056c537411d81a201dc0798a6f07d22fea08dca1d115622947ce8862823326dc4f3406180c201ca08ac13d002a2852089cccd022303cc0758bfa81a7034c525410f853229cc4738154821b235417c88d2821738ec85f82ea800345e4000410582720002079c21b00010026004800081d3433400040e792060002071cfbf0001038692c800081b32e9400040d1a4ae0002067d02f0001033675b8000817f369400040a984da0002053c5d5000102962e180008147170400040918b7e0002047c50f0001022e28a800080fb17640004079827e08ca029c001001e00cc029800b04da02c403c887f0146022a03cc001001e002c13680b1006b1004019400b8066002c0298079006a005c1f491af0002003c07589b7001217dc047807d077602442eb8c3e81230a34070408f800204ac16f850f21ce096a03ec28d01a100d6000807900a6002c0198c3b006a234c1f480eb0776235400485f711b6238441688dd117a04ac71782df0a1e315493491b8806b01f41e48053001630ec03c8c61012202c400780a5011e359401a81291966485c31d8dd90e4a357a047c0010bae003a03ec0010066014c0058c3b1fea01f428b85150a1e462c1f483bb144e28a44168a2c80fb359401a813f0462347c0eb81dd127501e60b180790016211a03cc0530066115c007811f02e201f2029c16f02d600cc029887f00f20fa4000800f04da059408088771102023c7658c4902e63192047c28b1bf20364075407980a600cc22b80b1030a0fd40478457048e3fcc6358acb188d014e872800b800200cc22b85db001e014c05380b104da0a6405480bf019e031c066817300f2000c00582b1021e038a067c0bf0152014c00780a7016204940b7803310fe0fa40b980cf08b6312438a8c6a81b3000400985f71c5e21844448f9d1119033e6328ecb192902fe0008033087a014c00780cf26b602fa067c00100a6176c00780a7016209b414c8033087a02a414385a30b3a338c05fc5f70152014c00780a70162049c0b7803302e608c46328c9509163b2c1f488d2815305ac02940a7801e00cc02983f5000204040b7828b0116100450885f7143a09bc46982551f3a04ac50c40538066003c029810101b2022c20080a387ea284400085f7143a040413788d30012089c50b84f1129e27549108f4d0ae605d409a802b0e06150c4cb40918202023e137800e80a7000400780b104da014c00b803301d6049c2eb832480a700040588053001e046c093826d18c2023c01a85d71ac9023e000800f016209b401988d311960fa44308ecb191a016e6fc802a80a72334000800f04da26dc09380351aca01062eb8000806b2fac04a81d9006a374c67a4037816205741468112806b2fac0008cd703a2077c67a8d650a1e072a019c1030179005e14689bc801f03a40588001006e355405f8033001e17c401a80170a1e04fc52e8a670a8205d425a800507b212a418b8d42806b000400b80bf0be200cc287813f008200d40674041827e08cc7f48d16806b000409f80bf0066143c007801715ca14fc9a08035000202fc019850f038d00d601a8004806f000405f85f10066143c016c13f0ab9005e000813f017e005c2f888e50066143c26c800f11ba00042e188e10e6e22f4466828b20023f4a00bc8cb000202fc00b85f91c7617c4472813f11c200cc28a850f001e22f40209001000a00b40398e2b023a34ec6198cab0776285448a891308b64a32016c00f199e))) (q (q (ReplayFast.packedGroup 6 0x1402586d50462058c0168cf70062429a016c13f01a601dc47088c117ba34d46888ca50a8e0b8c04c861300b1009e00e8013002205a40018023027e005400d80d300ee0a0c14285a30b3a09040f9855d00fa040c36a808b04624e4c93d8cf7001a05741468d34803b05bc008c00301e201dc00a802d020604fc118801300220054175801d0042042c00180230036034c01880e1004e036c01b4031978633dc0459016804f0044009801505d6042c001812f02fa4442008c09d00360054011801f243a00140088003027e004c0a3802702ce0382013c0d3004e025c0ea8148804f004c0698077001a056c0364003827e08c4001401f827e001400980d300ee00445378a77118206940ab81bb011610e40a78a748023004c628922d028a34aa001c103004600f418c800f062e004c03b80310006007c01383270022390c01c807f00ba012401d91a100e900ee193801300e2022406f8345007501260088e430072000c03f805d1c5637cc0ac40118022083a01dc3cf1401000e011803d06320d7c011803d06f200c401d80130632003c18b813f0022006c002801500ee00e4024805f00a23ea40268003110a004c03b845902a23d7c514400380d6000a026d1a102e60d5c0b6804d21b90146009800f00ee0a6403091a101860142030c0770532004c06991fb023e07f408784591a8a316468c83cf043d017e09f801502d5015e22f8459195901460288056809300e472180310076008c01e83190116004471580490b3a05a40b782830199012609f801500ee08241ab819d247201242d2853520e9012600980d300ee02dc0b78025230601340b891fb185e0eec50a8151142100c601d8023007a0c640078317027e004400a801b01a601dc2cd859f0b4608241078e43007201241ab83791e6e48e402f829900c2019c0b8803080cf01dc14c8013027e034c096816723f6043c617845907762b5c4494061a38a037202fc2090b46067c0f7844f016a02cc09640498022083c01c8e430412168c01d8013004604fc03b803d0632003c18b801b000a0054013807f00923ea40f78557026e0174144900b051605bc85989c908be0f3c0aa405d82d23e7c0a9812c8093004c00f8327004e167c03b916900ee0a640698557008601446668e2b02e237cc0798c27173500ee011803d062e04fc0088015003601dc00383bf078e009c2cd859f0b460ea4715803b2546394496682990aae014201ec0110036004c03e8103250a166c1df810c802304fc00a801b002601dc008807d0206166c2cc803d1b3a0efc93881910962492429e84832722155c14c811d02f60314698403d8022004c03e8599002a01a424b901705d5004601e8023027e005400980d300ee022c18b8319202e3f3c0da81950322040c05384bb096238d4008800706ae0de433e808100ce017403782f30aae0a64018c05f23f50046007813f0036001400a801300ee007c03f8327216214f40408557015a04dc68e8d4100220d146ac8031009246aa02fcc2f07762fec08d403185322f5476f4023802604fc1188138802b04fc1188103017e023c00980148037006c0119269013a017c074803080bf008c04e92691f9a082202bc0d315ca3522028c0d315ca004c03b8d3502663172021c0d300ee00340924031891a0822011c13f0462006c01180a500fa040c00980f701160052011c0a5027e01f408180131dde08bc04780148037004c97780a5020601f409f82d11dde023c1188014802700c409f80770206034405180d30462010c00d8057097e3d048f48dcd0aba3bbc7d18adb093a008c6c280130a36014405e80cf0141015e00d804301464c541f1401b80620344081813f0396071404784bf00360e64030404380620344081813f01ea03f40e5808f097e0e6403284208063034409f8103008638340078111062e00c407a81631c56017a018c077027e044406c855d0062010c0688317262a040c706823102263b7c00783df198a04ac8fc90b308be03ca021c13f01a2040c021808f0305010e02b80430009015e03b813f0aba03c402b80f901ce03840b381610fca0a0c092c8c11a6903e60818e3b01ea058c0b480f90162443c4338cb080af00c402b80d281e305940b780e18c7e04c4058404380ee04fc2ae8031046238ec069811119ee025c07081b10a8a150c0ba9341271606d40f9804325a604940b290e502de03c2092c13f046201dc0fc8a7701fa039a018c13f0462034408188e1000a00c4088812509ce052c0078313262a04f40fc414b88be291a09ec12500ee04fc470811101b2157411880d3022a044c09e4125827e044406c800501a20c5c09b8113a62a03f45b94111827e040c1cc800f02960492018c13f11c200141188e3b00ee059c0b2816302c21f9413082830062044c088862903f100c6081807702c200c40b3816307be1f940b2828304c204fc47080050462034406980d901c20c5c25981f9087a29dc53a8ad7029d017e72183c900be117c019405f994e30946548c0d0776017a0c0c0bd0802285a0a5c13f02060344706800f1fbe0d7c0fd40cf887210f422c8013001e0c4c06740d3813a01dc06980bf011e040c00a8e3b149603ac51040d380ee034c52e4133879e29ba069c07701a6248c4b040d380ee239400281bb027e034c03e80a5154e052c15340d380ee04cc09f80d30632) (ReplayFast.packedGroup 6 0x5d42a18029044e006c03b89c50b6a0a3416e802709d20234048800506ea040c520800d06fe45ac0228a071eae01ec755923906b500be73e802f000200b44ee402f8052089c004801b00ee13c4017802d053204641188d20805f001c05d80130012006c4a38949051a08547ce853f12b2001423e810322e625544a6839706fe014a016c2311f5100064ab894910de39f400040298026218445e88cd0052236c73e817f020605d446880bd219e00ac07d40298912002446688bd0026006c43588cb005e040c05e8029005900be00c802311b900b62da88bd10c21afc16e837506fe088c1c688d08053001c004801b11a6218445e808509b62374006804503820fa446a40238a7e150c53e40218012070416f918c802f0a344e340138026008403b8a6711ca295427880d7020602f41138891046243bc507839706fe349a009c07700122394533801702ea006c4e7808714ba040c0108a5509e2035c05e800503463c0c36e88910e0a004c1c28a0e804301dc00488e514ce005c0ba801b139e021c0bb8a5c802f395403b89e701ae07cc7a882310595004e75d807b0299002600480b08023001c00b8a208013040c0038013020200440148009004602f40109221051610048c5402791b63e745264021800e02f40108007001202f401384011431009e0138175001200a457280130202004411d8227008d00a6003803300ee10045104009800e040c05e8009004310044694009804e008408180bd02f20014113802909e2001c05e8123080206040048a10805308c465140138206001c00980bc804f001c01a8a1c8047001c01a894e8043040c1c94007800e00840038121002100864ce8010800f0054081813f003600840038065073200fa010c023004204fc71d8a2c804700a401140218206008401380228053040c013c3f50179008e00d80b08043006c03b8e3b0046008405c402380ee28c2010ce3b0042040c05e88d5140205e4278822706fe0e14387870d1102275c34386d704760a846d180e48043008471d8a27003601dc05c810307ea2902010c01b002a040c0718063015e00fa00cc54b0a8a14fc0ba8019027e08744f140039c46000a00fc127000500760948002803702a400140158082000a002c0030082005400d800503e641ba002c005027e006c03b855b07aa113a00dc87902fa000c137800580060054081813f0152061400d8005204a05fc03d843f26a50016001801d020602a40c2801b000a04fc962401d800602a408184050037000c08180a9030a04fc118801500360e6400e817f0719007609f938f00ee0efc71d80910b46045c157822a8037000c00a8091027e040c0548185271e01dc0039171072e16949c48d89022e156c6df4015820604fc00d8015000e0e5c1e382690649005600e801b133a019400a401d8006006c4ce826e8037253c00d8163003a45bc0818954803b0b7c095401b820604fc1cc801b027e000c08182332642007400f802111c24a6c07580bc80430304462401f80ee08cc00e800b04ad007600e8d27012a2f6200ec0ab01962f6a00dc103228e000c08180a9030a00141908003020602a40c2816502c2000c78680a9000a006c2d182528037000c0d8813f0466132c5de88bc803304fc4ae40158006040c0548e3b02ce04fc1cc83c70282057c0348e410031004e20089d4802309bc001400f805603ba006d2691ba646e2002ce4308ce4d72001c023027e006c00a800f000600140458319036205ac45e81db12ba005400180d30a8a2562002c023027e005403b807d0b3a029400e800d059e0f2c0098005002205cc2ae91f902e2007a008c13f00360054001808300223462009c07d014a00540e5400d80fa029400a81cb001a000c00280131a8e075c45e40138036005400780031b3a2f0c45e400d80fa02942cc813f00360054007801301a601dc006401d80fa02942cc813f0036005400780030026034c03b8a2906e6346c00e800d9a2a498c0e58d9d020e14dc5e1800d1a39007600a84a70191006e0018078802300a4463400f8006004c007813f017e023c1198138801f008c081800f020a000c09f8011117a000c4ae800312ae000c0698cb912b10046001845912a9000e09f82310006029403e8023004e0044189805f003a036409f801b000a034c01680211a9234545f085dd03aa34ac14888cc8043004c001801b000a008c06c80a500fa009c008831300be04fc00e802d00420f2c5228a290d3e045404984a90c2e23840178d1d04520152016cd451ab22f9469e8d19054a0dc404c809a804f017c00e80030046029403e8319001e000c01180a500fa0c5c06c80130206006c002802701aa3d7c6a2814518b1008669b80211a81009e081816300ae02f2010c3cb095228a200ec0030036424a008c09d00e6008c06c813f0206006c00980d300ee498c08382eb055a00c418f939111b200340bd843d1ab1000e00e8013002205a4001813f003600540698077004e05c407f925d004202dc11882eb0506157401b80b1185e23046014027827e08c40168027020200740018023027e006c0028015002601dc01c803105d6157401b4039827e01dc4608bdd1a2234141088099031a0164307866703da148c2ab8042805b009c00e80110006008c09f8015003601dc2ae80ed005900de00281f9022a29da016c101027e)) (q (ReplayFast.packedGroup 4 0x3a003c0070026002c00080090036003446589bd1f3a271c0118019001e05dc80b4019826a00ac77a843d0d9a1cd42f2400d800e002c0008013001200640078143001a2f2c50b88d3065a462a007cdb5001d00661e28000801f4c2c0129209018e05945c7400b800e000400980090036257400584891f9e405c4e58a1d051a22344f18103017a003498582f2801b04d402d400b8012006c4e5888d14a2002447080010026006c0d6817714b204dc14680191dca09343988593046a1b7c2dc89e3116a031c5c7814320150006000895d111a002c006817f14a10036003800b000222344ae89e3005a004c52881751416135424c810314b22b942cf8479009e003a005c001111a25744f1802d00122384009801b00ee272c0ba809f14b20244002800b00f6191c8b592ef057d002e0038001001225744f1802d02ea004c470801b1396027c52c8103148e28741f48a2d001a00840fd83910015000600380130012006c014802f02ea150c00084f112d208544a3870510ee26f436e813b256e26ea000c02f02ea00a40098009003601dc00e800113ba046426a8f9d13bd0076443887709aa021c44440018002004c01781750a8600a411380090036009c26a817f0932040c0e5827f0b4202f400e801f008e04248678a08804f00240008013005e) (ReplayFast.packedGroup 3 0x13f002a00cc00580010346004c004801b000621bc43c886110ee16d40028f9d1112008c2f0872f0dba05dc44384f11e061afc247888b06ea030423684f5258d00160048003003621dc14680128007115c0008003036239546a54003801600040098009003601dc00388cd053204647ce89df000a00341188dd302b2000c0f0400d800a05dc004801b00ee001c08c8299119a002c4ee84f1085605b46b340078026002c004801b00ee001c4358011001a04d40158ef5087a1b2c366860d0e6a40c400b80230bbe16d47c08969138900360008009078a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29313 : (runProg 6 (evenMask 217) (s29313,get4 s29313 0) p29313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h44 h64 h79 h84 h90 h96 h98 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u94 := (R u30 Z1500 30)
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
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s29313 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4794 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1105,(R (R Z5364 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u44 Z2255 44),Z6875,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3319⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z4943 u14 14) u26 26) u90 90),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5450,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2548 121),Z7347,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3615⟩,⟨⟨Z546,(R (R Z5114 u29 29) u84 84),Z546,Z546⟩,⟨Z1830,Z5713,Z1830,Z1830⟩,⟨Z2687,Z7632,Z2687,Z2687⟩,Z3825⟩,⟨⟨(R u79 Z791 79),(R Z5261 u22 22),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2046,Z5817,Z2046,Z2046⟩,⟨(R u128 Z2921 128),Z7846,(R u128 Z2921 128),(R u128 Z2921 128)⟩,Z4343⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4847,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1149 7),(R (R Z5381 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7044,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3380⟩,⟨⟨(R u7 Z344 7),(R Z5014 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5500,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2613,Z7441,Z2613,Z2613⟩,Z3661⟩,⟨⟨Z580,(R Z5159 u84 84),Z580,Z580⟩,⟨(R (R Z1868 u98 98) u108 108),Z5749,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2718 u84 84),Z7703,(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3862⟩,⟨⟨Z859,(R Z5289 u22 22),Z859,Z859⟩,⟨(R u57 Z2095 57),Z5860,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2962 121),Z4567⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4870,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1279 121),(R (R Z5397 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2413,Z7176,Z2413,Z2413⟩,Z3430⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z5064 u22 22) u84 84),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1729,Z5653,Z1729,Z1729⟩,⟨Z2651,Z7490,Z2651,Z2651⟩,Z3730⟩,⟨⟨(R u79 Z629 79),(R Z5189 u84 84),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5775,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2826,(R (R Z7747 u28 28) u98 98),Z2826,Z2826⟩,(R (R (R Z4059 u14 14) u26 26) u90 90)⟩,⟨⟨Z943,(R (R Z5319 u26 26) u90 90),Z943,Z943⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z6796 u28 28),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,(R u121 Z3047 121),Z4727⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R (R Z4905 u14 14) u26 26) u84 84) u90 90),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1388,(R (R Z5413 u26 26) u90 90),Z1388,Z1388⟩,⟨(R (R Z2478 u46 46) u64 64),Z7260,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3505⟩,⟨⟨Z493,(R (R (R Z5085 u26 26) u84 84) u90 90),Z493,Z493⟩,⟨Z1805,Z5687,Z1805,Z1805⟩,⟨Z2670,Z7579,Z2670,Z2670⟩,Z3780⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R (R Z5207 u22 22) u26 26) u90 90),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u7 Z1981 7),Z5796,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2878,Z7779,Z2878,Z2878⟩,(R (R (R Z4259 u26 26) u29 29) u90 90)⟩,⟨⟨Z989,(R (R (R Z5336 u26 26) u29 29) u90 90),Z989,Z989⟩,⟨(R Z2238 u108 108),(R Z6841 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3233 u61 61) u64 64),(R Z4774 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4798 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5368 u26 26) u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u44 Z2259 44),Z6920,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3327⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4947 u14 14) u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1499 u125 125),Z5454,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2560,(R Z7359 u28 28),Z2560,Z2560⟩,Z3620⟩,⟨⟨Z551,(R Z5141 u84 84),Z551,Z551⟩,⟨Z1834,Z5719,Z1834,Z1834⟩,⟨Z2694,(R Z7647 u28 28),Z2694,Z2694⟩,Z3829⟩,⟨⟨(R u1 Z814 1),(R Z5269 u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2067,Z5836,Z2067,Z2067⟩,(R Z2927 u118 118),(R Z4379 u29 29)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4856,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1202 32),(R (R Z5385 u26 26) u90 90),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2334,Z7079,Z2334,Z2334⟩,Z3386⟩,⟨⟨(R u1 Z398 1),(R Z5019 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1672 1),Z5508,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,(R Z7446 u28 28),Z2632,Z2632⟩,Z3672⟩,⟨⟨Z589,(R Z5167 u84 84),Z589,Z589⟩,⟨Z1873,Z5755,Z1873,Z1873⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7733 u28 28) u98 98),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3875⟩,⟨⟨(R Z887 u22 22),(R Z5296 u22 22),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u121 Z2117 121),Z5869,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3019 57),Z4627⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4874,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1358,(R (R Z5401 u26 26) u90 90),Z1358,Z1358⟩,⟨(R u79 Z2431 79),Z7199,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3446⟩,⟨⟨Z470,(R (R Z5072 u22 22) u84 84),Z470,Z470⟩,⟨Z1736,Z5663,Z1736,Z1736⟩,⟨Z2658,(R Z7512 u28 28),Z2658,Z2658⟩,Z3737⟩,⟨⟨(R u79 Z637 79),(R (R (R (R Z5194 u22 22) u26 26) u29 29) u90 90),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1931,Z5779,Z1931,Z1931⟩,⟨Z2834,(R Z7753 u28 28),Z2834,Z2834⟩,(R (R Z4123 u22 22) u84 84)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5323 u26 26) u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2189,(R Z6808 u28 28),Z2189,Z2189⟩,(R u121 Z3057 121),(R Z4741 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4915 u14 14) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1392,(R (R Z5417 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u128 Z2500 128),(R Z7297 u28 28),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3519⟩,⟨⟨(R Z518 u15 15),(R Z5092 u84 84),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R Z1816 u67 67) u103 103),Z5692,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2675,(R Z7590 u28 28),Z2675,Z2675⟩,Z3787⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5218 u22 22),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u7 Z1990 7),Z5800,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2897,(R Z7798 u98 98),Z2897,Z2897⟩,(R (R Z4277 u26 26) u90 90)⟩,⟨⟨Z1023,(R (R Z5352 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u44 Z2243 44),(R Z6847 u28 28),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u128 Z3245 128),(R Z4779 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4819 u29 29),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1135 7),(R (R Z5373 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 Z2264 44),(R Z6972 u28 28),(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3352⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4951 u14 14) u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u79 Z1591 79),Z5475,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7375 u98 98),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3637⟩,⟨⟨(R u44 Z559 44),(R Z5150 u84 84),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u44 Z1838 44),Z5736,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2703,(R Z7688 u28 28),Z2703,Z2703⟩,Z3833⟩,⟨⟨(R u65 Z843 65),(R Z5274 u22 22),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2077 u103 103),Z5844,(R Z2077 u103 103),(R Z2077 u103 103)⟩,(R u57 Z2945 57),(R Z4407 u29 29)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4862,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R Z5389 u26 26) u90 90),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7130 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3415⟩,⟨⟨(R u65 Z421 65),(R Z5037 u14 14),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1703 65),(R Z5550 u29 29),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2638,(R Z7452 u28 28),Z2638,Z2638⟩,Z3689⟩,⟨⟨(R Z597 u108 108),(R Z5177 u84 84),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1902,Z5759,Z1902,Z1902⟩,⟨Z2757,(R Z7738 u28 28),Z2757,Z2757⟩,Z3883⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5307 u22 22),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2125 121),(R Z6754 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3029 57),Z4651⟩⟩,⟨⟨⟨Z162,Z4882,Z162,Z162⟩,⟨Z1369,(R (R Z5405 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u79 Z2440 79),(R Z7248 u28 28),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3472⟩,⟨⟨Z481,(R (R (R Z5077 u26 26) u84 84) u90 90),Z481,Z481⟩,⟨Z1773,Z5670,Z1773,Z1773⟩,⟨Z2662,(R Z7528 u28 28),Z2662,Z2662⟩,Z3754⟩,⟨⟨Z680,(R (R (R Z5199 u22 22) u26 26) u90 90),Z680,Z680⟩,⟨(R (R Z1949 u46 46) u54 54),Z5783,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2853,(R Z7760 u28 28),Z2853,Z2853⟩,(R Z4187 u84 84)⟩,⟨⟨Z973,(R (R (R Z5328 u26 26) u29 29) u90 90),Z973,Z973⟩,⟨Z2207,(R Z6819 u28 28),Z2207,Z2207⟩,Z3071,(R Z4758 u84 84)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R (R (R Z4923 u14 14) u22 22) u29 29),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5423 u29 29),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2512 57),(R Z7322 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3545⟩,⟨⟨Z523,(R Z5096 u84 84),Z523,Z523⟩,⟨(R u44 Z1820 44),Z5700,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2679,(R Z7595 u28 28),Z2679,Z2679⟩,Z3800⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5248 u22 22),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u7 Z1996 7),Z5805,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2903 u64 64),(R Z7809 u98 98),(R Z2903 u64 64),(R Z2903 u64 64)⟩,(R (R Z4295 u26 26) u90 90)⟩,⟨⟨Z1056,(R (R Z5356 u26 26) u90 90),Z1056,Z1056⟩,⟨(R u44 Z2247 44),(R Z6857 u98 98),(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u128 (R u126 Z3291 126) 128),(R (R (R Z4785 u26 26) u29 29) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4840,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1143 7),(R (R Z5377 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2295,(R Z6995 u28 28),Z2295,Z2295⟩,Z3372⟩,⟨⟨(R u7 Z340 7),(R (R Z4969 u14 14) u29 29),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5491,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7391,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3645⟩,⟨⟨Z574,(R Z5154 u84 84),Z574,Z574⟩,⟨Z1863,Z5744,Z1863,Z1863⟩,⟨(R Z2714 u84 84),(R Z7694 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3858⟩,⟨⟨(R u65 Z851 65),(R Z5278 u22 22),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5851,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R u121 Z2955 121),Z4523⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1251 57),(R (R Z5393 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2401,(R Z7136 u28 28),Z2401,Z2401⟩,Z3422⟩,⟨⟨(R u65 Z428 65),(R Z5045 u14 14),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1718,(R Z5574 u29 29),Z1718,Z1718⟩,⟨Z2645,(R Z7463 u98 98),Z2645,Z2645⟩,Z3708⟩,⟨⟨(R (R (R Z623 u14 14) u15 15) u29 29),(R Z5183 u84 84),(R (R (R Z623 u14 14) u15 15) u29 29),(R (R (R Z623 u14 14) u15 15) u29 29)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5771,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7742 u28 28) u98 98),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R Z3985 u26 26) u90 90)⟩,⟨⟨Z917,(R (R Z5315 u26 26) u90 90),Z917,Z917⟩,⟨Z2136,Z6777,Z2136,Z2136⟩,(R u57 Z3033 57),Z4679⟩⟩,⟨⟨⟨Z166,Z4888,Z166,Z166⟩,⟨Z1376,(R (R Z5409 u26 26) u90 90),Z1376,Z1376⟩,⟨(R u44 Z2459 44),(R Z7254 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3498⟩,⟨⟨(R Z489 u90 90),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1791,Z5678,Z1791,Z1791⟩,⟨Z2666,Z7566,Z2666,Z2666⟩,Z3763⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z5203 u22 22) u26 26) u90 90),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1973 u98 98) u118 118),Z5788,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R (R Z2874 u87 87) u103 103),(R Z7767 u28 28),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,(R Z4215 u22 22)⟩,⟨⟨Z980,(R (R (R Z5332 u26 26) u29 29) u90 90),Z980,Z980⟩,⟨Z2232,Z6834,Z2232,Z2232⟩,(R (R Z3121 u108 108) u122 122),(R Z4766 u84 84)⟩⟩,⟨⟨⟨Z292,(R (R (R (R Z4938 u14 14) u26 26) u29 29) u90 90),Z292,Z292⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5428 u29 29),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u121 Z2541 121),Z7336,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3551⟩,⟨⟨(R u79 Z532 79),(R (R Z5106 u29 29) u84 84),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1825,Z5707,Z1825,Z1825⟩,⟨Z2683,Z7615,Z2683,Z2683⟩,Z3806⟩,⟨⟨(R u32 Z777 32),(R Z5253 u22 22),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z2038,Z5812,Z2038,Z2038⟩,⟨Z2911,Z7830,Z2911,Z2911⟩,(R (R Z4307 u26 26) u90 90)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R (R Z5360 u26 26) u90 90),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u44 Z2251 44),Z6864,(R u44 Z2251 44),(R u44 Z2251 44)⟩,(R u128 (R u126 Z3302 126) 128),(R (R Z4790 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4795 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1108,(R (R Z5365 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u44 Z2256 44),Z6876,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3321⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4944 u14 14) u26 26) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5451,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2550 121),Z7348,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3616⟩,⟨⟨Z547,(R Z5132 u84 84),Z547,Z547⟩,⟨Z1831,Z5714,Z1831,Z1831⟩,⟨Z2689,(R Z7633 u28 28),Z2689,Z2689⟩,Z3826⟩,⟨⟨Z797,(R Z5264 u22 22),Z797,Z797⟩,⟨Z2047,Z5820,Z2047,Z2047⟩,⟨(R u128 Z2922 128),Z7847,(R u128 Z2922 128),(R u128 Z2922 128)⟩,Z4355⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4848,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1182,(R (R Z5382 u26 26) u90 90),Z1182,Z1182⟩,⟨(R (R Z2320 u46 46) u61 61),Z7051,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3382⟩,⟨⟨Z387,(R Z5015 u14 14),Z387,Z387⟩,⟨Z1659,Z5502,Z1659,Z1659⟩,⟨Z2619,Z7442,Z2619,Z2619⟩,Z3663⟩,⟨⟨Z583,(R Z5160 u84 84),Z583,Z583⟩,⟨(R Z1869 u108 108),Z5750,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2719,(R Z7707 u98 98),Z2719,Z2719⟩,Z3864⟩,⟨⟨Z864,(R Z5292 u22 22),Z864,Z864⟩,⟨(R u57 Z2102 57),Z5864,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2963 121),Z4585⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4871,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1280 121),(R (R Z5398 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2423 u15 15),(R Z7178 u28 28),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3441⟩,⟨⟨(R Z462 u14 14),(R (R Z5065 u22 22) u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1731,Z5654,Z1731,Z1731⟩,⟨Z2652,(R Z7491 u28 28),Z2652,Z2652⟩,Z3732⟩,⟨⟨Z631,(R Z5190 u84 84),Z631,Z631⟩,⟨Z1924,Z5776,Z1924,Z1924⟩,⟨Z2827,(R Z7749 u28 28),Z2827,Z2827⟩,(R Z4083 u14 14)⟩,⟨⟨Z958,(R (R Z5320 u26 26) u90 90),Z958,Z958⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),Z6804,(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,(R u121 Z3048 121),(R (R Z4733 u14 14) u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z4911 u14 14) u84 84),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1389,(R (R Z5414 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u128 Z2488 128),Z7262,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3506⟩,⟨⟨Z503,(R (R (R Z5086 u26 26) u84 84) u90 90),Z503,Z503⟩,⟨(R (R Z1813 u67 67) u103 103),Z5688,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2671,Z7586,Z2671,Z2671⟩,Z3782⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5210 u22 22),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u7 Z1984 7),Z5797,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2884,Z7788,Z2884,Z2884⟩,(R (R Z4271 u26 26) u90 90)⟩,⟨⟨(R Z992 u28 28),(R (R (R Z5337 u26 26) u29 29) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2239 u108 108),(R Z6843 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R (R Z3234 u61 61) u64 64),(R Z4775 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4799 u29 29),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5370 u26 26) u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u44 Z2260 44),Z6926,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3328⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4948 u14 14) u26 26) u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1553,Z5462,Z1553,Z1553⟩,⟨Z2576,(R Z7360 u28 28),Z2576,Z2576⟩,Z3632⟩,⟨⟨(R u44 Z553 44),(R Z5144 u84 84),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u44 Z1835 44),Z5722,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2695,(R Z7650 u28 28),Z2695,Z2695⟩,Z3830⟩,⟨⟨(R u1 Z817 1),(R Z5270 u22 22),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2068,Z5837,Z2068,Z2068⟩,(R u57 Z2939 57),(R Z4383 u29 29)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4858,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1205 u22 22),(R (R Z5386 u26 26) u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2336,(R Z7097 u28 28),Z2336,Z2336⟩,Z3390⟩,⟨⟨(R u1 Z404 1),(R Z5020 u14 14),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u65 Z1698 65),(R Z5532 u29 29),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,(R Z7448 u28 28),Z2634,Z2634⟩,Z3674⟩,⟨⟨(R Z594 u108 108),(R Z5172 u84 84),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1879,Z5756,Z1879,Z1879⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7734 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3880⟩,⟨⟨Z897,(R Z5302 u22 22),Z897,Z897⟩,⟨(R u121 Z2119 121),Z5871,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3020 57),Z4635⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4875,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1362 u28 28),(R (R Z5402 u26 26) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2433,(R Z7217 u28 28),Z2433,Z2433⟩,Z3469⟩,⟨⟨Z473,(R (R (R Z5073 u26 26) u84 84) u90 90),Z473,Z473⟩,⟨Z1737,Z5665,Z1737,Z1737⟩,⟨Z2659,Z7520,Z2659,Z2659⟩,Z3738⟩,⟨⟨(R u79 Z641 79),(R (R (R Z5196 u22 22) u26 26) u90 90),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1937,Z5780,Z1937,Z1937⟩,⟨Z2836,(R Z7754 u28 28),Z2836,Z2836⟩,(R Z4131 u84 84)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5324 u26 26) u90 90),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u44 Z2194 44),Z6809,(R u44 Z2194 44),(R u44 Z2194 44)⟩,(R u121 Z3058 121),(R Z4744 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4916 u14 14) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1393,(R Z5420 u29 29),Z1393,Z1393⟩,⟨(R (R Z2502 u108 108) u110 110),Z7302,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3521⟩,⟨⟨(R Z519 u15 15),(R Z5093 u84 84),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5693,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2676,(R Z7591 u28 28),Z2676,Z2676⟩,Z3789⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5223 u22 22) u29 29),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u7 Z1992 7),Z5801,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7801 u98 98),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4279 u26 26) u90 90)⟩,⟨⟨(R (R Z1044 u22 22) u29 29),(R (R Z5353 u26 26) u90 90),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u44 Z2244 44),Z6851,(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u128 Z3247 128),(R Z4782 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4825 u29 29),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1137 7),(R (R Z5374 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 Z2266 44),Z6976,(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3353⟩,⟨⟨(R u7 Z337 7),(R Z4956 u14 14),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1592,Z5477,Z1592,Z1592⟩,⟨(R (R Z2586 u54 54) u58 58),Z7383,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3641⟩,⟨⟨(R u44 Z561 44),(R Z5151 u84 84),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1850,Z5738,Z1850,Z1850⟩,⟨Z2704,(R (R Z7689 u28 28) u98 98),Z2704,Z2704⟩,Z3835⟩,⟨⟨(R u65 Z845 65),(R Z5275 u22 22),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5845,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u57 Z2946 57),(R Z4411 u29 29)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4863,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R Z5390 u26 26) u90 90),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7132 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3417⟩,⟨⟨(R u65 Z422 65),(R Z5040 u14 14),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1704 65),(R Z5558 u29 29),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2642,Z7456,Z2642,Z2642⟩,Z3690⟩,⟨⟨(R Z598 u108 108),(R Z5178 u84 84),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1903,Z5760,Z1903,Z1903⟩,⟨Z2761,(R Z7739 u28 28),Z2761,Z2761⟩,Z3884⟩,⟨⟨(R Z913 u84 84),(R Z5308 u22 22),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2126 121),Z6755,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3030 57),Z4659⟩⟩,⟨⟨⟨Z163,Z4883,Z163,Z163⟩,⟨Z1370,(R (R Z5406 u26 26) u90 90),Z1370,Z1370⟩,⟨(R u79 Z2446 79),(R Z7250 u28 28),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3475⟩,⟨⟨Z484,(R (R (R Z5078 u26 26) u84 84) u90 90),Z484,Z484⟩,⟨Z1787,Z5671,Z1787,Z1787⟩,⟨Z2663,(R Z7529 u28 28),Z2663,Z2663⟩,Z3756⟩,⟨⟨Z683,(R (R (R Z5200 u22 22) u26 26) u90 90),Z683,Z683⟩,⟨(R (R Z1950 u46 46) u54 54),Z5785,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2856,(R Z7761 u28 28),Z2856,Z2856⟩,(R (R (R Z4191 u22 22) u26 26) u90 90)⟩,⟨⟨Z974,(R (R (R Z5329 u26 26) u29 29) u90 90),Z974,Z974⟩,⟨Z2226,(R Z6829 u28 28),Z2226,Z2226⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4761 u84 84)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z4925 u14 14) u22 22),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5424 u29 29),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u57 Z2518 57),Z7326,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3546⟩,⟨⟨(R u79 Z525 79),(R Z5097 u84 84),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1821,Z5703,Z1821,Z1821⟩,⟨Z2680,(R Z7596 u28 28),Z2680,Z2680⟩,Z3801⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5249 u22 22),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u7 Z1997 7),Z5806,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7810 u98 98),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R Z4299 u26 26) u90 90)⟩,⟨⟨Z1058,(R (R Z5357 u26 26) u90 90),Z1058,Z1058⟩,⟨(R u44 Z2248 44),(R Z6858 u98 98),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u128 (R u126 Z3292 126) 128),(R (R Z4787 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4842,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1145 7),(R (R Z5378 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2310,(R Z6996 u28 28),Z2310,Z2310⟩,Z3373⟩,⟨⟨(R u7 Z341 7),(R (R Z4973 u14 14) u29 29),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5494,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z7413 u28 28),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,Z3647⟩,⟨⟨Z575,(R Z5155 u84 84),Z575,Z575⟩,⟨(R (R Z1865 u98 98) u108 108),Z5745,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R Z2715 u84 84),(R Z7695 u28 28),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3859⟩,⟨⟨(R u65 Z853 65),(R Z5282 u22 22),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2083,Z5852,Z2083,Z2083⟩,(R u121 Z2956 121),Z4539⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4867,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1274 121),(R (R Z5394 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2402,Z7140,Z2402,Z2402⟩,Z3424⟩,⟨⟨(R u65 Z431 65),(R Z5046 u14 14),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1723,(R Z5576 u29 29),Z1723,Z1723⟩,⟨Z2646,(R Z7465 u98 98),Z2646,Z2646⟩,Z3713⟩,⟨⟨(R (R Z625 u15 15) u29 29),(R Z5184 u84 84),(R (R Z625 u15 15) u29 29),(R (R Z625 u15 15) u29 29)⟩,⟨(R (R Z1920 u69 69) u103 103),Z5772,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7743 u28 28) u98 98),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4027⟩,⟨⟨Z926,(R (R Z5316 u26 26) u90 90),Z926,Z926⟩,⟨(R u44 Z2151 44),(R Z6783 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u57 Z3034 57),Z4683⟩⟩,⟨⟨⟨Z182,Z4889,Z182,Z182⟩,⟨Z1378,(R (R Z5410 u26 26) u90 90),Z1378,Z1378⟩,⟨(R u44 Z2461 44),(R Z7255 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3500⟩,⟨⟨(R Z490 u90 90),(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1793,Z5679,Z1793,Z1793⟩,⟨Z2667,(R Z7568 u28 28),Z2667,Z2667⟩,Z3775⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z5204 u22 22) u26 26) u90 90),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5790,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2875 u87 87) u103 103),(R Z7768 u28 28),(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩,(R Z4231 u22 22)⟩,⟨⟨Z982,(R (R (R Z5333 u26 26) u29 29) u90 90),Z982,Z982⟩,⟨Z2233,Z6837,Z2233,Z2233⟩,Z3211,(R (R (R Z4768 u22 22) u26 26) u90 90)⟩⟩,⟨⟨⟨Z293,(R (R (R Z4940 u14 14) u26 26) u90 90),Z293,Z293⟩,⟨Z1485,(R Z5429 u29 29),Z1485,Z1485⟩,⟨(R u121 Z2542 121),Z7337,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3574⟩,⟨⟨Z535,(R (R Z5107 u29 29) u84 84),Z535,Z535⟩,⟨(R u44 Z1826 44),Z5709,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2684,Z7624,Z2684,Z2684⟩,Z3808⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5256 u22 22),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z2041,Z5814,Z2041,Z2041⟩,⟨(R u128 Z2912 128),Z7831,(R u128 Z2912 128),(R u128 Z2912 128)⟩,(R (R Z4311 u26 26) u90 90)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R (R Z5361 u26 26) u90 90),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u44 Z2252 44),Z6867,(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u128 (R u126 Z3304 126) 128),(R (R Z4791 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4796 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1114,(R (R Z5366 u26 26) u90 90),Z1114,Z1114⟩,⟨(R u44 Z2257 44),Z6881,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3323⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4945 u14 14) u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5452,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2551 121),(R (R Z7354 u28 28) u98 98),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3617⟩,⟨⟨Z548,(R Z5133 u84 84),Z548,Z548⟩,⟨(R u44 Z1832 44),Z5715,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2692,(R Z7643 u28 28),Z2692,Z2692⟩,Z3827⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5265 u22 22),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2052,Z5821,Z2052,Z2052⟩,⟨Z2923,Z7852,Z2923,Z2923⟩,Z4359⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4850,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u32 Z1187 32),(R (R Z5383 u26 26) u90 90),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2321 u61 61),(R Z7072 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3384⟩,⟨⟨(R u1 Z389 1),(R Z5016 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1663 1),Z5505,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,(R Z7444 u28 28),Z2620,Z2620⟩,Z3668⟩,⟨⟨Z584,(R Z5163 u84 84),Z584,Z584⟩,⟨(R (R Z1870 u98 98) u108 108),Z5751,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2735,Z7724,Z2735,Z2735⟩,Z3866⟩,⟨⟨Z868,(R Z5293 u22 22),Z868,Z868⟩,⟨(R u121 Z2112 121),Z5866,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4587⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4872,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z1282 u90 90),(R (R Z5399 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2426 u15 15),(R Z7192 u28 28),(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3443⟩,⟨⟨(R Z464 u26 26),(R (R Z5066 u22 22) u84 84),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1734,Z5656,Z1734,Z1734⟩,⟨Z2655,Z7499,Z2655,Z2655⟩,Z3733⟩,⟨⟨Z632,(R Z5191 u84 84),Z632,Z632⟩,⟨Z1925,Z5777,Z1925,Z1925⟩,⟨Z2830,(R Z7751 u28 28),Z2830,Z2830⟩,(R Z4099 u14 14)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5321 u26 26) u90 90),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z6805,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,(R u121 Z3055 121),(R (R Z4734 u14 14) u22 22)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),(R (R Z4912 u14 14) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84)⟩,⟨Z1390,(R (R Z5415 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2489,Z7284,Z2489,Z2489⟩,Z3512⟩,⟨⟨(R Z514 u15 15),(R (R (R Z5087 u26 26) u84 84) u90 90),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5689,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2673,(R Z7588 u28 28),Z2673,Z2673⟩,Z3784⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5214 u22 22),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u7 Z1986 7),Z5798,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2885,Z7789,Z2885,Z2885⟩,(R (R Z4273 u26 26) u90 90)⟩,⟨⟨(R Z995 u28 28),(R (R (R Z5338 u26 26) u29 29) u90 90),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z2240 u108 108),(R Z6845 u28 28),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R Z3235 u61 61) u64 64),(R Z4777 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4807,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5371 u26 26) u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u44 Z2261 44),(R Z6936 u28 28),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3335⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R (R Z4949 u14 14) u26 26) u90 90),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u32 Z1560 32),Z5472,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7365,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3633⟩,⟨⟨(R u44 Z555 44),(R Z5146 u84 84),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u44 Z1836 44),Z5733,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2698,Z7676,Z2698,Z2698⟩,Z3831⟩,⟨⟨(R u1 Z823 1),(R Z5271 u22 22),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2070,Z5838,Z2070,Z2070⟩,(R u57 Z2940 57),(R Z4391 u29 29)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4859,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R Z5387 u26 26) u90 90),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,⟨Z2339,(R Z7108 u28 28),Z2339,Z2339⟩,Z3412⟩,⟨⟨(R u65 Z415 65),(R Z5022 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1700 65),(R Z5534 u29 29),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,(R Z7450 u28 28),Z2635,Z2635⟩,Z3675⟩,⟨⟨(R Z595 u108 108),(R Z5173 u84 84),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1893,Z5757,Z1893,Z1893⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7735 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3881⟩,⟨⟨Z909,(R Z5303 u22 22),Z909,Z909⟩,⟨(R u121 Z2121 121),Z5872,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3021 57),Z4639⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4876,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1363 u28 28),(R (R Z5403 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u79 Z2434 79),Z7232,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3470⟩,⟨⟨Z477,(R (R (R (R Z5074 u26 26) u29 29) u84 84) u90 90),Z477,Z477⟩,⟨Z1738,Z5666,Z1738,Z1738⟩,⟨Z2660,(R Z7522 u28 28),Z2660,Z2660⟩,Z3739⟩,⟨⟨Z644,(R (R (R Z5197 u22 22) u26 26) u90 90),Z644,Z644⟩,⟨(R (R Z1945 u46 46) u54 54),Z5781,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2848,(R Z7757 u28 28),Z2848,Z2848⟩,(R Z4163 u84 84)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5325 u26 26) u90 90),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u44 Z2196 44),Z6816,(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R u121 Z3059 121),(R Z4749 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4920 u14 14) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1430,(R Z5421 u29 29),Z1430,Z1430⟩,⟨Z2507,Z7314,Z2507,Z2507⟩,Z3524⟩,⟨⟨(R u79 Z520 79),(R Z5094 u84 84),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1818,Z5695,Z1818,Z1818⟩,⟨Z2677,(R Z7592 u28 28),Z2677,Z2677⟩,Z3795⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5227 u22 22) u29 29),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u7 Z1993 7),Z5802,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7803 u98 98),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4283 u26 26) u90 90)⟩,⟨⟨(R Z1049 u29 29),(R (R Z5354 u26 26) u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u44 Z2245 44),Z6854,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3255,(R Z4783 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4838,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1139 7),(R (R Z5375 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2267 44),(R Z6992 u28 28),(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3355⟩,⟨⟨(R u7 Z338 7),(R Z4959 u14 14),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u79 Z1595 79),Z5479,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2590,Z7389,Z2590,Z2590⟩,Z3642⟩,⟨⟨(R u44 Z564 44),(R Z5152 u84 84),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1851,Z5740,Z1851,Z1851⟩,⟨Z2706,(R Z7690 u28 28),Z2706,Z2706⟩,Z3837⟩,⟨⟨(R u65 Z847 65),(R Z5276 u22 22),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z2079 u72 72) u103 103),Z5846,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R u57 Z2947 57),Z4473⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4864,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1235,(R (R Z5391 u26 26) u90 90),Z1235,Z1235⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7134 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3418⟩,⟨⟨(R u65 Z424 65),(R Z5042 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1706 u98 98),(R Z5566 u29 29),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2643,Z7458,Z2643,Z2643⟩,Z3691⟩,⟨⟨Z599,(R Z5180 u84 84),Z599,Z599⟩,⟨Z1905,Z5768,Z1905,Z1905⟩,⟨Z2764,(R Z7740 u28 28),Z2764,Z2764⟩,Z3885⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5311 u22 22),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2128 121),(R Z6771 u98 98),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3031 57),Z4663⟩⟩,⟨⟨⟨Z164,Z4884,Z164,Z164⟩,⟨Z1372,(R (R Z5407 u26 26) u90 90),Z1372,Z1372⟩,⟨(R Z2448 u103 103),(R Z7251 u28 28),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3488⟩,⟨⟨(R Z487 u90 90),(R (R (R Z5079 u26 26) u84 84) u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1788,Z5672,Z1788,Z1788⟩,⟨Z2664,(R Z7530 u28 28),Z2664,Z2664⟩,Z3757⟩,⟨⟨Z689,(R (R (R Z5201 u22 22) u26 26) u90 90),Z689,Z689⟩,⟨Z1954,Z5786,Z1954,Z1954⟩,⟨Z2862,(R Z7762 u28 28),Z2862,Z2862⟩,(R Z4195 u22 22)⟩,⟨⟨Z976,(R (R (R Z5330 u26 26) u29 29) u90 90),Z976,Z976⟩,⟨Z2228,Z6830,Z2228,Z2228⟩,(R u128 Z3102 128),(R Z4762 u84 84)⟩⟩,⟨⟨⟨Z290,(R (R Z4935 u14 14) u22 22),Z290,Z290⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5425 u29 29),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u121 Z2535 121),(R Z7333 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3547⟩,⟨⟨(R u79 Z526 79),(R (R Z5104 u29 29) u84 84),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1822,Z5705,Z1822,Z1822⟩,⟨Z2681,Z7600,Z2681,Z2681⟩,Z3803⟩,⟨⟨(R u79 Z754 79),(R Z5250 u22 22),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2030,Z5809,Z2030,Z2030⟩,⟨(R u128 Z2909 128),(R Z7815 u98 98),(R u128 Z2909 128),(R u128 Z2909 128)⟩,(R (R Z4303 u26 26) u90 90)⟩,⟨⟨Z1067,(R (R Z5358 u26 26) u90 90),Z1067,Z1067⟩,⟨(R u44 Z2249 44),(R Z6860 u98 98),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u128 (R u126 Z3293 126) 128),(R (R Z4788 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4843,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1146 7),(R (R Z5379 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6999 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3375⟩,⟨⟨(R u7 Z342 7),(R (R Z4977 u14 14) u29 29),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u32 Z1614 32),Z5496,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z7424 u28 28),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z3649⟩,⟨⟨Z577,(R Z5156 u84 84),Z577,Z577⟩,⟨(R (R Z1866 u98 98) u108 108),Z5746,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R Z2716 u84 84),(R Z7696 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3860⟩,⟨⟨(R u65 Z854 65),(R Z5283 u22 22),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2086 57),Z5854,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2957 121),Z4543⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1276 121),(R (R Z5395 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2404,Z7164,Z2404,Z2404⟩,Z3425⟩,⟨⟨Z436,(R (R (R (R Z5057 u22 22) u26 26) u84 84) u90 90),Z436,Z436⟩,⟨Z1724,(R Z5580 u29 29),Z1724,Z1724⟩,⟨Z2647,Z7481,Z2647,Z2647⟩,Z3725⟩,⟨⟨(R u79 Z626 79),(R Z5185 u84 84),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R (R Z1921 u69 69) u103 103),Z5773,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7745 u28 28) u98 98),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4047⟩,⟨⟨Z938,(R (R Z5317 u26 26) u90 90),Z938,Z938⟩,⟨(R (R Z2161 u46 46) u58 58),Z6793,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z3045 121),Z4691⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),Z4893,(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨Z1381,(R (R Z5411 u26 26) u90 90),Z1381,Z1381⟩,⟨Z2463,(R Z7256 u28 28),Z2463,Z2463⟩,Z3501⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1794,Z5680,Z1794,Z1794⟩,⟨Z2668,Z7572,Z2668,Z2668⟩,Z3776⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5205 u22 22) u26 26) u90 90),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z5793,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R (R Z2876 u87 87) u103 103),(R Z7770 u98 98),(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,(R Z4239 u22 22)⟩,⟨⟨Z983,(R (R (R Z5334 u26 26) u29 29) u90 90),Z983,Z983⟩,⟨(R Z2236 u108 108),(R Z6839 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3231,(R (R Z4770 u22 22) u29 29)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z4941 u14 14) u26 26) u90 90),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1487,Z5448,Z1487,Z1487⟩,⟨(R u121 Z2544 121),Z7338,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3575⟩,⟨⟨(R u79 Z538 79),(R (R Z5109 u29 29) u84 84),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u44 Z1827 44),Z5711,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2685,Z7630,Z2685,Z2685⟩,Z3821⟩,⟨⟨(R u79 Z785 79),(R Z5257 u22 22),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2042,Z5815,Z2042,Z2042⟩,⟨(R u128 Z2913 128),Z7835,(R u128 Z2913 128),(R u128 Z2913 128)⟩,Z4327⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R (R Z5362 u26 26) u90 90),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u44 Z2253 44),Z6869,(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R u128 (R Z3315 u96 96) 128),(R (R Z4792 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4797 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1123 u94 94),(R (R Z5367 u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u44 Z2258 44),Z6883,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3326⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4946 u14 14) u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5453,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2556,(R Z7357 u28 28),Z2556,Z2556⟩,Z3619⟩,⟨⟨(R u44 Z550 44),(R Z5136 u84 84),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u44 Z1833 44),Z5716,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2693,(R (R Z7644 u28 28) u98 98),Z2693,Z2693⟩,Z3828⟩,⟨⟨Z811,(R Z5268 u22 22),Z811,Z811⟩,⟨Z2053,Z5827,Z2053,Z2053⟩,(R u128 Z2924 128),Z4367⟩⟩,⟨⟨⟨Z35,Z4852,Z35,Z35⟩,⟨(R u32 Z1200 32),(R (R Z5384 u26 26) u90 90),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2332,Z7077,Z2332,Z2332⟩,Z3385⟩,⟨⟨(R u1 Z392 1),(R Z5018 u14 14),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1666 1),Z5507,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,(R (R Z7445 u28 28) u98 98),Z2623,Z2623⟩,Z3671⟩,⟨⟨Z586,(R Z5164 u84 84),Z586,Z586⟩,⟨Z1871,Z5754,Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),Z7725,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3868⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5295 u22 22),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u121 Z2115 121),Z5868,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3018,Z4619⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4873,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1341,(R (R Z5400 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2428,Z7197,Z2428,Z2428⟩,Z3445⟩,⟨⟨Z467,(R (R Z5068 u22 22) u84 84),Z467,Z467⟩,⟨Z1735,Z5661,Z1735,Z1735⟩,⟨Z2656,Z7500,Z2656,Z2656⟩,Z3735⟩,⟨⟨Z635,(R (R (R Z5193 u22 22) u26 26) u90 90),Z635,Z635⟩,⟨Z1928,Z5778,Z1928,Z1928⟩,⟨Z2833,(R Z7752 u28 28),Z2833,Z2833⟩,(R Z4107 u14 14)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5322 u26 26) u90 90),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),Z6807,(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122)⟩,(R u121 Z3056 121),(R (R (R Z4735 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4914 u14 14) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1391,(R (R Z5416 u26 26) u90 90),Z1391,Z1391⟩,⟨(R u128 Z2490 128),Z7295,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3517⟩,⟨⟨(R Z515 u15 15),(R (R Z5088 u29 29) u84 84),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1815 u67 67),Z5691,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2674,(R (R Z7589 u28 28) u98 98),Z2674,Z2674⟩,Z3786⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5215 u22 22),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u7 Z1987 7),Z5799,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2888,Z7794,Z2888,Z2888⟩,(R (R Z4275 u26 26) u90 90)⟩,⟨⟨(R Z996 u28 28),(R (R (R Z5339 u26 26) u29 29) u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2241,(R Z6846 u28 28),Z2241,Z2241⟩,(R u128 Z3243 128),(R Z4778 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4816 u29 29),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5372 u26 26) u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u44 Z2262 44),(R Z6961 u28 28),(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3351⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4950 u14 14) u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1571,Z5474,Z1571,Z1571⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7372 u98 98),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3635⟩,⟨⟨Z557,(R Z5148 u84 84),Z557,Z557⟩,⟨Z1837,Z5735,Z1837,Z1837⟩,⟨Z2700,Z7685,Z2700,Z2700⟩,Z3832⟩,⟨⟨(R u65 Z840 65),(R Z5272 u22 22),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2073,Z5842,Z2073,Z2073⟩,(R u57 Z2941 57),(R Z4399 u29 29)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R Z5388 u26 26) u90 90),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7128 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3413⟩,⟨⟨(R u65 Z418 65),(R Z5024 u14 14),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1701 65),(R Z5548 u29 29),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2637,(R Z7451 u28 28),Z2637,Z2637⟩,Z3677⟩,⟨⟨(R Z596 u108 108),(R Z5176 u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1894,Z5758,Z1894,Z1894⟩,⟨(R Z2745 u61 61),(R Z7736 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3882⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5304 u22 22),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2123 121),Z6739,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3022 57),Z4647⟩⟩,⟨⟨⟨Z141,Z4877,Z141,Z141⟩,⟨(R Z1366 u28 28),(R (R Z5404 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2439,(R Z7238 u28 28),Z2439,Z2439⟩,Z3471⟩,⟨⟨Z479,(R (R (R Z5076 u26 26) u84 84) u90 90),Z479,Z479⟩,⟨Z1765,Z5667,Z1765,Z1765⟩,⟨Z2661,(R Z7526 u28 28),Z2661,Z2661⟩,Z3752⟩,⟨⟨Z679,(R (R (R Z5198 u22 22) u26 26) u90 90),Z679,Z679⟩,⟨(R (R Z1948 u46 46) u54 54),Z5782,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2852,(R Z7758 u28 28),Z2852,Z2852⟩,(R Z4167 u84 84)⟩,⟨⟨Z971,(R (R Z5326 u26 26) u90 90),Z971,Z971⟩,⟨(R u44 Z2198 44),Z6817,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u121 Z3060 121),(R (R (R Z4752 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z4921 u14 14) u22 22) u26 26) u90 90),Z247,Z247⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5422 u29 29),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2509 57),Z7320,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3525⟩,⟨⟨Z522,(R Z5095 u84 84),Z522,Z522⟩,⟨Z1819,Z5696,Z1819,Z1819⟩,⟨Z2678,(R Z7594 u28 28),Z2678,Z2678⟩,Z3799⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z5228 u22 22) u29 29),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u7 Z1995 7),Z5803,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7806 u98 98),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z4291 u26 26) u90 90)⟩,⟨⟨Z1054,(R (R Z5355 u26 26) u90 90),Z1054,Z1054⟩,⟨(R u44 Z2246 44),(R Z6856 u98 98),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R Z3263 u125 125),(R (R Z4784 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4839,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1141 7),(R (R Z5376 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2268 44),(R (R Z6993 u28 28) u98 98),(R u44 Z2268 44),(R u44 Z2268 44)⟩,Z3359⟩,⟨⟨(R u7 Z339 7),(R Z4964 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u79 Z1598 79),Z5488,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),Z7390,(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,Z3644⟩,⟨⟨Z573,(R Z5153 u84 84),Z573,Z573⟩,⟨Z1854,Z5741,Z1854,Z1854⟩,⟨Z2709,(R Z7692 u28 28),Z2709,Z2709⟩,Z3854⟩,⟨⟨(R u65 Z849 65),(R Z5277 u22 22),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5848,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4511⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4865,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1250 57),(R (R Z5392 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2347 u125 125),(R Z7135 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3420⟩,⟨⟨(R u65 Z427 65),(R Z5044 u14 14),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1715,(R Z5571 u29 29),Z1715,Z1715⟩,⟨Z2644,Z7459,Z2644,Z2644⟩,Z3696⟩,⟨⟨(R (R (R Z620 u14 14) u15 15) u29 29),(R Z5181 u84 84),(R (R (R Z620 u14 14) u15 15) u29 29),(R (R (R Z620 u14 14) u15 15) u29 29)⟩,⟨Z1914,Z5769,Z1914,Z1914⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7741 u28 28) u98 98),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3886⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5313 u26 26) u29 29) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2131,Z6774,Z2131,Z2131⟩,(R u57 Z3032 57),Z4671⟩⟩,⟨⟨⟨Z165,Z4887,Z165,Z165⟩,⟨Z1375,(R (R Z5408 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2454,(R Z7252 u28 28),Z2454,Z2454⟩,Z3489⟩,⟨⟨Z488,(R (R (R Z5080 u26 26) u84 84) u90 90),Z488,Z488⟩,⟨Z1790,Z5673,Z1790,Z1790⟩,⟨Z2665,Z7534,Z2665,Z2665⟩,Z3762⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5202 u22 22) u26 26) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z5787,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R Z2872 u103 103),(R Z7766 u28 28),(R Z2872 u103 103),(R Z2872 u103 103)⟩,(R Z4207 u22 22)⟩,⟨⟨Z977,(R (R (R Z5331 u26 26) u29 29) u90 90),Z977,Z977⟩,⟨Z2230,(R Z6831 u98 98),Z2230,Z2230⟩,(R u128 Z3115 128),(R Z4763 u84 84)⟩⟩,⟨⟨⟨Z291,(R (R (R Z4937 u14 14) u26 26) u90 90),Z291,Z291⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5426 u29 29),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u121 Z2538 121),(R Z7335 u98 98),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3550⟩,⟨⟨Z529,(R (R Z5105 u29 29) u84 84),Z529,Z529⟩,⟨(R u44 Z1823 44),Z5706,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2682,Z7603,Z2682,Z2682⟩,Z3805⟩,⟨⟨Z758,(R Z5251 u22 22),Z758,Z758⟩,⟨Z2033,Z5810,Z2033,Z2033⟩,⟨Z2910,Z7825,Z2910,Z2910⟩,(R (R Z4305 u26 26) u90 90)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z5359 u26 26) u90 90),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u44 Z2250 44),(R Z6861 u98 98),(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R u128 (R u126 Z3301 126) 128),(R (R Z4789 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4845,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1148 7),(R (R Z5380 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7043 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3376⟩,⟨⟨(R u7 Z343 7),(R Z4992 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5498,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z7434 u28 28),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,Z3651⟩,⟨⟨Z578,(R Z5158 u84 84),Z578,Z578⟩,⟨(R Z1867 u98 98),Z5747,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2717 u84 84),Z7700,(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3861⟩,⟨⟨(R u65 Z856 65),(R Z5286 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2089 57),Z5855,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2961 121),Z4551⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4869,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1277 121),(R (R Z5396 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2407,Z7165,Z2407,Z2407⟩,Z3427⟩,⟨⟨Z440,(R (R Z5063 u22 22) u84 84),Z440,Z440⟩,⟨Z1726,(R Z5586 u29 29),Z1726,Z1726⟩,⟨Z2649,Z7486,Z2649,Z2649⟩,Z3729⟩,⟨⟨(R u79 Z628 79),(R Z5187 u84 84),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R Z1922 u69 69),Z5774,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2825,(R (R Z7746 u28 28) u98 98),Z2825,Z2825⟩,(R (R (R Z4057 u14 14) u26 26) u90 90)⟩,⟨⟨Z940,(R (R Z5318 u26 26) u90 90),Z940,Z940⟩,⟨(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),Z6795,(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122)⟩,(R u121 Z3046 121),Z4711⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4901,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1384,(R (R Z5412 u26 26) u90 90),Z1384,Z1384⟩,⟨(R u44 Z2472 44),Z7258,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3503⟩,⟨⟨(R Z492 u90 90),(R (R (R Z5084 u26 26) u84 84) u90 90),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1799,Z5686,Z1799,Z1799⟩,⟨Z2669,(R Z7578 u28 28),Z2669,Z2669⟩,Z3778⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z5206 u22 22) u26 26) u90 90),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),Z5794,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R (R Z2877 u87 87) u103 103),(R Z7771 u98 98),(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,(R (R Z4255 u26 26) u90 90)⟩,⟨⟨Z986,(R (R (R Z5335 u26 26) u29 29) u90 90),Z986,Z986⟩,⟨(R Z2237 u108 108),(R (R Z6840 u28 28) u98 98),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3232 u61 61) u64 64),(R Z4772 u22 22)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R (R Z4942 u14 14) u26 26) u90 90),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1490,Z5449,Z1490,Z1490⟩,⟨(R u121 Z2547 121),Z7340,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3613⟩,⟨⟨(R Z543 u67 67),(R (R Z5112 u29 29) u84 84),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u44 Z1829 44),Z5712,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2686,Z7631,Z2686,Z2686⟩,Z3823⟩,⟨⟨(R u79 Z788 79),(R Z5258 u22 22),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2044,Z5816,Z2044,Z2044⟩,⟨Z2914,Z7840,Z2914,Z2914⟩,Z4335⟩,⟨⟨Z1103,(R (R Z5363 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u44 Z2254 44),Z6872,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3317,(R (R Z4793 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29313 ok29313)
