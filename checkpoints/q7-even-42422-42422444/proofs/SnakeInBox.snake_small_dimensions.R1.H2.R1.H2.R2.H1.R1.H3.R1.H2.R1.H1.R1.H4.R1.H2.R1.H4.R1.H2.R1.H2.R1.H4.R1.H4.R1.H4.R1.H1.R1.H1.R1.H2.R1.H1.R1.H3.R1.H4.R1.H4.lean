import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s39973 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 8560145025396877279270) (lf 90117)) (node (lf 1302559) (lf 1008906378532012043) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 7822284272944942678060) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 6124985639985762959368) (lf 6241820749) (lf 6241820749))) (node (node (lf 614411) (lf 3522857) (lf 614411) (lf 614411)) (node (lf 88858040197222780681601030) (lf 1008923973335646294) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430036163) (lf 125356540198966) (lf 14430036163) (lf 14430036163)) (node (lf 1876069) (lf 8781316788803793485836) (lf 1876069) (lf 1876069))) (node (node (lf 1319057) (lf 3227993) (lf 1319057) (lf 1319057)) (node (lf 4228243499) (lf 6863008536317934354460) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 126456722931776) (lf 7449731143) (lf 7449731143)) (node (lf 16712081641) (lf 7969687075554907602964) (lf 16712081641) (lf 16712081641))) (node (node (lf 12416360585) (lf 837755301658050588) (lf 12416360585) (lf 12416360585)) (node (lf 105015642841255) (lf 918836583665713192) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631495) (lf 131955757547606) (lf 122609976631495) (lf 122609976631495)) (node (lf 974931) (lf 7969885235038023893014) (lf 974931) (lf 974931)))) (node (node (node (lf 1138823) (lf 3326217) (lf 8781505959779352690736) (lf 1138823)) (node (lf 12819095707) (lf 963872584167505978) (lf 12819095707) (lf 12819095707)) (node (lf 141300197630113) (lf 8265096202707324796972) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332690034767) (lf 828747002958528520) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 112710479093893) (lf 3359031) (lf 112710479093893) (lf 112710479093893)) (node (lf 1333091880732508168) (lf 1026943867054456843) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14564253833) (lf 8265096210403906191418) (lf 14564253833) (lf 14564253833)) (node (lf 57731273252903) (lf 8191048000041778364428) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1220629) (lf 3490145) (lf 1220629) (lf 1220629)) (node (lf 35737416622125) (lf 8412580074508629049372) (lf 35737416622125) (lf 35737416622125)) (node (lf 1974479) (lf 8412697194487219961932) (lf 1974479) (lf 1974479)) (node (lf 7584194637) (lf 8191048005539336503318) (lf 7584194637) (lf 7584194637))) (node (node (lf 50031738740763) (lf 10470088732) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526455) (lf 12885426216) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769429) (lf 131956428636256) (lf 66526963769429) (lf 66526963769429)) (node (lf 958549) (lf 8560054946807259938842) (lf 958549) (lf 958549)))) (node (node (node (lf 4630618117) (lf 3277077) (lf 1071964475802632260) (lf 4630618117)) (node (lf 123705863954589) (lf 1080969471201902603) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235342531) (lf 125355869110316) (lf 15235342531) (lf 15235342531)) (node (lf 1008928926440472734) (lf 7453250292487068925960) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 647199) (lf 3440961) (lf 647199) (lf 647199)) (node (lf 102816082649251) (lf 1117019160754192486) (lf 102816082649251) (lf 102816082649251)) (node (lf 13893214411) (lf 126456320278586) (lf 13893214411) (lf 13893214411)) (node (lf 135805726941383) (lf 7305676342096147333132) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1745045) (lf 3309935) (lf 1745045) (lf 1745045)) (node (lf 864788446912544912) (lf 8486457122796149047324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430150867) (lf 8855401042256591503444) (lf 14430150867) (lf 14430150867)) (node (lf 13503521126143398363182) (lf 7010528442413815775254) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 8043492070650799079562) (lf 125351036780555) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 102816351084699) (lf 1026938369496236072) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272277) (lf 765688910721662988) (lf 15101272277) (lf 15101272277)) (node (lf 13872496543863466164312) (lf 8191102054232423186464) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1122439) (lf 3490077) (lf 1122439) (lf 1122439)) (node (lf 1400995) (lf 1117004866834595916) (lf 1400995) (lf 1400995)) (node (lf 14295867589) (lf 7896161326730020814902) (lf 14295867589) (lf 14295867589)) (node (lf 15101304993) (lf 8781541966586139164680) (lf 15101304993) (lf 15101304993))) (node (node (lf 1695919) (lf 3195211) (lf 1695919) (lf 1695919)) (node (lf 11068532865974057410572) (lf 963856087935942684) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 13758980293) (lf 116561118134336) (lf 13758980293) (lf 13758980293)) (node (lf 66527500754985) (lf 7453376395475658784780) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14429905047) (lf 3539321) (lf 14429905047) (lf 14429905047)) (node (lf 1515699) (lf 8855464061865049227292) (lf 1515699) (lf 1515699)) (node (lf 102762974726248130400518164) (lf 126458065109076) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1657386792662171696) (lf 909828289865531414) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 85837127663781805736280084) (lf 981879282806915083) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11732417495893935505438) (lf 1117019159478976552) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245066907) (lf 101166881923120) (lf 122610245066907) (lf 122610245066907)) (node (lf 893021) (lf 828755801064947750) (lf 893021) (lf 893021))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 999900283755282474) (lf 155659)) (node (lf 6375612447) (lf 1080963973643681803) (lf 6375612447) (lf 6375612447)) (node (lf 1441187619047702560) (lf 8412580083304722071596) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14832853205) (lf 8559955857719852957704) (lf 14832853205) (lf 14832853205))) (node (node (lf 1663115) (lf 3260715) (lf 1663115) (lf 1663115)) (node (lf 100617059360931) (lf 1117010364392734806) (lf 100617059360931) (lf 100617059360931)) (node (lf 15503909063) (lf 7527136375461634375738) (lf 15503909063) (lf 15503909063)) (node (lf 13134604257418583777378) (lf 7010438364923710062604) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 1812111379) (lf 3391835) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 9150404801462079504412) (lf 7449600047) (lf 7449600047)) (node (lf 1827023) (lf 7896161338824648720460) (lf 1827023) (lf 1827023)) (node (lf 15906463915) (lf 7305631310497920057364) (lf 15906463915) (lf 15906463915))) (node (node (lf 14563942537) (lf 954848892238331932) (lf 14563942537) (lf 14563942537)) (node (lf 135802505322663) (lf 1026922976333217832) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068439) (lf 125358956118106) (lf 135804653068439) (lf 135804653068439)) (node (lf 811059) (lf 8560262110191096102934) (lf 811059) (lf 811059)))) (node (node (node (lf 1204363) (lf 3260685) (lf 8560262124484747264048) (lf 1204363)) (node (lf 14966841503) (lf 1035930178205564986) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620231053472) (lf 9150539918246993887276) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 12913148743045081579550) (lf 6125039683181291503624) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 7526974222789667537028) (lf 3359035) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1400875) (lf 15033491552) (lf 1400875) (lf 1400875)) (node (lf 1613961) (lf 9150539925943575281722) (lf 1613961) (lf 1613961)) (node (lf 131407277777123) (lf 7305631306099873546252) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1243039678521843716) (lf 3424613) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 62126769446957) (lf 7822338307344378200092) (lf 62126769446957) (lf 62126769446957)) (node (lf 16175079629) (lf 9150593979034708475980) (lf 16175079629) (lf 16175079629)) (node (lf 7315497005) (lf 6272613643467817746454) (lf 7315497005) (lf 7315497005))) (node (node (lf 85232590957989897410068490) (lf 100064886702120) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 1026932871938015272) (lf 16711688377) (lf 16711688377)) (node (lf 1549304248956297300) (lf 126459138850916) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 8121147447) (lf 891813891624452122) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1122437) (lf 3227927) (lf 1071965575314260038) (lf 1122437)) (node (lf 12953329821) (lf 12885426187) (lf 12953329821) (lf 12953329821)) (node (lf 1613893) (lf 131952938975276) (lf 1613893) (lf 1613893)) (node (lf 53332555800609) (lf 7305703361494888349704) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1187975) (lf 3547567) (lf 1187975) (lf 1187975)) (node (lf 6862972516324592599178) (lf 1117024658043895920) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698537163) (lf 7896125303430559924288) (lf 14698537163) (lf 14698537163)) (node (lf 9076870068535266394310) (lf 8781415867995595816972) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14295408773) (lf 3457393) (lf 14295408773) (lf 14295408773)) (node (lf 1080969475564880016) (lf 8265105201110486532124) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14698602707) (lf 8412697198885266473044) (lf 14698602707) (lf 14698602707)) (node (lf 16175194343) (lf 828759098526138390) (lf 16175194343) (lf 16175194343))) (node (node (lf 1286173) (lf 131950455947304) (lf 1286173) (lf 1286173)) (node (lf 102816283967642) (lf 1035947767908483112) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843417) (lf 909804098395127820) (lf 1843417) (lf 1843417)) (node (lf 141303956185305) (lf 855785095008075808) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1122313) (lf 3244321) (lf 1122313) (lf 1122313)) (node (lf 12013854883) (lf 963886877550231636) (lf 12013854883) (lf 12013854883)) (node (lf 14295801989) (lf 8855392018564662329398) (lf 14295801989) (lf 14295801989)) (node (lf 1859683) (lf 5903624713299868942348) (lf 1859683) (lf 1859683))) (node (node (lf 2214731789) (lf 3342667) (lf 2214731789) (lf 2214731789)) (node (lf 15906218155) (lf 1116978477548240924) (lf 15906218155) (lf 15906218155)) (node (lf 121509793849541) (lf 8855401031261475225664) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528037642281) (lf 8560199054298754662412) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10134659209) (lf 3391869) (lf 10134659209) (lf 10134659209)) (node (lf 1499191) (lf 131951865233436) (lf 1499191) (lf 1499191)) (node (lf 990910679573217428) (lf 8486484176279750525014) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16175194345) (lf 1071957876451164182) (lf 16175194345) (lf 16175194345))) (node (node (lf 88521223397525) (lf 1080958477897957420) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691405487) (lf 16643981352) (lf 106115691405487) (lf 106115691405487)) (node (lf 999920078253867162) (lf 1044931878828441648) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2105581) (lf 7969786164642314584102) (lf 2105581) (lf 2105581))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 891813893100847152) (lf 548883)) (node (lf 4228112407) (lf 12214919222) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389089) (lf 7822338316140471222316) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101305037) (lf 828744803935240200) (lf 15101305037) (lf 15101305037))) (node (node (lf 42334217805837) (lf 3457325) (lf 42334217805837) (lf 42334217805837)) (node (lf 1035923583015338118) (lf 1008926172627337306) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630405) (lf 9150449853951027707962) (lf 1630405) (lf 1630405)) (node (lf 15369789637) (lf 8191029985643268849676) (lf 15369789637) (lf 15369789637))) (node (node (lf 12013707411) (lf 3539291) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 8412553052910864777244) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 8486457149184428113996) (lf 16040714443) (lf 16040714443)) (node (lf 15235375275) (lf 8560036929110215540756) (lf 15235375275) (lf 15235375275))) (node (node (lf 972865490509791368) (lf 1026906486007955484) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9076653869361651925158) (lf 918839882200645672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 8486529217773582450784) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023635) (lf 828750302701420570) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1597587) (lf 3211535) (lf 972881985465417790) (lf 1597587)) (node (lf 53330676293649) (lf 12483354682) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033730115) (lf 9150548925446248644652) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162959) (lf 7969714090555602108424) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 139275) (lf 3522875) (lf 139275) (lf 139275)) (node (lf 10994466657705893576714) (lf 1080989263955099748) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1777801) (lf 9150548933142830039098) (lf 1777801) (lf 1777801)) (node (lf 131407277777095) (lf 6272640659568023879692) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10537312403) (lf 3457383) (lf 10537312403) (lf 10537312403)) (node (lf 91882494649641645491191824) (lf 8486421093999130017820) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1843345) (lf 125358016593996) (lf 1843345) (lf 1843345)) (node (lf 1941677) (lf 7231844335302459260950) (lf 1941677) (lf 1941677))) (node (node (lf 102814874558611) (lf 112159246352424) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 963886874261880872) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384981) (lf 9150666050922397696102) (lf 14564384981) (lf 14564384981)) (node (lf 16712130791) (lf 1044936278955327514) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 13221601413) (lf 3162395) (lf 1044953873154637912) (lf 13221601413)) (node (lf 123708011454621) (lf 981896878013235276) (lf 123708011454621) (lf 123708011454621)) (node (lf 11953940565910645915652) (lf 102266795671606) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1585320401323098144) (lf 972878683709308936) (lf 1585320401323098144) (lf 1585320401323098144))) (node (node (lf 1302667) (lf 3342661) (lf 1302667) (lf 1302667)) (node (lf 59926672416811) (lf 16107266160) (lf 59926672416811) (lf 59926672416811)) (node (lf 42336231399437) (lf 8855355995265201438784) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266164902) (lf 855785093665898508) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10256777044238822162438) (lf 3506547) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1532083) (lf 8265123215508996046876) (lf 1532083) (lf 1532083)) (node (lf 14698569875) (lf 9150593983432754987092) (lf 14698569875) (lf 14698569875)) (node (lf 132507192058031) (lf 7453277321781414592534) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 51129505521691) (lf 1105960) (lf 51129505521691) (lf 51129505521691)) (node (lf 4094124061) (lf 1080987063388209192) (lf 4094124061) (lf 4094124061)) (node (lf 52232909840411) (lf 792714906532446228) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153058410315055288) (lf 972878685319921696) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 1188972292462395396) (lf 3227943) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1417349) (lf 1026937272601968724) (lf 1417349) (lf 1417349)) (node (lf 8412670172895966150788) (lf 8855401025763917086774) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876195) (lf 828743704692031500) (lf 1876195) (lf 1876195))) (node (node (lf 3288604689) (lf 3490125) (lf 3288604689) (lf 3288604689)) (node (lf 15906218125) (lf 7527046286976412385308) (lf 15906218125) (lf 15906218125)) (node (lf 14832738445) (lf 119859653066816) (lf 14832738445) (lf 14832738445)) (node (lf 136904835916005) (lf 6493929535256949604372) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12416458903) (lf 3506557) (lf 12416458903) (lf 12416458903)) (node (lf 101717107957927) (lf 963864884028997672) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 8855446079352376918102) (lf 1761367) (lf 1761367)) (node (lf 16175177961) (lf 8191210135125922136086) (lf 16175177961) (lf 16175177961))) (node (node (lf 88521223348365) (lf 837769595577647158) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911309487) (lf 7084387488397454164012) (lf 105015911309487) (lf 105015911309487)) (node (lf 1810525) (lf 5682227753418909384712) (lf 1810525) (lf 1810525)) (node (lf 17249018097) (lf 882806693175001126) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1138821) (lf 3211529) (lf 1044936280431722544) (lf 1138821)) (node (lf 10805829783) (lf 918836587893719098) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744801) (lf 8855355984270085161004) (lf 141300197744801) (lf 141300197744801)) (node (lf 14832738461) (lf 8191029983444245594120) (lf 14832738461) (lf 14832738461))) (node (node (lf 95118293082253) (lf 3211569) (lf 95118293082253) (lf 95118293082253)) (node (lf 26940786663433) (lf 1080983764853276683) (lf 26940786663433) (lf 26940786663433)) (node (lf 1777863) (lf 8412634134196832010298) (lf 1777863) (lf 1777863)) (node (lf 1062977070778040516) (lf 7010456379322219577356) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 14161207443) (lf 3318163) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 7822284264148849655836) (lf 12819226791) (lf 12819226791)) (node (lf 1695949) (lf 8265105227498765598796) (lf 1695949) (lf 1695949)) (node (lf 129757540335786) (lf 972878684514615316) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 972878685320413320) (lf 1080949681536499740) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 9076653868811560468630) (lf 1026926274868150312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 8855473106447699329120) (lf 1777753) (lf 1777753)) (node (lf 1728691) (lf 8560009910810986151962) (lf 1728691) (lf 1728691)))) (node (node (node (lf 872488965) (lf 3326223) (lf 909834889216999492) (lf 872488965)) (node (lf 10625756967207516225552) (lf 954868683447631936) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161584323) (lf 9150593961442522431532) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708973774) (lf 828753600028393480) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 253963) (lf 3309887) (lf 253963) (lf 253963)) (node (lf 11745468587) (lf 15301640203) (lf 11745468587) (lf 11745468587)) (node (lf 50033081294923) (lf 8855464078357723643962) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108608413863) (lf 8191102043237306908684) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1286293) (lf 3162479) (lf 1286293) (lf 1286293)) (node (lf 132504104607919) (lf 7896161312436369653788) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728595) (lf 9150666036628746534988) (lf 1728595) (lf 1728595)) (node (lf 15906676941) (lf 8781370837496880168982) (lf 15906676941) (lf 15906676941))) (node (node (lf 120407194820755) (lf 117653515862027) (lf 120407194820755) (lf 120407194820755)) (node (lf 94905178115550791936065562) (lf 1080980466318344232) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711885015) (lf 792708309462679560) (lf 16711885015) (lf 16711885015)) (node (lf 16577781943) (lf 7010510433512864399392) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 73735) (lf 3293467) (lf 1071984267011932264) (lf 73735)) (node (lf 8265006124671624773776) (lf 1026932874287022156) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15369543875) (lf 8265060179407863906358) (lf 15369543875) (lf 15369543875)) (node (lf 123710025179297) (lf 7453340364479616499720) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1433735) (lf 3260743) (lf 1433735) (lf 1433735)) (node (lf 11068532865974057410602) (lf 774704900767809564) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 12249124504285601153092) (lf 8265096213702441074752) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 66527500755045) (lf 972878683977744396) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12282159251) (lf 3424633) (lf 12282159251) (lf 12282159251)) (node (lf 12282388643) (lf 8486511165991677591580) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 9150611997831264501844) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974385) (lf 8781442895090918227990) (lf 1974385) (lf 1974385))) (node (node (lf 18143888187405) (lf 918828887084204043) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 1080989262411497512) (lf 1564735) (lf 1564735)) (node (lf 122610379350219) (lf 101166210785318) (lf 122610379350219) (lf 122610379350219)) (node (lf 1007675) (lf 7305766425083811184672) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1138699) (lf 3375401) (lf 1138699) (lf 1138699)) (node (lf 1368103) (lf 14228185172) (lf 1368103) (lf 1368103)) (node (lf 12027736550504384708614) (lf 8412724203990356328502) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15504007363) (lf 7453151215494289850380) (lf 15504007363) (lf 15504007363))) (node (node (lf 1187981) (lf 3473749) (lf 1187981) (lf 1187981)) (node (lf 3288719399) (lf 8412490002516081475612) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 8486529200181396406336) (lf 5302214727) (lf 5302214727)) (node (lf 16712016103) (lf 8781325800401094754324) (lf 16712016103) (lf 16712016103))) (node (node (lf 14564139159) (lf 774704900767711243) (lf 14564139159) (lf 14564139159)) (node (lf 135802505339063) (lf 1116987273641295912) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232641372183) (lf 125358687682646) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248952497) (lf 7969876227838769135638) (lf 17248952497) (lf 17248952497))) (node (node (lf 990879889489084564) (lf 954863185621057590) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 864796144299327646) (lf 8412553061706957799468) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6241869853) (lf 6493884492663606050824) (lf 6241869853) (lf 6241869853)) (node (lf 17248952513) (lf 999900283486847014) (lf 17248952513) (lf 17248952513)))))) (node (node (node (node (node (lf 155653) (lf 3195139) (lf 8560172046994641551398) (lf 155653)) (node (lf 2214846491) (lf 1008906381418037302) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 7896071249239915102252) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241820701) (lf 6493920521460625080328) (lf 6241820701) (lf 6241820701))) (node (node (lf 1155211) (lf 3162411) (lf 1155211) (lf 1155211)) (node (lf 88859811084653856798556166) (lf 1026938371845161046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503777987) (lf 126456051843126) (lf 15503777987) (lf 15503777987)) (node (lf 59930162520133) (lf 5903633720499123699724) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1450129) (lf 3277145) (lf 1450129) (lf 1450129)) (node (lf 7449468971) (lf 7084369465202851627036) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 9150666030031676768320) (lf 7449862223) (lf 7449862223)) (node (lf 1117024664621465828) (lf 6125039689778361270292) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14563844233) (lf 837755301926486044) (lf 14563844233) (lf 14563844233)) (node (lf 105015642841239) (lf 954865381221548072) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631447) (lf 136353804124246) (lf 122609976631447) (lf 122609976631447)) (node (lf 1007715) (lf 8191246163922941165590) (lf 1007715) (lf 1007715)))) (node (node (node (lf 1204359) (lf 3178765) (lf 8560172052492199690288) (lf 1204359)) (node (lf 14966579355) (lf 981886982677020730) (lf 14966579355) (lf 14966579355)) (node (lf 869299194036617376) (lf 8412670155297269645356) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 105784551419033653416149022) (lf 7010456377123196321800) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 112711552835717) (lf 3408183) (lf 112711552835717) (lf 112711552835717)) (node (lf 1333122667527872550) (lf 1035951068926492768) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 15637995657) (lf 8412670162993851039802) (lf 15637995657) (lf 15637995657)) (node (lf 61029808136231) (lf 6125039685380314759180) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1243008891726479364) (lf 3514795) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 35737416622121) (lf 8855301932278463594524) (lf 35737416622121) (lf 35737416622121)) (node (lf 1843405) (lf 119860458373196) (lf 1843405) (lf 1843405)) (node (lf 7584194605) (lf 8559982887014198624278) (lf 7584194605) (lf 7584194605))) (node (node (lf 85231410240267290920763402) (lf 10469212171) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184567) (lf 954875276826345512) (lf 136902151184567) (lf 136902151184567)) (node (lf 1549291054346977364) (lf 136354475212896) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2023543) (lf 828759098794573850) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630683653) (lf 3326229) (lf 972886383511928902) (lf 4630683653)) (node (lf 12953329823) (lf 1116998269764829248) (lf 12953329823) (lf 12953329823)) (node (lf 14161633475) (lf 8855473077860397006892) (lf 14161633475) (lf 14161633475)) (node (lf 1004422578034032798) (lf 8191120055436793167880) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 647215) (lf 3473729) (lf 647215) (lf 647215)) (node (lf 11745452195) (lf 15436144742) (lf 11745452195) (lf 11745452195)) (node (lf 120410282221763) (lf 131953878499386) (lf 120410282221763) (lf 120410282221763)) (node (lf 135805726941351) (lf 7453250294686092181516) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10537312389) (lf 3342703) (lf 10537312389) (lf 10537312389)) (node (lf 1080969475564880044) (lf 8855392004271011168284) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14698586323) (lf 9150548947436481200212) (lf 14698586323) (lf 14698586323)) (node (lf 1648379043718479918) (lf 7305676347593705472022) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 8043618172539944263818) (lf 125353654517800) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104466155454634) (lf 1117010363385823272) (lf 104466155454634) (lf 104466155454634)) (node (lf 1777877) (lf 792710508485935116) (lf 1777877) (lf 1777877)) (node (lf 1693419988264583272) (lf 8560036935707285307424) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 1237127) (lf 3522845) (lf 1237127) (lf 1237127)) (node (lf 1466531) (lf 13691314252) (lf 1466531) (lf 1466531)) (node (lf 15369609413) (lf 8265096208204882935862) (lf 15369609413) (lf 15369609413)) (node (lf 15101272225) (lf 8191264170624869285896) (lf 15101272225) (lf 15101272225))) (node (node (lf 7600842271574581133446) (lf 3244363) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879686315) (lf 981870486713860124) (lf 11879686315) (lf 11879686315)) (node (lf 14832738507) (lf 8265105220901695832128) (lf 14832738507) (lf 14832738507)) (node (lf 66528037642341) (lf 8191246158425383026700) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 118209782145171) (lf 3187075) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466517) (lf 9150611967044938924060) (lf 1466517) (lf 1466517)) (node (lf 117112149942421) (lf 9150666041026793046100) (lf 117112149942421) (lf 117112149942421)) (node (lf 1657386792527921200) (lf 972878684648833046) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 85837127663781805736280076) (lf 1008900880973791243) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11732417495893667069982) (lf 15435874344) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245001371) (lf 855780694075883568) (lf 122610245001371) (lf 122610245001371)) (node (lf 892989) (lf 828759099599880230) (lf 892989) (lf 892989))))) (node (node (node (node (lf 286731) (lf 3350935) (lf 1044936280029069354) (lf 286731)) (node (lf 2080595991) (lf 1080963975456096310) (lf 2080595991) (lf 2080595991)) (node (lf 11806208975238779502624) (lf 8855301941074556616748) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 14832853197) (lf 5682272789415183171592) (lf 14832853197) (lf 14832853197))) (node (node (lf 1155085) (lf 3309867) (lf 1155085) (lf 1155085)) (node (lf 127005875298467) (lf 14362402902) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023044291) (lf 7822284280641524072506) (lf 127008023044291) (lf 127008023044291)) (node (lf 13134604255219359170628) (lf 7231799293808627335180) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 1812127763) (lf 3440987) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 100066027552796) (lf 11879702699) (lf 11879702699)) (node (lf 1958095) (lf 8043735291414593568844) (lf 1958095) (lf 1958095)) (node (lf 16040878283) (lf 7969714097152671875092) (lf 16040878283) (lf 16040878283))) (node (node (lf 14564139169) (lf 963856091224653852) (lf 14564139169) (lf 14564139169)) (node (lf 135802505322647) (lf 1080966172666970152) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 126458467762266) (lf 135804116066455) (lf 135804116066455)) (node (lf 679987) (lf 8781623039076013375510) (lf 679987) (lf 679987)))) (node (node (node (lf 1335435) (lf 3293453) (lf 882809992917844030) (lf 1335435)) (node (lf 1318945) (lf 1080966172666970123) (lf 1318945) (lf 1318945)) (node (lf 1153027619828400288) (lf 116559775957036) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123710025195735) (lf 6493974564656153624584) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 7527046280383705464964) (lf 3391803) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 32438747504683) (lf 15033171979) (lf 32438747504683) (lf 32438747504683)) (node (lf 14564237449) (lf 116560715481146) (lf 14564237449) (lf 14564237449)) (node (lf 128108608643271) (lf 7453205258689818394636) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10537312403) (lf 3457381) (lf 10537312403) (lf 10537312403)) (node (lf 62126769446953) (lf 7896125283639350624284) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101173905) (lf 123158993305676) (lf 15101173905) (lf 15101173905)) (node (lf 1974509) (lf 6493974572352735019030) (lf 1974509) (lf 1974509))) (node (node (lf 87421711769747) (lf 102263641554984) (lf 87421711769747) (lf 87421711769747)) (node (lf 2039993) (lf 1080976068271767592) (lf 2039993) (lf 2039993)) (node (lf 123709622509781) (lf 9150666049822886068324) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986798679) (lf 909828290133966874) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13221568645) (lf 3277079) (lf 999910180299456586) (lf 13221568645)) (node (lf 15100813469) (lf 12886040640) (lf 15100813469) (lf 15100813469)) (node (lf 55531042086981) (lf 136350985551916) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457348696) (lf 855785093397463048) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1302673) (lf 3178821) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 1117024658312331376) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 8265060184905422045248) (lf 14698504387) (lf 14698504387)) (node (lf 9076870068535266394278) (lf 828759097855049740) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (node (lf 1080969475564863632) (lf 8486466129995403804700) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14430134467) (lf 119860995244116) (lf 14430134467) (lf 14430134467)) (node (lf 16175194319) (lf 7010555464011580047382) (lf 16175194319) (lf 16175194319))) (node (node (lf 18143888236565) (lf 131950724382760) (lf 18143888236565) (lf 18143888236565)) (node (lf 855786745484361882) (lf 14630469672) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711950553) (lf 909804098797781004) (lf 16711950553) (lf 16711950553)) (node (lf 141303956185273) (lf 882806692772347936) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 9740061023700435124228) (lf 3277089) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15235080355) (lf 1008922873824018516) (lf 15235080355) (lf 15235080355)) (node (lf 15369543813) (lf 116560447045686) (lf 15369543813) (lf 15369543813)) (node (lf 6913040483) (lf 6124985642184786214924) (lf 6913040483) (lf 6913040483))) (node (node (lf 3288473613) (lf 3375437) (lf 3288473613) (lf 3288473613)) (node (lf 11879686285) (lf 10469310492) (lf 11879686285) (lf 11879686285)) (node (lf 112713566560397) (lf 9150548936441364922432) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282160193960349040680) (lf 8781559983183671934988) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 12416376981) (lf 3416479) (lf 12416376981) (lf 12416376981)) (node (lf 34638307581975) (lf 136349911810076) (lf 34638307581975) (lf 34638307581975)) (node (lf 972894631594852500) (lf 119861129461846) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507192074417) (lf 7231979443291280621590) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88521223397517) (lf 11543085063) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691405471) (lf 7527091331768779194412) (lf 106115691405471) (lf 106115691405471)) (node (lf 999920078253801626) (lf 127555697860712) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 2105565) (lf 8191147093527231856678) (lf 2105565) (lf 2105565))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 909828291610361904) (lf 548899)) (node (lf 6375596055) (lf 12214255627) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744825) (lf 8265060173910305767468) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101304989) (lf 7010438362724686807048) (lf 15101304989) (lf 15101304989))) (node (node (lf 80999653353768227677749252) (lf 3506477) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1035927981061849222) (lf 1026940570868416602) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564253893) (lf 105565599039546) (lf 14564253893) (lf 14564253893)) (node (lf 15906709733) (lf 8781325796003048243212) (lf 15906709733) (lf 15906709733))) (node (node (lf 14161191059) (lf 3162463) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 9150422815860589019164) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 8855392030659290234956) (lf 14966972615) (lf 14966972615)) (node (lf 130857723248842) (lf 7969759133148945661972) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 972878685320429716) (lf 1026906483658555403) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9076653869361651925142) (lf 954868679756480552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 8855464099248444571744) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023603) (lf 7010483408616565243930) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1597603) (lf 3244303) (lf 999903583229689918) (lf 1597603)) (node (lf 10625612834976808796176) (lf 12482723851) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033746499) (lf 117659287601196) (lf 5033746499) (lf 5033746499)) (node (lf 123710025162911) (lf 8560009900915381501960) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 253969) (lf 3162431) (lf 253969) (lf 253969)) (node (lf 10994520702001000833034) (lf 1080989264223535204) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1908873) (lf 117660227125306) (lf 1908873) (lf 1908873)) (node (lf 131407277777063) (lf 6494001588452941152268) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 117108525670547) (lf 3539303) (lf 117108525670547) (lf 117108525670547)) (node (lf 91882494649641645491159056) (lf 8855355975473992138780) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1974417) (lf 8855473095452583051340) (lf 1974417) (lf 1974417)) (node (lf 16175177957) (lf 7305631311597431685142) (lf 16175177957) (lf 16175177957))) (node (node (lf 120407060603027) (lf 116557292929064) (lf 120407060603027) (lf 120407060603027)) (node (lf 94905178124558541550665770) (lf 1008922871206674472) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272279) (lf 131956831289446) (lf 15101272279) (lf 15101272279)) (node (lf 16712130775) (lf 8191210137324945391642) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1220741) (lf 3195163) (lf 1071975470918910040) (lf 1220741)) (node (lf 12953329809) (lf 981896874993221643) (lf 12953329809) (lf 12953329809)) (node (lf 11953940565911115702276) (lf 7527136373262611120182) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15101321437) (lf 999900281473581064) (lf 15101321437) (lf 15101321437))) (node (node (lf 1433739) (lf 3162439) (lf 1433739) (lf 1433739)) (node (lf 33538393350157) (lf 16644104312) (lf 33538393350157) (lf 33538393350157)) (node (lf 59928551710733) (lf 9150503900445091135552) (lf 59928551710733) (lf 59928551710733)) (node (lf 9076870067985174806694) (lf 882806691430170636) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10256777044239291965446) (lf 3252619) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1466531) (lf 8412697168098940895260) (lf 1466531) (lf 1466531)) (node (lf 8043744303020015894674) (lf 123159530176596) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040911055) (lf 7969786155846221561878) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944730714125) (lf 327691) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362575917) (lf 1117015860944044072) (lf 4362575917) (lf 4362575917)) (node (lf 104576584825608357357961290) (lf 792716006044074006) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1121531562716496056) (lf 999900283084193824) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1188972292932182022) (lf 3260711) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1876141) (lf 1035944471588290644) (lf 1876141) (lf 1876141)) (node (lf 1630279) (lf 9150548930943806783542) (lf 1630279) (lf 1630279)) (node (lf 15369789635) (lf 7010429357724455305228) (lf 15369789635) (lf 15369789635))) (node (node (lf 9731940489) (lf 3375445) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693907596) (lf 7822194192156302082076) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15906480269) (lf 8486511185782886891584) (lf 15906480269) (lf 15906480269)) (node (lf 15638257893) (lf 7010438369321756573716) (lf 15638257893) (lf 15638257893))) (node (node (lf 14563942551) (lf 3539325) (lf 14563942551) (lf 14563942551)) (node (lf 101717107957911) (lf 1026915279751708712) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775721031) (lf 9150593984532266614870) (lf 52232775721031) (lf 52232775721031)) (node (lf 16175177905) (lf 8560145016600784257046) (lf 16175177905) (lf 16175177905))) (node (node (lf 121506840682645) (lf 864791193341919286) (lf 121506840682645) (lf 121506840682645)) (node (lf 105015911309471) (lf 7527109346167288709164) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321755) (lf 5903588682303826657288) (lf 6510321755) (lf 6510321755)) (node (lf 17249018081) (lf 891813892429758502) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 1071957878195994672) (lf 1204357)) (node (lf 12819112095) (lf 954865384644313146) (lf 12819112095) (lf 12819112095)) (node (lf 106115288670369) (lf 9150503889449974857772) (lf 106115288670369) (lf 106115288670369)) (node (lf 8265136760400524181660) (lf 6125012661583527231496) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 112710479126669) (lf 3244337) (lf 112710479126669) (lf 112710479126669)) (node (lf 57727649128487) (lf 14630838362) (lf 57727649128487) (lf 57727649128487)) (node (lf 1908935) (lf 9150503897146556252218) (lf 1908935) (lf 1908935)) (node (lf 1892455) (lf 7305604284502109274124) (lf 1892455) (lf 1892455))) (node (node (lf 12013756563) (lf 3375457) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 7896071240443822080028) (lf 16040452263) (lf 16040452263)) (node (lf 15101190349) (lf 8412679180088710447180) (lf 15101190349) (lf 15101190349)) (node (lf 130857051963562) (lf 5903651740395191353366) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1269787) (lf 1080949679992307723) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 1035933474257109032) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348821) (lf 9150621011627589025888) (lf 53332287348821) (lf 53332287348821)) (node (lf 135255098540210) (lf 828753601236353050) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 1409359877) (lf 3178773) (lf 972885284000301124) (lf 1409359877)) (node (lf 10625756967207516209168) (lf 963875882433953856) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15235326147) (lf 123156845821996) (lf 15235326147) (lf 15235326147)) (node (lf 8265145767599913156766) (lf 7010510420318724866056) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 385035) (lf 3350935) (lf 385035) (lf 385035)) (node (lf 102815948431523) (lf 15301959780) (lf 102815948431523) (lf 102815948431523)) (node (lf 99739700883462732043010058) (lf 125356808634426) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143526599) (lf 8560036924712169029644) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14295474325) (lf 3244399) (lf 14295474325) (lf 14295474325)) (node (lf 106114751766673) (lf 8043735265026314502172) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 131955086458956) (lf 5839167571) (lf 5839167571)) (node (lf 15906480301) (lf 6494001593950499291158) (lf 15906480301) (lf 15906480301))) (node (node (lf 120409073901723) (lf 119855827861544) (lf 120409073901723) (lf 120409073901723)) (node (lf 94905178124557991190806554) (lf 1117009263874179112) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777879) (lf 666609718516678668) (lf 1777879) (lf 1777879)) (node (lf 16577650871) (lf 7305658338692754096160) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 188423) (lf 3375389) (lf 8191327250706466537534) (lf 188423)) (node (lf 1335331) (lf 1035940073541779532) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 8412634131997808754742) (lf 117111747289283) (lf 117111747289283)) (node (lf 17248821471) (lf 8191210127429340741640) (lf 17248821471) (lf 17248821471))) (node (node (lf 1695879) (lf 3293511) (lf 1695879) (lf 1695879)) (node (lf 11068532859376786292748) (lf 864776894657396764) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12249124504285601153036) (lf 8486457142587358347328) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 57731273498665) (lf 999900281742016524) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14429642899) (lf 3449251) (lf 14429642899) (lf 14429642899)) (node (lf 12282388627) (lf 8855446047466539712540) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632900) (lf 125358553464916) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 855785094336987158) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 33537319477261) (lf 954857688062918700) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738356244535) (lf 1117018059967332392) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610379350171) (lf 101166210834470) (lf 122610379350171) (lf 122610379350171)) (node (lf 1007725) (lf 8781505950983259668512) (lf 1007725) (lf 1007725)))) (node (node (node (lf 106507) (lf 3408169) (lf 106507) (lf 106507)) (node (lf 56628540153895) (lf 14227767307) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736550504854511622) (lf 8486511180285328752694) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15504007331) (lf 7969660049559096819724) (lf 15504007331) (lf 15504007331))) (node (node (lf 11879456905) (lf 3490133) (lf 11879456905) (lf 11879456905)) (node (lf 4228259887) (lf 8855211860285916020764) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 8855464081656258527296) (lf 6375989323) (lf 6375989323)) (node (lf 136905372803301) (lf 828747003763834900) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10805747849) (lf 774704907143184412) (lf 10805747849) (lf 10805747849)) (node (lf 101717107859607) (lf 11543085096) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881991) (lf 9150621006130030886998) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445818464107210014896) (lf 8560172038198548529174) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 990879889489084556) (lf 954863185889493046) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 864796144299262110) (lf 9150422824656682041388) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510321749) (lf 7453115184498247565320) (lf 6510321749) (lf 6510321749)) (node (lf 17248821441) (lf 1044936279760633894) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 8560081977201117233194) (lf 286725)) (node (lf 2214846487) (lf 1026920779927552054) (lf 2214846487) (lf 2214846487)) (node (lf 35738221944865) (lf 8043645201829859950636) (lf 35738221944865) (lf 35738221944865)) (node (lf 6241755165) (lf 7453151213295266594824) (lf 6241755165) (lf 6241755165))) (node (node (lf 1269899) (lf 3195179) (lf 1269899) (lf 1269899)) (node (lf 88859811120685952419553286) (lf 1035945571099918422) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430101703) (lf 131953610063926) (lf 14430101703) (lf 14430101703)) (node (lf 59930430971973) (lf 6272568601973985820684) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 1204243) (lf 3342681) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 7527091322972686172188) (lf 4228243495) (lf 4228243495)) (node (lf 1695947) (lf 131954281152576) (lf 1695947) (lf 1695947)) (node (lf 16040960227) (lf 828750302298767380) (lf 16040960227) (lf 16040960227))) (node (node (lf 14564139157) (lf 864776899690758172) (lf 14564139157) (lf 14564139157)) (node (lf 100617327796375) (lf 963872580610506792) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 8412724223781565628506) (lf 135804653068487) (lf 135804653068487)) (node (lf 1007699) (lf 8560181045397803286550) (lf 1007699) (lf 1007699)))) (node (node (node (lf 1335431) (lf 3195149) (lf 8560181059691454447664) (lf 1335431)) (node (lf 12819095703) (lf 1008908580441292858) (lf 12819095703) (lf 12819095703)) (node (lf 1153027620231119024) (lf 8486457131592242069548) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12913153249393756454942) (lf 7453178234893030866952) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 112711552966797) (lf 3424567) (lf 112711552966797) (lf 112711552966797)) (node (lf 1333122667058085896) (lf 1080987063388209163) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1777861) (lf 8486457139288823463994) (lf 1777861) (lf 1777861)) (node (lf 108203214782563847118798886) (lf 828750301761896460) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10182981046450943836164) (lf 3375461) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737416605737) (lf 9150449837458353291292) (lf 35737416605737) (lf 35737416605737)) (node (lf 1974477) (lf 8412724216084984234060) (lf 1974477) (lf 1974477)) (node (lf 7315693645) (lf 8781343815899115896854) (lf 7315693645) (lf 7315693645))) (node (node (lf 85232590831888008332066826) (lf 10470121500) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 963882476215304232) (lf 16711622839) (lf 16711622839)) (node (lf 1549304248486510676) (lf 8855473108646722584676) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 8121147495) (lf 855785094605422618) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 9463472261) (lf 3162391) (lf 999907981276201030) (lf 9463472261)) (node (lf 15100813471) (lf 1116998270033264704) (lf 15100813471) (lf 15100813471)) (node (lf 15235375299) (lf 126455380754476) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 828759097586614280) (lf 1843297) (lf 1843297))) (node (node (lf 81605370723245044590002182) (lf 3506497) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550791339) (lf 15435874315) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 136351925076026) (lf 13758980291) (lf 13758980291)) (node (lf 131407143297191) (lf 7969759128750899150860) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 117108525670533) (lf 3408241) (lf 117108525670533) (lf 117108525670533)) (node (lf 1080961229026328720) (lf 9150539909450900865052) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916739) (lf 117661971955796) (lf 14295916739) (lf 14295916739)) (node (lf 13503521126143398363182) (lf 8560054944608236683286) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 8043618171440365453450) (lf 126452897726504) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 104466155454618) (lf 14362001448) (lf 104466155454618) (lf 104466155454618)) (node (lf 16711885013) (lf 101164466003980) (lf 16711885013) (lf 16711885013)) (node (lf 1693419988264583256) (lf 828759099197227040) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 1368199) (lf 3178785) (lf 1368199) (lf 1368199)) (node (lf 1859747) (lf 13690830859) (lf 1859747) (lf 1859747)) (node (lf 13758931077) (lf 8412670160794827784246) (lf 13758931077) (lf 13758931077)) (node (lf 17248821409) (lf 5534689831825006821388) (lf 17248821409) (lf 17248821409))) (node (node (lf 1187857) (lf 3260747) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 1008892084880736284) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906480331) (lf 8412679173491640680512) (lf 15906480331) (lf 15906480331)) (node (lf 62129454227497) (lf 7969903243938975268876) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7896026205551422750854) (lf 3219847) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515669) (lf 125354795368476) (lf 1515669) (lf 1515669)) (node (lf 121510330671253) (lf 131955623329876) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107241) (lf 999900282413105174) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85837127663780156267462668) (lf 1080958477629521964) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11732412989545260630046) (lf 1117024657037197352) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 120410684874907) (lf 855780694478536752) (lf 120410684874907) (lf 120410684874907)) (node (lf 761917) (lf 7010555472807673069606) (lf 761917) (lf 761917))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 855785096081817648) (lf 548875)) (node (lf 4228112411) (lf 1116992772206690358) (lf 4228112411) (lf 4228112411)) (node (lf 1441187618913386528) (lf 9150449846254446313516) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14832853149) (lf 6272568599774962565128) (lf 14832853149) (lf 14832853149))) (node (node (lf 24740957921293) (lf 3391789) (lf 24740957921293) (lf 24740957921293)) (node (lf 127005875364007) (lf 14362001419) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023109831) (lf 8265006138411358617658) (lf 127008023109831) (lf 127008023109831)) (node (lf 13134604257418382426180) (lf 7305586270103599759372) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 10134659219) (lf 3473755) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 7084387479601361141788) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 8265096220299510841420) (lf 13893198023) (lf 13893198023)) (node (lf 16040878251) (lf 6494001592850987663380) (lf 16040878251) (lf 16040878251))) (node (node (lf 14564139145) (lf 981870490002604060) (lf 14564139145) (lf 14564139145)) (node (lf 135801968320663) (lf 1116994970222805032) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 131956025983066) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 111830139851395718072385586) (lf 8781695096670051434518) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1597579) (lf 3326221) (lf 891817192172601406) (lf 1597579)) (node (lf 53328528777233) (lf 1080966174479351866) (lf 53328528777233) (lf 53328528777233)) (node (lf 1597507) (lf 8265105209906579554348) (lf 1597507) (lf 1597507)) (node (lf 123710025195727) (lf 828750301493461000) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 7527046286980976582794) (lf 3440955) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 32438613270563) (lf 15033524320) (lf 32438613270563) (lf 32438613270563)) (node (lf 15637979273) (lf 8265105217603160948794) (lf 15637979273) (lf 15637979273)) (node (lf 128108608643239) (lf 7969714092754625363980) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1220755) (lf 3506533) (lf 1220755) (lf 1220755)) (node (lf 91880723694654925561987088) (lf 8265060165114212745244) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16174915729) (lf 8855464088253328293964) (lf 16174915729) (lf 16174915729)) (node (lf 1941733) (lf 828750302432985110) (lf 1941733) (lf 1941733))) (node (node (lf 102815008792731) (lf 102258474024971) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 1117004865827602472) (lf 16711688377) (lf 16711688377)) (node (lf 14564384981) (lf 131956697071716) (lf 14564384981) (lf 14564384981)) (node (lf 7986798647) (lf 972878684917268506) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 10000375941) (lf 3293463) (lf 1044946176573243466) (lf 10000375941)) (node (lf 106113677893777) (lf 954875280248963148) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953868503918561476612) (lf 7084387493895012302902) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 12986944728738600517664) (lf 882806691161735176) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 1433745) (lf 3195205) (lf 1433745) (lf 1433745)) (node (lf 33538393350187) (lf 16107233392) (lf 33538393350187) (lf 33538393350187)) (node (lf 8043708269824413548682) (lf 8412634137495366893632) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8781695141208057757862) (lf 7453277316283856453644) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10256632915856606773254) (lf 3359091) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3959873587) (lf 9150548916650155622428) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 8412724220483030745172) (lf 14430134419) (lf 14430134419)) (node (lf 16175194287) (lf 7231916392896497319958) (lf 16175194287) (lf 16175194287))) (node (node (lf 18143888236557) (lf 136348502523944) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362575931) (lf 1026943867054456872) (lf 4362575931) (lf 4362575931)) (node (lf 2040025) (lf 972854493581082636) (lf 2040025) (lf 2040025)) (node (lf 1153058410315186392) (lf 891813892027105312) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 1188959098322862084) (lf 3162407) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1417379) (lf 1026937272333533268) (lf 1417379) (lf 1417379)) (node (lf 117111747289221) (lf 8265105215404137693238) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778806307) (lf 6272559594774731063308) (lf 6778806307) (lf 6778806307))) (node (node (lf 2214731785) (lf 3391821) (lf 2214731785) (lf 2214731785)) (node (lf 15906250925) (lf 6862963500321660567580) (lf 15906250925) (lf 15906250925)) (node (lf 121509793849485) (lf 117660629778496) (lf 121509793849485) (lf 121509793849485)) (node (lf 13282196226605860028456) (lf 8781650055176219508748) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 14563860629) (lf 3441021) (lf 14563860629) (lf 14563860629)) (node (lf 11437512784544503578662) (lf 864785690750451752) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 990909030104334484) (lf 8412724221582542372950) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17248952559) (lf 7305766419586253045782) (lf 17248952559) (lf 17248952559))) (node (node (lf 86322065875085) (lf 11543085067) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372719) (lf 9150404810258172526636) (lf 106115691372719) (lf 106115691372719)) (node (lf 990912328639266970) (lf 5460866824533992112136) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1941725) (lf 8560081975002093977638) (lf 1941725) (lf 1941725))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 972878686393663536) (lf 77978150488493595035746308)) (node (lf 6375858207) (lf 12214951990) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 8412634126500250615852) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832804045) (lf 7305586267904576503816) (lf 14832804045) (lf 14832804045))) (node (node (lf 81000833945388945089052676) (lf 3522861) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1035927981531652230) (lf 1026940568519524363) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15637995717) (lf 7822338323837052616762) (lf 15637995717) (lf 15637995717)) (node (lf 15638241477) (lf 6272586616372495335436) (lf 15638241477) (lf 15638241477))) (node (node (lf 10403111059) (lf 3211615) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 102265050841116) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 9150539935839179931724) (lf 16040714439) (lf 16040714439)) (node (lf 130857723248810) (lf 8560081965106489327636) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 972878684649324680) (lf 1026906486276390940) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9076626847213796245654) (lf 963875879145439272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 9150612004428334268512) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1859795) (lf 7305631313796454940698) (lf 1859795) (lf 1859795)))) (node (node (node (lf 7158066364012550996100) (lf 3260687) (lf 1044939579503476798) (lf 7158066364012550996100)) (node (lf 10625756950164884652048) (lf 12483387450) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13356277955) (lf 119858310889516) (lf 13356277955) (lf 13356277955)) (node (lf 122610245099727) (lf 6272640657369000624136) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 385041) (lf 3244351) (lf 385041) (lf 385041)) (node (lf 10994520702000933650442) (lf 1117018061242564708) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1044953874094915720) (lf 119859250413626) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 135805324288199) (lf 828753600296828940) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14295408787) (lf 3309929) (lf 14295408787) (lf 14295408787)) (node (lf 106114751783085) (lf 9150503880653881835548) (lf 106114751783085) (lf 106114751783085)) (node (lf 16175079569) (lf 9150621000632472748108) (lf 16175079569) (lf 16175079569)) (node (lf 16175177933) (lf 7969714098252183502870) (lf 16175177933) (lf 16175177933))) (node (node (lf 120409073885339) (lf 116553870016523) (lf 120409073885339) (lf 120409073885339)) (node (lf 94905178124558541550665754) (lf 1026937269984591912) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136904298930391) (lf 136354877866086) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130743) (lf 6494001599448057430048) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 13221666949) (lf 3244315) (lf 1044957171689521246) (lf 13221666949)) (node (lf 15100813457) (lf 981896878281670732) (lf 15100813457) (lf 15100813457)) (node (lf 13758931139) (lf 105565330604086) (lf 13758931139) (lf 13758931139)) (node (lf 123710025212065) (lf 1044936277747367944) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1695883) (lf 3211591) (lf 1695883) (lf 1695883)) (node (lf 59926672416781) (lf 16643981323) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132458639373) (lf 112163071557696) (lf 51132458639373) (lf 51132458639373)) (node (lf 1908841) (lf 891813890684928012) (lf 1908841) (lf 1908841))) (node (node (lf 84023517546408279781031942) (lf 3375481) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466515) (lf 119857237147676) (lf 1466515) (lf 1466515)) (node (lf 1744981) (lf 8486529211176512684116) (lf 1744981) (lf 1744981)) (node (lf 16040911023) (lf 8191147084731138834454) (lf 16040911023) (lf 16040911023))) (node (node (lf 33537051025429) (lf 1138728) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362575901) (lf 15033172008) (lf 4362575901) (lf 4362575901)) (node (lf 104576584825608357357961242) (lf 747685507328426016) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058409375531192) (lf 1044936279357980704) (lf 1153058409375531192) (lf 1153058409375531192)))) (node (node (node (lf 1122437) (lf 3309863) (lf 1122437) (lf 1122437)) (node (lf 1876101) (lf 1080980467862077524) (lf 1876101) (lf 1876101)) (node (lf 12027664488512300269574) (lf 117659958689846) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15369789603) (lf 7231790286609372577804) (lf 15369789603) (lf 15369789603))) (node (node (lf 10805715085) (lf 3391829) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 7895981168451274506268) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 8855446067257749012544) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803303) (lf 7231799298206673846292) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12416376969) (lf 3383707) (lf 12416376969) (lf 12416376969)) (node (lf 105015777091751) (lf 1035922479140667432) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775720983) (lf 123159664394326) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303419314353) (lf 8781505945485701529622) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 121506840682637) (lf 918834384642424843) (lf 121506840682637) (lf 121506840682637)) (node (lf 7084410014100092207262) (lf 7822257251347178405932) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6241869909) (lf 6124949611188743929864) (lf 6241869909) (lf 6241869909)) (node (lf 17249018049) (lf 909828290939273254) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1335429) (lf 3260681) (lf 7969849220534656024624) (lf 1335429)) (node (lf 14966595743) (lf 954865384912748602) (lf 14966595743) (lf 14966595743)) (node (lf 141300197695665) (lf 112161729380396) (lf 141300197695665) (lf 141300197695665)) (node (lf 1826911) (lf 6272586614173472079880) (lf 1826911) (lf 1826911))) (node (node (lf 112711552868493) (lf 3260721) (lf 112711552868493) (lf 112711552868493)) (node (lf 57727112241161) (lf 14630469643) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630345) (lf 112162668904506) (lf 1630345) (lf 1630345)) (node (lf 61029942616135) (lf 7453178237092054122508) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14161240211) (lf 3408225) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 8043645193033766928412) (lf 16040583343) (lf 16040583343)) (node (lf 16174932173) (lf 117661435084876) (lf 16174932173) (lf 16174932173)) (node (lf 1941613) (lf 828747003898052630) (lf 1941613) (lf 1941613))) (node (node (lf 32437539397651) (lf 1116978478555529244) (lf 32437539397651) (lf 32437539397651)) (node (lf 1515703) (lf 1080969471201902632) (lf 1515703) (lf 1515703)) (node (lf 66526426882133) (lf 126458870415456) (lf 66526426882133) (lf 66526426882133)) (node (lf 991349) (lf 8560036932408750424090) (lf 991349) (lf 991349)))) (node (node (node (lf 4630585349) (lf 3195157) (lf 999906881764573252) (lf 4630585349)) (node (lf 10805829789) (lf 981890281211904064) (lf 10805829789) (lf 10805829789)) (node (lf 13624729795) (lf 8855464070661142249516) (lf 13624729795) (lf 13624729795)) (node (lf 1008928926708973726) (lf 7305658325498614562824) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 647179) (lf 3375425) (lf 647179) (lf 647179)) (node (lf 11611234467) (lf 1080990363735162982) (lf 11611234467) (lf 11611234467)) (node (lf 12175202411205714526218) (lf 8855473085556978401338) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407143526567) (lf 828755799320117260) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1220741) (lf 3260783) (lf 1220741) (lf 1220741)) (node (lf 132504104607917) (lf 8265096193911231774748) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107603027) (lf 136353133035596) (lf 6107603027) (lf 6107603027)) (node (lf 1957999) (lf 828753600967917590) (lf 1957999) (lf 1957999))) (node (node (lf 120409073868947) (lf 123154631229480) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276699) (lf 14227767336) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885015) (lf 666609718919331852) (lf 16711885015) (lf 16711885015)) (node (lf 1117028512710705334) (lf 7453232291282698944544) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 319495) (lf 3391773) (lf 8560262132181328658494) (lf 319495)) (node (lf 2886000675) (lf 1080976069815566412) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 9150503894947532996662) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101321377) (lf 8560145008904202862600) (lf 15101321377) (lf 15101321377))) (node (node (lf 1433759) (lf 3342663) (lf 1433759) (lf 1433759)) (node (lf 90673421238059478307651596) (lf 918820090991149084) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939107644646129676) (lf 8855392024062220468288) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66528037642343) (lf 1044936278015803404) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12282224791) (lf 3473785) (lf 12282224791) (lf 12282224791)) (node (lf 12550824099) (lf 9150593952646429409308) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726248130400632852) (lf 8855473099850629562452) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792662171752) (lf 882806692101259286) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 51129505521677) (lf 954857684640038923) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738356244527) (lf 15301640232) (lf 35738356244527) (lf 35738356244527)) (node (lf 121510733373595) (lf 1044926381270302758) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007677) (lf 8560181050895361425440) (lf 1007677) (lf 1007677)))) (node (node (node (lf 221195) (lf 3424553) (lf 221195) (lf 221195)) (node (lf 56628540137507) (lf 14228217940) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217821735768159698950) (lf 123157516910646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859779) (lf 8191020978444014092300) (lf 1859779) (lf 1859779))) (node (node (lf 1187977) (lf 3539285) (lf 1187977) (lf 1187977)) (node (lf 7449485359) (lf 9150359765465805717532) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 125357211287616) (lf 7449731147) (lf 7449731147)) (node (lf 16175145189) (lf 7010456383720266088468) (lf 16175145189) (lf 16175145189))) (node (node (lf 12416458901) (lf 819740903148535836) (lf 12416458901) (lf 12416458901)) (node (lf 135802102669479) (lf 1116992771199516712) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881943) (lf 126458199326806) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007735) (lf 8781532967083465801750) (lf 1007735) (lf 1007735))) (node (node (lf 990878240020267148) (lf 963870384875814966) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864796144030826654) (lf 102266124582956) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321741) (lf 8190984947447971807240) (lf 6510321741) (lf 6510321741)) (node (lf 1157561459784024256) (lf 1071957877524906022) (lf 1157561459784024256) (lf 1157561459784024256)))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 972878685991010346) (lf 548869)) (node (lf 4228128799) (lf 1035927979182309430) (lf 4228128799) (lf 4228128799)) (node (lf 1441187619047702576) (lf 8265006130714777223212) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305051) (lf 8191020976244990836744) (lf 15101305051) (lf 15101305051))) (node (node (lf 1400971) (lf 3244331) (lf 1400971) (lf 1400971)) (node (lf 88859811120685952352403462) (lf 1080981567373705302) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503843527) (lf 136351656640566) (lf 15503843527) (lf 15503843527)) (node (lf 107598678076773038304280644) (lf 6493929530858903093260) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1543675923) (lf 3359067) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 8264961085922410414108) (lf 7449468967) (lf 7449468967)) (node (lf 1695943) (lf 136352327729216) (lf 1695943) (lf 1695943)) (node (lf 16040960203) (lf 7010483405318030360596) (lf 16040960203) (lf 16040960203))) (node (node (lf 12416458889) (lf 954848891969896476) (lf 12416458889) (lf 12416458889)) (node (lf 105015642742935) (lf 1008908577555300392) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976533143) (lf 123159932829786) (lf 122609976533143) (lf 122609976533143)) (node (lf 811091) (lf 8191264178321450680342) (lf 811091) (lf 811091)))) (node (node (node (lf 1597575) (lf 3244301) (lf 8560199074089963962416) (lf 1597575)) (node (lf 14966579351) (lf 1026922978950807610) (lf 14966579351) (lf 14966579351)) (node (lf 1153027620231119008) (lf 8855392013067104190508) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12913153249393488019486) (lf 8191047997842755108872) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 6346382602072256233604) (lf 3522871) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1333122667527872520) (lf 1117015861950873696) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 1908933) (lf 8855392020763685584954) (lf 1908933) (lf 1908933)) (node (lf 108203214755541699262988326) (lf 7010483400919983849484) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1243039678052057092) (lf 3391845) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 62125695672361) (lf 105563585773596) (lf 62125695672361) (lf 62125695672361)) (node (lf 1679505) (lf 8855446073854818779212) (lf 1679505) (lf 1679505)) (node (lf 7315693613) (lf 6125039690877872898070) (lf 7315693613) (lf 7315693613))) (node (node (lf 85232590957989897477251082) (lf 94567060045864) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1581241) (lf 1008918473160097832) (lf 1581241) (lf 1581241)) (node (lf 1549304248956297302) (lf 9150621013826612281444) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8121147479) (lf 882806692369694746) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 10000343173) (lf 3211543) (lf 1044943977549987910) (lf 10000343173)) (node (lf 10805813393) (lf 12886007872) (lf 10805813393) (lf 10805813393)) (node (lf 8338874188302428700867) (lf 9150666019036560490540) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018337) (lf 7010555456314998652936) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1187979) (lf 3522881) (lf 1187979) (lf 1187979)) (node (lf 12550758563) (lf 15436177510) (lf 12550758563) (lf 12550758563)) (node (lf 14698520779) (lf 7822338327135587500096) (lf 14698520779) (lf 14698520779)) (node (lf 135805189808295) (lf 8191120057635816423436) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14295474325) (lf 3441009) (lf 14295474325) (lf 14295474325)) (node (lf 8855301943827497320592) (lf 116558702215196) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916691) (lf 8265123246295321624660) (lf 14295916691) (lf 14295916691)) (node (lf 1648378493358686254) (lf 8781415873493153955862) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 8043618172539877081226) (lf 126453166161960) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466155389082) (lf 1008926169741606952) (lf 104466155389082) (lf 104466155389082)) (node (lf 16711950553) (lf 882782501033508876) (lf 16711950553) (lf 16711950553)) (node (lf 1693419988130267224) (lf 8560081971703559094304) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 1630343) (lf 3211553) (lf 1630343) (lf 1630343)) (node (lf 11476983971) (lf 13691347020) (lf 11476983971) (lf 11476983971)) (node (lf 15369674949) (lf 8486457137089800208438) (lf 15369674949) (lf 15369674949)) (node (lf 9445746397716005191840) (lf 5682263784414951669772) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1140957193) (lf 3293515) (lf 1140957193) (lf 1140957193)) (node (lf 11611234445) (lf 1026906483658653724) (lf 11611234445) (lf 11611234445)) (node (lf 13758980237) (lf 8486466149786613104704) (lf 13758980237) (lf 13758980237)) (node (lf 66527500738601) (lf 8191264172823892541452) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10805764245) (lf 3375485) (lf 10805764245) (lf 10805764245)) (node (lf 12349489300) (lf 126454307012636) (lf 12349489300) (lf 12349489300)) (node (lf 990910679573217476) (lf 136353669906516) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 141303419363561) (lf 1044936278686892054) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 85837127663781805736230924) (lf 1080958476085461003) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 106115691405495) (lf 16107044904) (lf 106115691405495) (lf 106115691405495)) (node (lf 999920078253867210) (lf 999895882554654768) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 14020074998952721350716) (lf 7305703377987562766374) (lf 14020074998952721350716) (lf 14020074998952721350716))))) (node (node (node (node (lf 286739) (lf 3482023) (lf 882806693846089776) (lf 286739)) (node (lf 6375596059) (lf 1116992772475125814) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 105564659515436) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305045) (lf 6493929528659879837704) (lf 15101305045) (lf 15101305045))) (node (node (lf 42334217707533) (lf 3440941) (lf 42334217707533) (lf 42334217707533)) (node (lf 819750800901554310) (lf 14362435670) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8486466157489704943750) (lf 8412580091001303466042) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13134604257418583777348) (lf 7453160222693544607756) (lf 13134604257418583777348) (lf 13134604257418583777348))) (node (node (lf 10403094675) (lf 3490139) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 7822257242551085383708) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 8412670172889455689804) (lf 14966972619) (lf 14966972619)) (node (lf 16040681643) (lf 828753600833699860) (lf 16040681643) (lf 16040681643))) (node (node (lf 828750302433935496) (lf 1008892087766876188) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 7010591510958326464662) (lf 12482723880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 136354072559706) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023651) (lf 6125039693076896153626) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1335443) (lf 3162383) (lf 909831590682116158) (lf 1335443)) (node (lf 53330676293661) (lf 1116994971498381370) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 8855401020266358947884) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195679) (lf 7010483398720960593928) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 7527046286980775231620) (lf 3506491) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90067113590792198824411146) (lf 1035953267949748324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1908953) (lf 8412679170193105797178) (lf 1908953) (lf 1908953)) (node (lf 135805726957799) (lf 8560009903114404757516) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 14295408787) (lf 3539301) (lf 14295408787) (lf 14295408787)) (node (lf 91882494582086001678942224) (lf 8412634117704157593628) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1974497) (lf 9150611993433217990732) (lf 1974497) (lf 1974497)) (node (lf 1941709) (lf 7010483406417541988374) (lf 1941709) (lf 1941709))) (node (node (lf 120407194837147) (lf 102263909990440) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 13690830888) (lf 1531963) (lf 1531963)) (node (lf 136903762043093) (lf 136354743648356) (lf 136903762043093) (lf 136903762043093)) (node (lf 7986667575) (lf 999900282681540634) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1155205) (lf 3326231) (lf 999917876880851032) (lf 1155205)) (node (lf 123705863938193) (lf 963882479503720524) (lf 123705863938193) (lf 123705863938193)) (node (lf 11953940561512599404548) (lf 7822257256844736544822) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1585320401457348640) (lf 891813890416492552) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 1695889) (lf 3227973) (lf 1695889) (lf 1695889)) (node (lf 26941055131661) (lf 16107044875) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 8486421113790339317824) (lf 1679437) (lf 1679437)) (node (lf 9076843046387410583718) (lf 8560081960708442816524) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10256777031044682629126) (lf 3391859) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1499315) (lf 117658213859356) (lf 1499315) (lf 1499315)) (node (lf 14698569923) (lf 8855446078252865290324) (lf 14698569923) (lf 14698569923)) (node (lf 132507192058063) (lf 7305703369191469744150) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 33537319477275) (lf 136348770959400) (lf 33537319477275) (lf 33537319477275)) (node (lf 4094124077) (lf 1035951066443415592) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 1044912087619141644) (lf 1794139) (lf 1794139)) (node (lf 1153058410315186360) (lf 909828290536620064) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 9740061023700435124228) (lf 3211559) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1876131) (lf 1026937269984591883) (lf 1876131) (lf 1876131)) (node (lf 125907840311429) (lf 8412679167994082541622) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 6493920523659648335884) (lf 15504023779) (lf 15504023779))) (node (node (lf 3288473609) (lf 3457357) (lf 3288473609) (lf 3288473609)) (node (lf 130304007577741) (lf 7084324429206577840156) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758931085) (lf 8265123235300205346880) (lf 13758931085) (lf 13758931085)) (node (lf 132506789404901) (lf 5903633724897170210836) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10805764233) (lf 3473789) (lf 10805764233) (lf 10805764233)) (node (lf 11437512784544503578646) (lf 954857684640038952) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990910679573102740) (lf 8486511197877514797142) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16175194289) (lf 7969849206241004863510) (lf 16175194289) (lf 16175194289))) (node (node (lf 121506572230797) (lf 11543863340) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691372703) (lf 100067101294636) (lf 106115691372703) (lf 106115691372703)) (node (lf 999919527894007962) (lf 5534653800828964536328) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17181802716) (lf 855785095410728998) (lf 17181802716) (lf 17181802716))))) (node (node (node (node (lf 1106053) (lf 3178761) (lf 999900284157935664) (lf 1106053)) (node (lf 10805829787) (lf 918836587625283642) (lf 10805829787) (lf 10805829787)) (node (lf 141300197744817) (lf 8486421102795223040044) (lf 141300197744817) (lf 141300197744817)) (node (lf 14832803997) (lf 7453160220494521352200) (lf 14832803997) (lf 14832803997))) (node (node (lf 81000834017446539126980612) (lf 3178801) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8486322024707295297670) (lf 1026940571136852058) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13356277897) (lf 8265060181606887161914) (lf 13356277897) (lf 13356277897)) (node (lf 15906676933) (lf 828747003226963980) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013723795) (lf 3277151) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 7527136358968959959068) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 116561923440716) (lf 16040845519) (lf 16040845519)) (node (lf 130857723052202) (lf 855785094202769428) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 972878685320429704) (lf 1035913685262712860) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9076653869361651826838) (lf 1008911876090232872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 125359358771296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859763) (lf 7969714100451206758426) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1089541) (lf 3293455) (lf 1071961177267748926) (lf 1089541)) (node (lf 10625756967207516225564) (lf 954868683179196480) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 13624713411) (lf 8412724198492798189612) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099679) (lf 6494001586253917896712) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 647185) (lf 3277119) (lf 647185) (lf 647185)) (node (lf 102816082665643) (lf 15301927012) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 123157785346106) (lf 1663051) (lf 1663051)) (node (lf 135805324288167) (lf 7453232280287582666764) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10537312389) (lf 3342697) (lf 10537312389) (lf 10537312389)) (node (lf 132503030849709) (lf 112160655638556) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080987069697327248) (lf 126457528238156) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16175177901) (lf 8560009908611962896406) (lf 16175177901) (lf 16175177901))) (node (node (lf 102815008776339) (lf 117656804573224) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178124558541550600218) (lf 1035944469373550632) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272279) (lf 136355548954736) (lf 15101272279) (lf 15101272279)) (node (lf 16577781975) (lf 828753601639006240) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1613957) (lf 3277083) (lf 1071978769453793374) (lf 1613957)) (node (lf 15101075617) (lf 1008918476045942860) (lf 15101075617) (lf 15101075617)) (node (lf 14295802051) (lf 7822338321638029361206) (lf 14295802051) (lf 14295802051)) (node (lf 15101321433) (lf 7305766411889671651336) (lf 15101321433) (lf 15101321433))) (node (node (lf 1302663) (lf 3227975) (lf 1302663) (lf 1302663)) (node (lf 11068316686594672508940) (lf 16644137080) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 59928551661581) (lf 7896161332227578953792) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129454243941) (lf 909828289194442764) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10671546515) (lf 3408249) (lf 10671546515) (lf 10671546515)) (node (lf 12550856883) (lf 8412724189696705167388) (lf 12550856883) (lf 12550856883)) (node (lf 51133264076869) (lf 8855464092651374805076) (lf 51133264076869) (lf 51133264076869)) (node (lf 1080995317645164718) (lf 8560081966206000955414) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 33537051025421) (lf 819749699509993516) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094009373) (lf 1035953265466703912) (lf 4094009373) (lf 4094009373)) (node (lf 104576584816600607743361050) (lf 792724802137096230) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007707) (lf 1071957877122252832) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1187977) (lf 3326247) (lf 1187977) (lf 1187977)) (node (lf 125355869618308) (lf 1117009264881107028) (lf 125355869618308) (lf 125355869618308)) (node (lf 12027736546106338197510) (lf 119858981978166) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892579) (lf 7305577262904345001996) (lf 1892579) (lf 1892579))) (node (node (lf 11879456909) (lf 3424597) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 8264916049926136627228) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 123158187999296) (lf 1695823) (lf 1695823)) (node (lf 16175145191) (lf 7305586274501646270484) (lf 16175145191) (lf 16175145191))) (node (node (lf 14563860617) (lf 85771235328007) (lf 14563860617) (lf 14563860617)) (node (lf 105015777091735) (lf 1080958476085461032) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 9150611998930776129622) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175145137) (lf 7305793441184017317910) (lf 16175145137) (lf 16175145137))) (node (node (lf 720662262378037388) (lf 918834388870463542) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 864796144299327662) (lf 8264979109117012951084) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6241869901) (lf 6272523563778688778248) (lf 6241869901) (lf 6241869901)) (node (lf 17248952545) (lf 972878685722574886) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1597573) (lf 3293449) (lf 8560145030894435418160) (lf 1597573)) (node (lf 10671579287) (lf 963872583899070522) (lf 10671579287) (lf 10671579287)) (node (lf 141300197695649) (lf 7896161321232462676012) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332690034775) (lf 6493947543058389352456) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 95118293049477) (lf 3309873) (lf 95118293049477) (lf 95118293049477)) (node (lf 57727649128457) (lf 14630871130) (lf 57727649128457) (lf 57727649128457)) (node (lf 15638143175) (lf 7896161328929044070458) (lf 15638143175) (lf 15638143175)) (node (lf 61029942616103) (lf 7969687071156861091852) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7748434236364146507923) (lf 3440993) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 8265006121918684200988) (lf 1450033) (lf 1450033)) (node (lf 1843407) (lf 8265123241897275113548) (lf 1843407) (lf 1843407)) (node (lf 7584194661) (lf 7010456384819777716246) (lf 7584194661) (lf 7584194661))) (node (node (lf 50031738724379) (lf 1116978478823964700) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622839) (lf 1116998268757737512) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769431) (lf 9150666047623862812768) (lf 66526963769431) (lf 66526963769431)) (node (lf 958565) (lf 828755800259641370) (lf 958565) (lf 958565)))) (node (node (node (lf 1409392645) (lf 3227925) (lf 1044942878038360132) (lf 1409392645)) (node (lf 106113677910173) (lf 1008911878976176192) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161600707) (lf 9150611975841031946284) (lf 14161600707) (lf 14161600707)) (node (lf 1008928926708908190) (lf 8781397851398063046664) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 385055) (lf 3408193) (lf 385055) (lf 385055)) (node (lf 12550774955) (lf 1117019160485757030) (lf 12550774955) (lf 12550774955)) (node (lf 12175256455500754599946) (lf 9150620990736868098106) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 127008828350631) (lf 7231889365801174908940) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14295408773) (lf 3285391) (lf 14295408773) (lf 14295408773)) (node (lf 132504104607889) (lf 8412670146501176623132) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107619411) (lf 8412679184486756958292) (lf 6107619411) (lf 6107619411)) (node (lf 1648379043718676526) (lf 7010510428015306260502) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 6862900449933387776138) (lf 125353386082344) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911211163) (lf 1008923970718318632) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272277) (lf 720652914447876108) (lf 15101272277) (lf 15101272277)) (node (lf 2039929) (lf 7969741125347505913888) (lf 2039929) (lf 2039929)))) (node (node (node (lf 581639) (lf 3440925) (lf 581639) (lf 581639)) (node (lf 1368227) (lf 1080976068271767563) (lf 1368227) (lf 1368227)) (node (lf 125908377182403) (lf 112162400469046) (lf 125908377182403) (lf 125908377182403)) (node (lf 141302345490593) (lf 8781505937789120135176) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1695903) (lf 3162443) (lf 1695903) (lf 1695903)) (node (lf 11068532865973856059404) (lf 954848888546983964) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12249124504285601103884) (lf 9150539929242110165056) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129454243881) (lf 7453340366678639755276) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14429708439) (lf 3506553) (lf 14429708439) (lf 14429708439)) (node (lf 12550824083) (lf 123155772080156) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726246480931749908) (lf 9150621005030519259220) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13577312605488510992432) (lf 891813891356016662) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 33537050976269) (lf 963864887317676076) (lf 33537050976269) (lf 33537050976269)) (node (lf 96111964126363120197550110) (lf 1080990361923141672) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245066955) (lf 101166881873968) (lf 122610245066955) (lf 122610245066955)) (node (lf 958525) (lf 8560262115688654241824) (lf 958525) (lf 958525)))) (node (node (node (lf 352267) (lf 3457321) (lf 352267) (lf 352267)) (node (lf 56628540203047) (lf 981902375571374166) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893165251) (lf 8855464076158700388406) (lf 13893165251) (lf 13893165251)) (node (lf 1859747) (lf 8559955859918876213260) (lf 1859747) (lf 1859747))) (node (node (lf 11879587985) (lf 3178841) (lf 11879587985) (lf 11879587985)) (node (lf 3154468903) (lf 94568469331996) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 8855473088855513284672) (lf 6375989319) (lf 6375989319)) (node (lf 16712016101) (lf 7305604288900155785236) (lf 16712016101) (lf 16712016101))) (node (node (lf 14563942549) (lf 819740903416971292) (lf 14563942549) (lf 14563942549)) (node (lf 135802102669463) (lf 12214255656) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 9150666042126304673878) (lf 119311441649815) (lf 119311441649815)) (node (lf 974947) (lf 7453376400973216923670) (lf 974947) (lf 974947))) (node (node (lf 990879889489035404) (lf 981884783653765174) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 860289795624386718) (lf 7527136367765052981292) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510321693) (lf 8559919828922833928200) (lf 6510321693) (lf 6510321693)) (node (lf 3162371) (lf 7969849215037097885734) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p39973 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33c1a451cf8d0209da8e6c039012d471607784f9238920e641c80c4a39701640a751c98ba218a28e3c369051d471614f880580b220128e1c3b1192547061938329174146fe41780c4a25b44b4141494f828e15b243ac96b129e1e32415c82b10e946f6076829905f244ea8ddc39d072546e602c803d00d945762018332a27701648ae891910ea0a0400780052275457602c881f109a45728a6d14d050922de49f88b6a36f1ddc1a251b58eee0d228d9d15310a9222e48c888a919f254c46751b18ed6427246ec8bb11b920c641880c4a35f463c20651ada2e608ca8d5c05901ce024c03691a99036209a8d3c10b02990abe1d882aea34b17cc29f861f0ba9468e30f8d96a23f019488f51a1861e0fea8cfc07f055d4676151919b90fe25728ccc3d3064a1032455c96b1155465e02c80ed040a08cc0a69195a2a621a2444c93f1111464e1cd8392a323222c415c919105545b604180f705d645b28c7c95911814636186828ea3171f0c8c4c7e712ae25ac4b4487f929621fa8c3c16b230b059c2134811902223ea88fc30d223d460e865864c921325ac48448bd8656101a454c8a912ea22f24acc95b12b120de41b80c4a30304841b348f592d623d28bfc13906cd20562038815115145f611083fea2f71b64842483d907a259440c51798a16038a8a1c5170c7d448e06580d12245221606291431109220e4b18882a2ef195c2c9517584ba1a8c143487192a621c28b9c8691037254c40d517180b603148a88154a2df25d4454515b81be0ffa898c88522b60cba412c96510492496344878d226224928b6c04f014d458603f805d04ba4584158916b90de453e4b28884a29b453c438486d80ba4582405c203039a031404a882f12c6208a404c8dd018a202c41c480190da21d44008809102e236c8a6516990660312402c0c5105e20cc4008805102e235c8a6d14d00dd459e0628477106645964a988d6a2c721d448c88daa2c30974141515f886615e423e515d80d6000c0a6515b92ca22628acc08922af14140715155863201941ba911e900f201c062515392a621228a8c849229f254c4194807900e20d244fc809113d45360038476908b258c422514b80d644960629125102d452649f88569097234c4324807900e212c0a65137a26e21b28a3c20b029945164b1886c90a7259442948d392c6234a8a1c965106145064328234a27f03c411980c5224a21920e1c085038544f6425893f10e544ee0a6806b2273211489bc963102d44d6433913392ca20f2898c975129944be4048874a25b21d40628809106d44ae4138805107e048a0e3c085038d44a612e8280838f04540e35127865a031444b912592c620ba891c04d014d44860328319223f097c147494980ca0c6412f8290901f203c4a443f9810a071a1fbc3f901ba0fda453c7bb074205841ac83929027118430a856684d7204c453426984d209ac3cd511d8df21f32408c81112bd22f645e8408a23705841ca5119833e078288bc1390321445612381fea1ab4354454480d92b220344608406a2270d3c1b350f3845243f41fd464f8fce193c8798968a2231ed41cf87d0a21f1ed43fa83a30fa144363f28408a21705842c95109a16600d240ac8151179441e1958c3ca1d3098402782768b5f15042d790e8a20b04e487c51038a8243aa880c40906de43fe45e88a192ea228287ec0e10c8143ee11483fca1f30d4487bc3ab06cd43d647a90f392d62472878c22f081143be09d81f8a1db15042d890eb8c2e43a609d8568a1cb0e9c87250e786a243960a083668f8b1e743e250e38c161fba870c7b30b7a1fd486fc3a90fa123de4ad88f6920f241c4ba885aa1bb040421550db80a609da86cc90f124622ba86bc975120d43564ba8954a1a71c043e6433f901a22941b74339867e0ce407147658eca1fba868c3150591433e3e090cd8c96432e4ac895b123d098e13190c984c20f22863c5870b02047a2cac43d0b2934d686386d70dc634d2863cd390db234ca862c7f30fa9430e06580cf0c7d430628982270b0e18ea459c963116542fe46c90bd927e212a35ac6ab0d6a1e6a85dc21d0c7d42e606a80db006942de3cf868f216b1f9c494895b12d942ce13182650f3542c63d98638a15f145c07150ad8226154a855c78f0f2a1642854c509214f087431d50a58fea1f52851c7b10fa5244e4b18912a143032406b8258a13f037412c509d81fe106c1a4509b825a09b401a509986221d5a2cac0890a1a13322c7c5950f22163a84bc6650cc21fba84ac65b0ca61fba848c4910b1d18f60448437212118e631e80df0c71424e10e865d0a1218fa848c4e10a0a1332847c7e7080e25a44b588bea11b09d41378034a11718643f750898fce241c4ba8966a10f099c16450858f3a1f0c344908392ae249e4b58926a1031f5c2fb872920ff0b6483ec7e71122252c4b7507b8e7641e630887eea0ef1e643c8821f04420e4a28fc51f0a62038a83ac7f3074a41ce2e587d0a0e304740e04d718f2a1e4436786c906360a3a6a7d0711a9e16746b850718b3e16846a0506f8f3a1ea43e2506d99ba0f4c6134c0b87aa0f5c6054b2396460f4c57d506b8a8a151c01a50698e460ca43b143b38fb20d341ed83cd0765419e1338313052d41962f987d70c3e14fc2e950638e4217f426c506186521c8c16c505f84f60a8a3e0c79d0f81) (ReplayFast.packedGroup 6 0x4902948c1bf038604742f3439785fe09741d8836b072d4a3e1148640a4271fb433346c18cfe484a35dc6bb0d821e6a946c08303f94a2e30b87ee8883110421f879a910b01fc18083b111094a2689b8282a50f0dac8d3913d050147360fa91cd250b10843f751cd83ea1fbc84b877906920d2c07080a50a6d0bbe17791cc883b10743f74397872e0ad2941c53d0ba54a06207830f236b040c8da527f839a08ca93ec063044a038a93dc06d24f346a404a47758eea1fba93bc72f0e3149d687f8406a4e71cac34c52718ce21a62937c311068147e603191f8a4db1de43b987eea4d71dbc1a452698cba0962933c3b1060221444419267001e0ad2933c3b1041a068a932c3fb07fa498e1ab83c8a4c30fac071525f85da497638c879706cd493e187924ea4b71cd48455259845242ba92bc75724ab19dc38c48138b5a15044095253885e11d2928c74b01c5493e11491f0a49b04340b25217844a018c90b524b904a219a924c6010fcd491e28b9228a48b004c23a524387160e0c3cd50af863a42ba920c6710e3148fe41f8826a47b19dc367523b8e561c6291cc851034948de0848122a46b3b843508ee8a467053c89e8286a463033406583faa45f42cc13b522d8af205528a0c923228148ae2ac8124a4530c743ab5227829e46cc0d2522592321d0a911c435091d48861a883c8a43f09748a2888305020ad41b4921d875e0fd290dc5710d36123a8f9c0f523e50e5e1cb8886a3e702a49078258a3cb141c24751cd89e602aa8e5c509091d471628a80e2a2630bdc89882b0a37f1c7c49c51bd815618640fc51ab863a0fea8c8c72f0fdd44ae8958092a2eb206c039516181f213bc055515f81264644158515d8fce231c204443b887610e43cd514d863a0ff2896c7f10fa9426e4b689210c9538161b28e04872f21c4894438f871e1e4c1cb5061a2c611da419c0651065302e02e912c964701748a6480b81d2202a4bac0812389200602f880092e704f484d42af80fe0aba4b8c2fb22b925be04091e48c53140c314496b80be45d24b4c4fb22bd259603d91aa92c7019c8f9495b840a472a4a9c2052379252e03d91cc92870bfc8b0406b80b201aa038c05900e101b602c806c80e7016403945d38fae174a345c79f0d151a363cf868c834701f40d1428180ba0a0204bc07b012d0ac603f82b0834b01f40d241a980fa06a223cc05f08f111de02f8476812701ec04944bd810212f223ac05f08e911f602f847c88f7017c23d41a780fa069a143c05d050d0a0e02e8282850b0174142415580b605520a7c05b029d054602d815082a7016c0a9414d80b6053225dc0810975025603d80948ac31e842b0455f8f42157a2aec7a10ab90ad603f82b4897f020425f47c38f3a1f0a2ebc7d70bad17563eb85d487771f641dd43b98fb20ee21dbc7d9076d0ed63ec83b48f8f1e743e3455b8f42156a159c07f056525066058b22927f0f4c830468f8f3e1a3a343c79f0d0d1a263cf8688914b256c452487d92b621f2494c95b125124e64b5896891db25ac476488d92d6223242ec96b10b924064a98900907f254c41f492392c646fa3ffc9630ffd237e4b189389193258c46f48c79192231a458c8c91161225646488949103232444048639192218a490c9231241243e491890e91f7248c47d48f1924623c2430c92310c124c64a5893091df252c477492b929624aa401c975100522ee45d8942926f22ec49b490591762412468c8bb11a1246648c8940926b246449a4917927e245a481c93f120521ae49f886a802b259400a48cd92ca23323f3c9730fcd25b64b887e692d325a43f3496792ce1f9a4a8c96f0fcd25364b687e68f1b25443c64803929a1e3200ac80300291ffe3ff8014a35b03b402c91aca4330ec4106830107bd44a602e9128a28f042c02d9146a42b080c90a518d80ca46328d2c7d7234916be30b85aea1a3021c86850d38fe2434a266c089099902be04180ae8157020c055428f80ca0a3a14bc065052d0a4e032829285230194148429580ca0a52164c0870591421e043908682cb018c0b240a9810602a2053c083014d02b604180aca0e3021483841c1810a07020dfc085037d071604281c4a0cf01948335217863a45e28d6d1ad00d5381670281d31bf5485603e81090396068a909c67d006948463fe87ee9123252c448520f89e6425a906c7fb20f1482e2dc87b30f99482617d80f108060cb2903c7fb20f548160668756a34f083402e836b234d42a632e90a8a407213445c83e4891f019c24752018c7e19048ffc5490bd9222639882f290af222442b48b9923222e28fec7eb084923a645d88e890a3258c42851fb810a088c8f851f98432038a8fbc25f04ed47d62448592910b221415a48358a261b4a062c835018947ce081850701c547c608191c78a12038a424c3b11469210649f88409067016406280591066254c42491c7029947be2018232a3db01fc8b851eb91a6205a8f4c85311a9479e2b88642a32b465411c51e5886612fa8a6d14d018944a617f9128a3c7040c8ef51e191aa23864b288e0a3bf021c18580e2905f0164037c0c5105e258c40b806f000a44b28eec05923b945460629151029d235e062882f1066258c4a9881711ae4776036800708e9476e032830d01c50f8e20083e2a3b3040c07151d786d644ea8eac36b22e1474e12b8cb6a3a3)) (q (ReplayFast.packedGroup 6 0x34c04480870ff24f7e92b8716a3534f1c4c485a127c1252e01c806d2352252a92ed3df27c649729f2d24114094f8e04180850fda07ec0b381fca4bb0224043813924b944061e69100947f27ec2d08a02947328e42d08a3ea7c3021c0428fad200e0ec481851018f520d341ed9100a7bf020c042817102d607da9eec8110ab94f6e3d987d0a7b3203c4a852f7a5ee2532996d32d0ab54f5e04180851e314f563ce87c112ae4f4e49389390f061a220ebc1d71ce2075474b41d783be075c77d53d18f6616f43fa87d0a79f3bf40ec8e98a79b072c0e68e729d5b074c75653c99f4a3b440e98f16a78f020c9e493c727973b440e68fc8a79302147d293c787b628d278ccf191f5a074c76c53c58626099c14853c3861a4ef29e0c05101554efe03f82f7106d4ef612f8290a77719040658536a77313e4219847d23c212fa9dbc6590c814ed60818536a76713f421986a308f94ec6351847aa75f042c8a853ad810213ec49153ab860a08548b44df381d603c46f940f781ee0b9405553a984420efc0df53a781fe4e9610d80e2a7471ddc20d8342a74303fc9cfc21d01c54e76185939ca39f0b2c8e7539d85c64e6e13082c8a7331c7c8e953978dc6420e34790830f854e260319388a72b41bc1e99188a7270f4c194908ea7231d7c9c7c80f12b94e369578474a7171c6c39784cca713019c2c753878ba212ea9c2c6c5052d4e0e8a4882901294e06105810b03454dfe18783fca6fb1e84847537b924225b2915c04324554de6043831501c54dde2ca93758e5e1c529b9c5590b4520f62ac883d00d94dc61de83f6a6df041c0858e66907b20f409244f389e602ac39b8536a6db046c1fc515180b645429b5c2cf04ba467a9b4c05700694d9e33c93658f721e6a9b1c33b0e76027417953618a021a7423b535f843e04540b2535d84420efc18a83f4a6b70efc868535987b20aa41e1434b81ee02aa1a1c34b019a0d0a9abc3e706ae0f0a9a9c619014a07fa3efc7930fbe43da657c30f07fd2d6e927842a924b172c86247dfa6ae1ed43d987a30f264d540a087df16b60f341e883cf16322c0c58d8aef069a14ec1398adb16421b6c4924b5b962a0f546494803961e0f5464547df8fbe0f5c1e88bfd0f664d5c1d581410f261fd43ef83d1100632ac9aa81210fca1f8c1398b5b0856090c129817f25361b546578af719764d4c47c4caf8f6632ca5adc1210fc60cf49ac8b85195e1b6c5ad91d2a6b31f943f18af719862e3c65d88f90dca4d4e49591d38cd61a225adc7e5125a23ec6598af78a76166c2ae48038f6a1f7c1e883ab23a61fd4213842b061e0ffc1129353196d1f7e3fa8793075605049aa935702421ed43d987a326b2109c215830f07fe08949a98b15079e2d3c3ef8b3d160e2bdc29d834d04e60cf45728b5716b61b7c49247df968e0f3c3f287df0fba14ec2cd8aff16161574139834d11e62d943358802a6a7172c9a990c4a6b31e4c9aa83ab26ae090c129817f25361b5458a879302824d545a3879326aa1ed43d987a3169e0f3c29d8aff161609cc1a68b65124b1f8c3ef87dd0cd624929abc7b10f264d5c1e8935516cd4d5e3d88cc0a6ab0eac8bf53538966065a9a8c7f50fdd4d3e30787eea69b183c967534b8c1e159a9a4c7b50df64d1e3f887cea68b15242f45343821e06fa9a0c79321ed4cfe1ec8426a67b0c541fe533b8a86159a99cc72b0fdd4cde28b8756a66b03e429b53338fe21fba998c951101e1d8a997c0f901554cb647d896ca6571fcc3f753298f66437a993c5f30c994c9630485430ad14c8e2639296a64306d4910531f91ea249c34387870ab54c76300844b09b94c6e2a1856ca6331bf434c5317836a07f298ac7bb07254c4e23393118a8215aa987c4670add4c362a08568a6171eec0b08392a6130d44983c2bf07914c163388712a6071fec1288426a603182c26385e6a5f7183497d52ff90c225b297ec91d0c9516c62d88590a5f706d42f452f991f6257c3e252f791ee157297ac31507f54bce3fc87eea5e3247448f88f525df25642ae87810f894bb639084daa5d705142b646758cea19cc01a52d78bfe4b5a966c22b0ca1463e2fa92cc849f463c2044241849e090407142dd86520b72974c71d0fdd4b9e1d3842aa5cb0afc38a52e3a3121f02970c2bf07854b7e477890ca5bb0afc96dc35107854b66040807b09b54b5e03e807b07aa4b5611781e29217469448592d392b21f12968c5090a6a038a967c7fb0fdd4b3629e85d6a2fb0c541df917ca597017446d9165225e45a40058282a593020427e8922a58f182c2f6524b8466492c0494fb380a202a2790cf2104164b1a790cf211e3e084c7d94f218422083410a8f20a4d3040493452c7841e08347b852c588ee47ac03552c3843a04048e352c180b615e44b490bf02a94afe0ec8092a57b0bec20183dea57700f4077829f00d54ae633b8712a56f0bec201883711720f7a95ac0eb09a2010404b52b38c2607fa958c03d08ee4abe8f5806ca55b3bac3518ee0a557011405446358c6a15242f352a9843e04540df52a78e7613d2952c5e120e14a8e067867724514a862ed86530c7d4a7e049924b04694a7608d8351037d4a6e85290c504b146b6201820723594a66108836b02994a5e2a486070c56179a94ac10f042e07a40df529384ee0d4c1b3515f85fe09748af52418e5a) (q (ReplayFast.packedGroup 6 0x1f3a0ebd10114fa28b49e789f1074e075c0908141143a26bc1398a2714321b9451787f523124f445128a2115ee23e4495939914521ec437c87ce943309cc5138a1d0dc61c7c3d48a19130719a484241d7a20229f451693cf13e20e9c041808506ce263c3c9879704e6260c51389af0e3e4f8c4528a230fae4f9451787a903ae27fa9f2c7f50b8a1f429f1d10114fa28b451389f1074e287450c8a2f0fea17343e84a198e3e022404387a9272e112c50c873b0e31263e0418085131d4f5e23384b4a79f4f5c51289f3130617e430193cea5134a2403553e19e923f8c1b5900ca7af17ec2f993cf943a22945115189874e1fd48c453cd81aa034c04480870f1e1ec478351918c221fec8c853cb8de61a629e4c1210ab94f1e04480850c1a17aa99fc7b10f9d4ca606992ef80560a3a969c61d0c954a5e9bd864ca4bb16d49ed51a984ae10aa8c4c0d301a20ffc8c3c257084d44060448019010e00ac92082769f3b23ec2ad4f198c0228523c6c8fb0f193c4e39987ee9e0f1c6438d872b0ead3c163a4877a9dfb022404392409df73c1477d81cd1ce12ab6978864c954716fc2b34a7d8106021c19e897a9497020c0428617028e07f24f9c083010a27ca51fc7b723e916ae30785ab261928f651e89c30db2271a51ec6e10dce2aba51cc7e710c6079251ac7a90f4a281a50ad2d31299280e06a80d1011202148d486410bd527fe3ce918913ef1ba43e149f38c2609440fd49bd8bf61e742d0896d129a23ec977499f8a7a1572452c089010a1824452498f849207da452c5430bd90fd637289ce867f22944c7833f24ba00a4068816501a60fd44f989bd0756267a37dc6fb0f991aa6354879a93e72b5c06a80d30112021c2de93db13af1fa43f893de937b05c40b589bc931f28d44fd88a5867e00a40688165131e22942de8ad6931f1fd456b48a581a200a40b2833f114926164a8880f0eb925ee39b82f2914b4ca456b433f931e0cfc4f9476b92a224ac343433f914a28d492e898f067e26941ec85f10fda022404389f712f628544c287170ed6275a4c2c0d1005205940448085033e26124ebc0d300560a3c1e8808513ae27544ff8749158d275e3ce87d90112021c4eb8a0312a224ac92087190cee281450386d923a528563f591fd02e210a24ffc6e104f63e724fbca3513f60cfa452c33f131e28d44fb88a513f7292c50a49f7931e27ce3f6898d810e0354069808927bd261654f898513f615242be85ee930b022494b8609267e2ab24bfc2f301a6031c1a4433fa4ba0cfc4d2436f86de4fa43e148a58fda020c043833d05e50cfe19f898f01a2034c1ff88a512f71fac8c348a5937a05c404180852791228e37386e313950cfe4c7925d146a034c06883f5067e25fc4f983d10be21e743ec8083010a228c49c88bf081208ac4de816b27963e92451c7ed0106021c50189d705e60c7c20388c112b209cc50289a90e4a1b9c4fb87c70c22185451f433f931e17c43f6879d24ba28d43ec814b0106021c1a687a9067e26141e6836f11462294455893911820ecc203831f05a20bcc4bd433f81a2034c1fa925d146a00a40b280c70112020c19f898d252e09644de816b279602147d249bd810602144de8a38931b4f9c4c6433f87a21ea41a6814b067d263e92e89a5146a263c0b6817913fe05cc9f2498f931e27fe068802902ca46a454f49fb8106021c1d88ec503a63c4a4ded3cd1e0e074c753498d946a49744c683d113fe1ea41a6814b01a6034404183f5147a0f6c880836f279a0ed445588a2931f0344014816513f64c3492e8a3501a6263c1fa8a15137a292e1ed8a4a937b052c4de819f0106021477e8e9903b2440452549bd8f520d343ce87d90112021c4c489850a7a17d41e683db06de228c43a89390cd21c7438c498f81a200a40b289fb261a497451a898f0ff6095c333861d134a26f453e4a39a79e3e4a4dec19f0bf20f443ce87d90a7a1754487852f0a462b44533872112d9263e068802902ca27ec986925d146a052c0418085147205c44c789bd147e3c624dec085005205bc0a580d102ca4c340b8898f033e034c063802b278e388414789bd1f360a7413d82991f622a8c7d186f7250a0bb41a253c7805205c40688165261a4f5c99fc5a114f9263e4bf898f1312168499f83d927c14cfe3d4834d27d528e6068802902ca27ec986925d146a28e499f87e927c528e64bf8a3f033e28e299fc0d100520594986814b074e4cfa51cc083010a28e4780533fa67e4f1a9f2c19f010602147c88e9703b23bea9e3c7a9069a4f949e3898ea7cb0d349f287a9131216849f5c36f0f8a4fa61358960a7cb1ea41a693c787a20cfe0cf83b5067e22b251ccf9703b23a7a4fdc0d101a60ffc4fd4a038112021c39393e493f727ec3f48a3893f7059c0b587ef084e1c740a080d1005205948d493e702ce05ac090879d24ba28d43ec93c712fe27ec4f983d10bf2067c29e896d10c2243c0f085d5045e18743338a02a78f1e743ec814b069a1ea49e38989130a17d41e683db067e25329e3d3c714954f9e0b3816b24ba27fc9f4898c947328e49f353e9a78e28f29f3c16702d6497450a89a5278e292c3fd8aac947300a4068816702d605948d4925d146a02140a08a3912fe27ec4ff819f0b423e5c11793e313e546a6044808523fd28e632291a927c628e49f053e381aa) (ReplayFast.packedGroup 6 0x4e12a6ac22922992bde2fd8af6a4d3087493442ef81f20bba982c72d26094ff611193fca4bb1fcc92e54d382724622952c2232549421e189908694a717cc2fe8a52a9a31a8c40054cf836a17aaa66c1b50bd21e641e454cb8a2e532618b80e2a98f0efc21454c592b21f0aa61c25f051d53061ab8390a69716fc2a1934aa97f16ec2c7538d8db61c9c8e948d791ae0004006938ca97b097c14954bb8e3e1a1a9e5c95f279552e63cb86cea7174e2c38a54b78ec64e3c3e354b581de2002a59c799072952c689c806ca95f0d441e254ad885e11e2a55d24d03314b1607c80ac90034b1440054a98a2e4fb6114863e9f2f09749f6480390060f341e88b189d5b2d3c1e88cb29d3f3a7c7568f96a94f183c2b447ab8f561e9c6da54a58f7219bc36454a381f60d229fec11d27f942be03080f3215d4aae07992aaa943098413b549f84464d0a88cc5f92231527633d8034a93717ec2d093d4a9330f241ff5497823a17941fc517d86ee45f2a18c50f28615256397867d098a1c4aa49c61329231fdca1f438d8d9a1b241c687b702c9523e11283fca91b0c3414851b3a36606a29e7c7250d0d2a063d2866b279e1f0a535ca8114d6167c5344a818b421674540548b8e4a4212a06c6a32819522630c81fea90f18542b6548583d602a2093c14f108e44cc09354838bea14f42ad54818e3e1d72406c80d0f8d4dee9bd8650a8ff195ca3ec5cf0c7551ee3a486cca8f3178c0e054778cae1902a3ac20501e24542a39c36926b9492e074924aa8e3103c1fe546fa17e11f2a36c93b0e893a7e0ec81cb1d3d51ae03180670b1e036c06b93250c7d51a606c80d707f9519e27380a8a8cb018c0ca5463842651862bc814ea8bf0ca41e9840ca8bb1554092545b8cae0642a2cc1d928b1005603f825d00295166074809487331eec1cc545789a20252754c03f01d23aa2a2ac0630321514e03380650f6e1b3aa28c36902a5513e1b589528eeb25743e3441d883a1dd4a1e544d91aa238425e544b831607faa24c61f1515511e3cc87930b2d51163d387c4a88715e414c89b6a8830974605486d85fe21b251bca37065229d2a1fc7370fdd50f606c80c90691267e2fa899ea87723648b290bd22d200240a754398f2a1e3c2c94a43933a08bc521480b80fa202aa1bc8e110dd48fe33586868da30c148eb46cd8da21e3c366500f8072452a7cac299201d3aa60ec923e9d373a6c7ca81d31d513a6e0ec81cb1d3550d62638712a86715c432054318bc618faa17d1e10975253e30b894ea85b10cc25d53af84164ebaa15c6090fdd48fe04a923f024943d687a8560a58b004c00292c4a85308ac0c75427807a01b4a12c44f119a2062a11c7270d1d2a1619e842a935f2a144d943a38f6a0e8c4d754218a76156aa0fc7b5073e5052958c32b0819413e21792b09ecb036c06b806700c61904a0f863e950b29cc13d89f894770eac2e6942100c6019c2c78065209e41147b28ff90aee28ec3d887b5150a27f413d89b69477413c033904500c63d942bb858f01b21f443e990d30fea2a1c51d91b5136e0cac80b542181b6035c03380630c8218fc3d9941f8a92164aa0ec0611ca5506e82286a320ad506630681b503f138a6714829b1c5549ae06c80c924d53ed614e829f1f69505e17183409e2b18343f74e039e2a380c14e8f0ca82b0194031834f0729504e33786cea8231c3c38886c8a57b081c95e540f85f2302a400c80105055036183828291c7233c471540b8cee1c6aa04c6b927793f0e7e382991f85501e3a994058cee1b22a01c4eb280310dc26653ff85fa03ac8b453fd8bc20fe29fdc269051d4fe6053908b01554fde2e881a8a7eb085418483e4a7e7082c0858154a7e3152c222c4450f354fbe2f18594a7db0bfc14353eb83da4d0a9f3c21102a94f960fd92b327c7043c1fc53d180ca0a4401580e2a79f255c4938686920f241c0f153cb8f4a1f0292ac7bb0f3547968f284b4a3130e748894a3584364de2517c4c709e928b633793ca945323c44964a278ce20ae438a4a238e7602941794a2188b211ac01a4a1d8e4e0f4c19282e0941f17049924a0b80a202ba503c089010e4952499c9d5220228745078933140e3bf45029399220228745058a0f12663bf4502871f14421fd44938945074e034c06883ff084a0c7c3af4933958e440450e827b0f5a022404180870e621c6417987170cd20c7c39e86a5126622041514a0f94fa2b42505d10114fa282c139870294172874069802b051e440453e83a7141e282c4e58a231579283e50e91010112020c0438a0f144e4904398871913860bcc38b86690e3e0c7c39e875f144a1a22513ca35143a440451387c312ae249c044808724821cc438c8aaf0cd21c7c3444a27943a034c015828f22020e9c044808714464904513871f1409289e51080890106021c9208731140a0bcc18f875f27322896494894694430224043873d1441283e50e80d300560a3c1d38ac1141e273c511c27b1ff528863988716943b287436a910114fa0e9c51189cb157a1b845108aca9447287451186e90dba271a511ca1d13aa1b541d386df158228862e690a4943b440453e8a1d0f622b4456b86e913a9287636a910114fa0e9c4d78a1d1596272c3738273156528768808a1d0dc61ba413989c2943b0e9c36a89af2202273c3728273156928663d889af8fea)))) (q (q (ReplayFast.packedGroup 6 0x15a2b1fc5a11ab558f667e83d3188158ee2cf8d3ea7cb1e749f25359a6b2101ab1cc7f9067210aab1bc7b70f36527633c949cac6b16746ba5633ab1e00d2b18c1b5078958be3738bd48eeb1dd43444c1f8b3e168460f562d8dce2f12b15c6e71729242e2cf890aac5316b49865627911a22fab12c54b26cd588e3fc925a8eeb24ac3ba505f8db21b9c5e74881925e220482f5621818a245c311561f873e1be48515563aac6354ab0ec14301425222b0dc929273158662fd85f31a95584630c9610aa9f1fc43da839f2a9d434e3d985b921a558561959614ac2f16e43e956158dca1d7ab09c13b0b8a15a2b08c7352665583e16f960d912a24baafcd5f9080d2896512876282d705ac0b881f8ac171184ad256098a1e18eab03c3d3211d547628c951ca38b019c8e256058066154a2b0c1210ac1580e220848eac03112ca419511aa221a3aaffc1210b321572afec31b27f557ee0678640abf3203c461490b8f4e242aaf7c3250fce423c44a83d92bde0b62afbc32520bd57d62a5908cabe7037c29b55f187b257be15492daabdb12dc2a58481088d57ae9c78762abd30d44af3c3a722fd579629287fcabc70c9c3af55e18a961e6aaefc6e9064e52daaeec4b7231d576e89988d4abb30e7c88955d7a1ae175287ad0f50c950eb62e683ad214957566a395d380a207f2ae8ca210d31573e1d287d2a67b0f2499e83c4ab9b0cac3af55cb86521d7aae4c25f0d9d571e4ae89310d49571633795beab3f066cacf53198e664c6268fc7b71a3d570e18d828eab830e8498555bf891254ca68fc4890d9d342e68f8d0aa19b43343e24d4783f207f407a80aa873305841cc4d0b9a8e17f42f98d0a9a8f34342fb8d46ab7b1e0499653658cde4d929e5c8fb27954b8e39192e2ab770c9c16c55b9864a101aadbc50f0c8156d604280212b5156ce97e83c2ab631ea43d28c82942b1e7450a55af8fd21a62ad6c0c901b614daad5c21b03f156a61e283c7010e4bf2ad3c085010e0f1a97ec35d06be00d2946c085251944d607080cf068904960929135046943be0cd822b21dd419630f92fd20c9569630b813b0b8615baa85c7392a15568e0cd85d6ab4324fc44888c3080d567e11581f8ab3b1734851559b927222fc20644db8122136aaccc04d014d565e4978688ab2b14fc2e955938c3e31d2ac8c5fd0be63482ac7c7b90cf61e6aac6d58d0be617f4691558d9a5617dc6c34d859a4a17dc6c24ae38be62b8a58ecb1d0be62c7a971c79d25c5562e3cb83c2ab13460c3e25587889215b2ac2c7330cde1bbc34c558399aa024460755818f6e1e6aabfc35707e20f0aabec5c30ad12d5e5ab85fd0bfe2cba5abcd250c0a2d5aabdd57b1a5618145af557b8bfa17fc59b55799b2e17f469855778c12150c02b80530ad955d6192908eaae7352c2fb8d1696772cec2f985f916792cee6a385ff167555c639389389f3b3e74496556f8c2607041e44b518c062d42a94d5290f8155b62fa86011a4155ae48c88da96a317d42fd8b50aad317d43008d22aacf24a4460556588964c7a68fc5f50c0217ec68f55638bea17ec6c353f18f764fc2ab0c7f10e021f5263cc5a118f1557e380955d8b9a1f52a9fd53f1259556e3008950a2f719ac3d2917aaab308bc206555786ae55563dc83948df71ecc3f886faaaa717943cd532d8f424cb2aa8c7bb02c21642aa7c6f50f9d55363db84890b1954d63d29534a99b1834a664445888611126b6c59d0b4235b2aa5c103068155261ab83e70789551e83e82de965b02444b688f109b92ca65969547165217f459e55478bfe18146864b2d8c0217ec3018b2caa8b013c0545543998e181458c554181f202a2a9fc8fb0ac154f63d38cecaa771bdc3665539845e46baa9bc551037a17a2a9ac6d90f8536566ca859b1aed54ce3db86c8aa630d5c9b34b498b3a2d22a97c35707e60f0aa96c3c304420702a95d0b50d1154a64ab890920c9549e3db86d2aa4b037c1fe50cb8c9a432c3e053e58f4e4f92a91c3152a4308841fd52fd92124bf2a81c71f2a05547e0cd81faaa3b149c07151afa35e1f12a8dc161297d546611e80e2aa2f06b40fd55158f6e1632a89c55f2a2323ec4965089a112463aa87c54d006954363ca878f0b19542e2318a2caa130e4ca83c21f022a0702a82c9210ca1540e37195019272255c3e354ff851e1b32a7ec7b30b721632a7dc103069153e61f98392a9ef00d41af94f58a9a1e6aa79d31f12ad53c686b918ea9df52ac0cb54ed8ca2432c3e350f1917e43c2a75c21701c553a6117937aa9cf0e841c754e5a2de246aa71c71f0fcd53861959330a9bf255c3e054dd895e126436654db842e09629f2c59f14294a7e30993e49f8703a494f4885841a2212540c6d915013ed67da8fc2a7ff01ec9ff53ab80ba4eaaa6cc0ed04694eee28493baa543088c95052c184264b02943c305250d42be04190aea2330f4488c401580ba00529fbc20f27ed28be3058a2e89e703e427953b18a024ec29d3c30f274d4ede10e93b6a36f040c8db52bf807e4afa96cc72125b10abe18082ae92e303c44b854d789f225ba314c2150c5125ae181896a92d3017c4b4496580722592551c60f1545533e30694cea863088ca185479844651e2a35c5ab28d5516601f9458a3630c448d84a858ff22a12513c731144d37ce0778df2a7331b5c9cc53858636) (q (ReplayFast.packedGroup 6 0x5b0abd0c6e30e3e4f563cf93d50efe1df4a95579f8282170c2b5579d828e444abcdc60d26655e6628784cc922b188c0d2885312295e5e3979350af2b19dc3655793a0d6159abc8c3ef08455e3e1ec827907215e3626585e6af1715342c957898736444abc3c3d1127110a619e87f908514b561a685ff07a24b541ed885b22de0ed2bc2c0572da15b0e1ce96c2a66b139c99a50d9a1b21752bc1c73725e55a1e0348e452d0d5e0603195a9022a00d2bbfc5d11f3552d617c94b4a2af085c042810122ad5df60f681c0aef701648a55779807604240e580ed034a5c340365777842615d4b66577589fe494abb9c0fd00c208a48e35771887a4ddc33b848eaedf021c18980e2aedb13e42198474aed7042410181a4a4f7134493d54d98c8e0824a6c5769822a51e2bb3c4e72a8920f601d883caecb082c0a7576388321fba916c21324595d86217855908995d7e07c850509ce02a400f84ccaebb19c438a575b81de01aabacc81d00d95d5e33b92e4aeab236485e814eaea71e641e257518bfa24e2ba7c7bb15155d3681b86a32059539e032806329cd5d2e2fe864aae93067c8d2557d8c2e04ecabe57478b864c92ba2c34d06d95d0e076823322e745cc036574188ce4c6285ad0b5279d56262fd85a12b114e3e9c787c2ae7f019c0328ff30af23fe2b9ec71d23a54f769ee87c0ae770d341ed836cae730d5c97057378e6e1fe419e877aae6b255c47a9420ae671ee4a0a5731a5ca0afcac552e58e624b92b7ac46714592a9e2b88a6b14ee166c55352a18a124a82b28c72b2de94a9e05292a6ac271834b284b518c2e584a59dcb51167542be11490ae945f1cbc51752bf81d24afa96cc5fd25b14d163039344accf1834b33533b8c124cea83ac7b520e9201e02d8806a56f081c95b51cd81f2473292fc2e324bd487e17f921ea877016ca1d50618d464184a06572f840a5b32b96c873103a01ac0028282a75f01f49d7572b80924422ab8c79f2ae14f4e3cf93d286770cec19a80e2ae5317dc4a65727924e1a3aaf5c32b2bd627dab92c32b211d5c8e0809178a94f1704a53424f849e1f0a205c3d30652102a9d0c31127415c8611785ff0c995c7e028805503ed5c7638a90870da55c6e04280890bd95c66b4e96a8ae2f05641ca555182c255443cc9314ae2b1e443c9811eab6b021404380d101a64994ada40f381e602aab37c60d2cdd5c4e0fb935f031d5c463dd8592ae1f1e5c3c78392ae1b214c40c570b8d861e6ab84c25125655c1e11483faacdf59bc2f686350446038ab82c7b90d9d5c0e2fe93e4ad7b5af46835701806a06c4ad456ff8a96111aaf0c7bb2bc15abe13a96aeadfb52bc10d933cadf7097c88d56f9869e4d9a9a2c62b268941962f99064adef1f5c3ec8cb4adeb1d2438a54f58f6e53d26a8c085010e0f2268ad6f51aa217f468a56f58bf6180469456f3827207fab46d68d1aa6180469556d181125b4288ac13922295bc611483c4addf06c409881fcaddb17ec5de56ebad3a4952b74d1ff2d2a17aab73c5fb0ca1331e2fd85fd198d5b9606480d90681599e0d99666a4ab152492a56e386160c4438a56e18ce21ccc3a4939d0e295b7e18582c8adbb0d448bf56db80ae1a62782c7330dde3c12b6cc325054d5b5e1e68bfcadab0d441b356d384420fe2b68c43700695b3e28284ccad9b041c0a756cb88861332b5cd5f52d7158661e99618abeb5aa4afa56c987a656e2b63ce51202a0a647fb56438196590ab62c13903295b0e0b0911b262a5b0618c8290ad7f56dc2f656bd998a0f6c64355018f3a5402b5dc6710e664c1438c82612d4d5ae61a79254ad6f153408f56b5835e17a2b59c3cf07a6324ab57d08d2d465abab58c7b92d3a1e6ab57c13106cd5ab639482e0ad572dfc5c783db1741586619282d6aac75864ab156a98f7653d2b53c7190e9a0b22b52c13100695a8e1a9835500695a761ac969ca2c301448b056a1844e065ab4fc5492cdd5a761ad8034a03f3f9c2bc8f3aa003407c72e82992001392672485791c1d5a6e7ab857920495a6618d8290ad2f06bcb4ac5090c815a4e2fe8650ad2305cc51a838ead1f255c47684dead1b17ec2fe8d16a8932aa4a248a9aad1729e42cd8a8aad133954b43d01905323feab42c1ab03ed5a0e3dd854d06b61e6ab40c61720d600d40998568acff07fc0fe823d07f159f60ae8190a2371eec88d567b82c20e3ab3cd031202a100c7e848d780be235ab3bd0330ba23e92b3acc6b19560ecc670532b879a0ee2089c6132655044608881130f3559ce08b879aa897185ca258568ace308743205519848e5462b31c21b07f53916b318fe3053a3912953c619254d59be30685e6acdb0e941c8566b95a627443708ac2910b09744425669813207ea94fc24101c6026494f56678aa217a2b32c7a70f4a35f2b31c29b053e38e278cc79d0b3a3c62b30c72113fd597e4418864a4c30fa4930565d8c264b3aab9c09906760bcaab4d5692ae5009e00b802700c2019c23884b4acb713943f756598a7a17d4aeb56578f6e1b2ab2ad35f0321594e3d48c84aca306d42f6564f8f22159ab26c0cd01960ff2b25c4a903215926ad887c0ac8f1ee436555038f3e540aaebd5d712cd4f2647a93c8ac1b583417056458fee184c3f7511d8f621fcc2e3911cac87033c3214d438a7a14fc6a1451b8a56146c07156418c2e) (ReplayFast.packedGroup 6 0x1b945608da71595023677e808c948b1a8473049d78f6a5e8a4e5c087010a498a4e3c52f04b125a674d8db0875b17fca74408d811a0eb456b46d78f2652e21d6c6d52aba035406980d10042031c97786d70daa48f41d648e78c82212630385ec8daf1ec41d6408d8daa02341fac7b50b9a573a1d6c9cb158d02360468ab5003200ac4e786db0dca2b0456587b9075a0fd45228a7d04ed0fd606980d108020f2e50283fa875b46241ce834f02d20e4a046c3ad011a0f2c5578ac107ea2af437289c687eb1ed436a97a287970eb436a8abb0db61b5c4e787b52f462b421d6c08d075a0fd4069802b052e034404380851c6a386c4728797293238ec1e5884891cb03540698089010e3c1a1fac6a1158d023606980d1010e021404683f50f261ee4a4c43f58daa501436a88e5247a0234069802b300e275c1fa48e5811a034c0688087010a1b54472879729325e8c56b48e5811a034c01586d50d9e601c36a86cf011a275c9a38ad687eb03540698089010e1b5492b87e90f9e0fd23e6c43309f21344a178476834f073411a408d875a017c044808300f2021c0428ad723d2482c71187cd1e4225a47058def1c1a386470b85d109fe10cc25f83010ba20ec447388e511d2222c8a4883927ee069c046800f055d25a636a91e92442482c711869b0106021c04289691bfa389c72183b11be22354429938103a60d947034df181125f4473149698f621a6c0448087010a13fc2bc89691c4a39041d8847b010a0224712808311aa214c702938092d31a6c041808512d223544298e1d1c3e37c41d8810b27ed38764b488d9122e15e427f8211010e02148e48e1c9c3f1a6c4b4916509fe084402f80d501a601e4042830129fe45a40758e1f26521b343b78f009c471a6c04480851cb2388c3e68e1329fe396a905c087010a0f1c19f47cd8f621b5490587f30cae1f32905c08901aa034404286d5240219043f5920aa9ff082c08585792eaa25a2910c7b101aa034c044808700561b543e787e90fe2495ca7f51e98f62034c06380830032021c01586d507460e7c3e787e90fe20d2417982769c2b1fa417943f587ea2ad2502c087010a48824d4c96923d24fda1fac3f515950eb61d689a915ad275e06980d1010e02141ba949893531b543d883ab0f9e1fa450343ad8daa2b1cc2289d71396281436d80d301a200a401582911c7a434c1d28165135238541b58e57075a0ff2502c9d701a600ac4e182911c7a09ec1cf8a049397611c36d86d71395611e55986df1385611655a86db139d275e043808901aa034c36a93cd13ae1f3ac21c7390d314cce39b9332af9700c42a792c72f96179a677cb550bfe361a58ecb1d0bfe17e46775841806a06f4ad454c7a98e0bca1e0c3c10f3560feb6a8053302d60f61eb85ff127160ee18e8714b0731444914583794fa4402853c5e3214d60d638f939694531c9426f8a290d1d60ce46988feb0631cf4972582faad611eac16d1eb2ed960ae1288666b053205c0355827a3d601c2c12c4b5304703e42778fb2b04319ac3b5581f8f52093ac0eca6b15115d860219760891b12342c755278912549ac0dc731303319dc38a5817857e0b1c13b5349873e4d22c0ad4c51159604e0879478b0231f641e6908eb01f0c649fd549fa58e527c2f3580da63e537ac05c2bb0791602639e875cb00f0e041475719ae3200d29d0c51727412896512868ea99f131ca6756f184465bc2ba2c27b2e89601602c80ef05ee0312c01c5432f61442e3dd910aa19f1e9c30f90ceb003076401f80e901261ca4a2c4125820e081409257ff8c0e184c0e057938c2e5e4a471c431097a238c22740f3808a03cabfcc04f265d554eaa983c8aca31ea44fb4da78cee59425f0d7f917c2369abfec6170ad95fee3a492b8ae47021c18b9722aff307646d357f7860a0a12bfac4c3088d3e8603f807d1f41534628094d0a84b00f421884d1284a5fce073806aafe31eb413d973aa71f0ecc1ed88149e1718542b74f098f42180c49c4db19b6239da780d23d0ead3bfe73d8f01039a3c2a6d8cf09039a3bfa6d3cea503963a5a5f0c1d31f212f5e5eb8da717b62f9436b8be097bf4e3c3b14bd79b622f7c5ec86dd17ad2f7e36c86e317bd36c637086e70dd236926d3cdb11b561b7c6d34db18db61b946d852efa5de038abf7c2991d755fb61b2842aafd70a7c03957e985325cb2bf3c29505220df413457e58072024abf1c3a7032d5f86085814eafbb19c439697dcafbf042c0d257ddadc647c2bedc221077e4a42becc50f28015d0e1029742afaf173c0e057d58d5a1e6a78fc2071e3d5f4e2bb85a2afa310cc27c8476af9f00e403657cd823205921dac34d07695f2e11181be9d2b01fc03e8e94872f39cc7328e671cd60e5c7365195840a46540a657c985ee0cca416c8d110592d663988112960f2c1c572827b16b15f1e1338313051d5f1607d97c3861a0d226aacd911aaa16846d357c18a1a10f424757bfa3ee5ef61a7839b00a60d9abddd2cb08ee5ee6006801318155ede18891d1213155aeab58740af6b140c325575d8e5a5d72bd9c5030e8d1a9e36c86a6af63131c96357af86360a52bd6d26125b6477c21257ab82c2065a993c61f264d09ae135896128895ea6a1097a790225112b0bc7b32c2d5e96b518035025a0d9aaaec3ab0fe25572bd1c39f268d5bee1ce834f2df6))) (q (ReplayFast.packedGroup 6 0x13ecc35c70f1cf161a64228883016e6154735820130d239cc7228e7d044e1b4473258698436089411082291cd239949b78e7d12b613ec2b897c11cf1391605b80c330aa39ac10084fb1cf23c8410f8e670e1e39b412e8e44b0cf03c40778e69247a37b2a30c201044a08841148e6526de518473e584b85fa612a957c219042e4abc732586586ea39cac31c6b9052161862808e808c4f15ccbba862730bf245c46c585d8a02616e24c8e76b0b315e423d5857801a39b423e869b2789615606e91892985614e42292aeb0a30da4a61584f8d364f0ac26c2e30689612e3ad8332b0930da4147582992460014c1448bb80ce0084071937906320c3c7368e6b117639bac23c69d304e11eac22d1d71bd94e4e1149392b01f14542475807820639babf9c22502c95fbe17b83031cde3a04081850b23b55f6621884bcaf47128c73f546fa8de054abcac36b225221dc46e857729595d5634d83131cda0c34737831b1d02016c17a93bf2d6b24643a35689880608e2919c21100b60dac005916922e221c40078286801700240059232ad0f0bd4186830f1cd639cc12e836b2b9f0a1c89e93f2ab3708141038e65070e39caa7fc40f29a953a607280fd093637b4bf58e7ea97308a438788e70c8552968aa8e70a8ef0044009814f227a0a0aa36c8d911b642f4897814f001e0a0a07dc06101f6038aa20c3af285f07240df540b840e0bec491540580fe0c048b45371874a4ec49b893cd82e239c29d8c1791ce10e960bb83a4a3c70be417f8e6f23c639b29c9c50b28ed0e960b783a51ce6127473b850123920c74740537183320ddc73983a59cd205840ae80631cf64dc406380cd020603f47378ded0332100c1bd83a1074a39ac14c8b9f172a167c28f8b96a6e305840ae806306d202dc27b8f191bda06641bd837f06e639ac9b88e772c061a6c248849b1cea39fc8dc829d102e4514bfb5371816e030c27b84f90a0239e4740808901c60c5c1888e6d1cde097414c8281226f44dc03953699ce20dec735534f88764da29a3c1731cf5472627f91c91cf94ca620d8e70a61f0dec73852ef80e20a74a618e6a86eb0dd473852afa28e399a951c05d1072302c4748013097d4a2603f9440a4c701fc0408e6d1cf214149bc4b23850a2c8c8a28001305148f60c38e70a44312cc73f875b060e1404351920b23ba51b2905c29b053239fc8f4c4b31bd94776351850122ca21c423b80132819475e0c68e70a39313e473c80892ee522ee34f829b10da21dc45d873f8eb61a7c17c873e9c531a7c714917d8002002c94450d58cba1902790d1d71cc9226e18e8e08806f3c8410082030412081c7338e7d1ce64d7c0ba85710b0e37b473b803722ca206c8ee4037a6be160c2c4889b006e603c7354037a6be161c8be8e6d1cee05d46f685710b0616240428063006e3a0418e925929aa0ffc200840f077a39bc3cd829906661d649514037806e4ec400392ae806f1404351825d00fe0c1c031805d20c211dc14c88db22ca2374737912f104225ac1b48fb522d205c4827806d1cd239d401b82030412081c7338e7d1ce6021408a935f0b12160c20790b326e210ec01a4fb581da3c860b88e689e3305d47384f118d4610bc280847c8d5f0bac8b046a98d5e1aa2786c09903fd3bee3938725183916c62a085b097c32f8477d4f079a0233041ed8c829e03320467e83db19753bfe6078bef07b62ff2759c5810b0a09a274fd06f19011a9e33586a69d37312c61d85a11855398e07682329cc3162c3cd4e5b82be065272cc60d2d6939161d882b49c8710bc9b04e41840a15dc0a94e358c8e35ba719c05708e1252e073894a9c530c1c14e882e9c4f055c08f4e25837652ba1d6c3d50759388e3a497949c3f4544a1d8e1d802211d26ffd7c71b4d37e61e48221078537d66ff8e1d1bf20a6c6fa4e1d853a0a7c7594dff9d9e5fbc6ff4e1b9c8a5a2270cc2230bb6070a70bcfb51c5238ca704c7970e1a5262701c63f1406038a6d8ce031b62382414c8f109c03046c0df4db19b620a6c7004e1598d632ac1ed8ce09c1b32cc63a83db19d9382e39482de9c0f1cacb71874d0ef507760ee8a1c89d313a42ec97d89a23180c3028d109c0b1504ac048a389221a62010c8a31dfa0082451cefd114537f63d38f189be30224043923a9bdf14ec2ce855c956741bc86a83b28043021c6d3802095231fdc9a74a579d3e3bfa52ac60f0b7e4c3a51ec0871aa21e5c6d388e49387270c52b85f314a9270e2fb85fd1521008651e80209147008445189c30dd22aca451c8a3004127ee04180871111008656b802101aa00b436a89fb091e0eacb0b4db1853a0a7c78649fb8b9a36c24f8c9fb13e136c63d886d507561f4a565c6070fdd2b063988a06955f1cec84549cf8112021ca0549378f261e5c36446ed80721bb4bf989371041137e39193928747024426f408d8106021c4bd4021811a1b544e783a300422abc3da80d3018e020c04397a3073e0d2470a87ce955f275401087b50746035406980c701120064043802b0daa0d04bd1839f0f9e2b0413b87e90522495ca5240218756008406880d5018e034c97783a30daa2abc9e687ce95831b54b434aaf8daa034c06387f106925a1c4ea43a38daa0e8c50283a7143224ca4e7caaf139d2af606983cb81a20f2a55ac5ff07a21f64117959a955f021c77e8ab50db6) (q (ReplayFast.packedGroup 6 0x17444b7458b845a0f8c08a8e67041a1b1c735807d0232045cb548029000a162c34d86bb0d5239dc73f80fb110a39b4312870f1cfa39e427f85d125452216b54825d076221b44378629a29e0ad207dc00505360a7473780fb1bd91896386870f0f361edc47386248b1700a4011800501c608b41f181151cce1b1c7358119022e00c444e858b127a39e22c5c031045a162c3148e7707c60454733807d2d5208343638e6b00ba045c08c802900460014071889d107223a4219805d000a12fc2e786250f361c3444246258b12190a2c5c22d07c60454733807d2d5208343638e6b00ba00c408b81190052008c00280e3113a20e447486252292041473e8e611cf217449fb83b11cda1c343cd84bf086639dc2c5980e9cc3399c49ec05d0e1e22164428e6c913b227473e84ff09f639dc73c980f0e16398244ec0050c5239dc44e84f91cf122763ab85350e161e6c2c486408c53161cc074625845a207408a8e67041a01f4b5486c71cd601741f180c50052008c00284f701c6189473e889d10e604048f880fd1cd239bc6f6840305320ccc3ac94e91cee13e473c87570d3621b4c3c462589fe39dc08194e91cdd0f8e0118029000a03948bc422d822a399c10686c71cd65aa408280230052001474083e301ca038c28385090a0a39dc73e8e790d46174431485731cf608b449e97b2845b142473e85051cf2174405b9149122e0694312822d02e639a2314d3b330be18a21f1ce8130ca056c08a8e6700fa5aa410686c71cd60174c36883712320f8c73e98730d461a7c73b987b893639fac39d6a92f650f8ec368031239639dc73886c71cd61a8c02e81151cce01f4b54820d22d2206c8b2817507c637b2c36c117022a140c28084fd1cfa39dc73c90c72f81619674086c71cd6017408a802300520014c3287b730da13dc2818e7d0a3e1902c36c69b1d02399c10696b580fa5aa4b5a8836b0cb046408b930f8cee1e6a363d30f30e51afe35f86c70f355aa617a802f30da5aa414757ef820603f473797eb1bd95aa6c3d8e8130ca39dcc368105005200141b4835b30fa1a6c35e87532e165aa408c85511cca190c73e92c11cf21c3cbf78e6cb0fb61b417a802f052161eec3682f5005e0a3c184987d1ce56196c36987b30ca0d6cc36803106120c047408e6d0d8a1c34b54980eb0fb0dd4c36587bb0da0bd4c39c02f051d61c69fb8e78b0df4b04732570b8d7a5c2aa5cd4b90aa2190ac36c0231cd6478e1838e81000a142c8f157efafde0bfc73540bf817e085401b83771ce5573e9e68e68a85f0c1c2bc86a32b9d427628084fd1cee39e40448962802b205c46988192502126c2538e731cee39d4182842f1c5239b412e8015020a42741888e810a021a8c23b509d9c5239b49408e730eee20744358817110600148da91b7213a10041658e69233e0abc10383af1cce50bc1194e29861638a2badc2992eb550ee34d943ab0d30014a385855862245e2a28c42f0a021a6c23b88dd104200f49d18e6928a239ac8b1920b1cdd514601e842f0a021a6c23b88dd1042236485e94511cde03bc0365451807a4e8c734830d083646d49e68e7f1cca46e49778577016651429d1c0ed00d9458e34d84730e7a39ac36683071ce24a049d182e31ce639b412e8171094e399473a836b0aee0a1c8b18f10a9630c0c158543b8d464abe9e28e6aa50f50ec23a4e45a25e3e5a1f1c06d000e11da002c0051bda48f47348e451cf60f8c42792871cca4abca30c49d1ced4abec2a8e6b1c825184c365287800a47a678c8dec9c8b0014c2243e391ba0f8c73f80051bda615473584b1093a12a473d8e771cea1a84a5685730aee39f41138e6487c747a4002c0051cfe0f8c739821b044a08841148e691cca4dbc73e80ed094e126c73a8e77007a52c4a3143e3800a39fcc2a8e6b0402037418283e31cca087c11382191cce39f4734807d01da391473792af30d221949435869b0aa39ac02e82011246616e27f9765893639da957c401236939161f18e65043239a407682271cfa001473f98551cd6080414c84031c8a4a1e11c8647234f12bc73d4e4587c6399410c8e6901da087c733807d044e39f4c2a8e6b060a0174100886710ca453c49198711c8a3a021f1d8551cd60dac10083e3234e054c73382231cfa15d42bc985b1cf50f8ec2a8e6b06d60c140028e7f0402037442688b9225e4a1c14c8e6f07c646d2943d8551cd60dac0028e7f04020374368912901de39b47378e2985c646da002d8551cd60a7471480ed1cd2086410b821b1cca399c739836b255e4a1c85e8005103a01c2714d86930aa39ac14e82011c5239dc35097bb060a39cca3093aba27201ca9c7c3cd271d38a67148e7901026154735829d30e639f4c3484991cf601cc40b881b108a4eac739822504423994733857526de5d92714d8551cd60a74c348201092239d401e8e291d0261bc17f98798e1e39b2c37d8551cd60174100914b00fa399c10f822130dd38a614e83071c5161de33b870f0d9561a6c2a8e6b053a61c474080b730e639f427f8e7730d261d640b8072b0e761547358201044e08a473286d11ce561c605b80c330aa39ac10085031cfa089c114986f9e4239cac36c36b1ce561a68a288450186615473598690d3621b414182851cda003cc368e6506d639cc10d82291cd239f44ad8575093239eac36c2271cfa) (ReplayFast.packedGroup 6 0x619c3148205042239a4739810124b222ec74046298062141c247857107bf00dc73296a9020a053c8a890bd00025d620a8c50702a242f440e849d1bda0f7c73798670c4b12448dc8e7482a300dc7328031000a18947398629040a082c7348e67023604740a8848f0d760404740849b117639fa0a8c0371cca04142b881508c5300dc73281050299189601b8e65020a08440a643df806e399408283df06220c34187830b1d0239ac7398e6d093639fc34f8f97225e213494c43e5a27a3e5a1efc029045b00144b141a180fe00dc73296a9020a00bc0028211034239bc1168e6b061a0e5c403909d1d021b141484397861a0a060179848845b00dc732821100fe016cb54836b050213dc2898515018a39f474088b727e9068601b8e65042201fc02d96a9020a00c40d08e67072e39e41f28e6b06d6189411688b522d20f7c95e84fb080239a473e92690366424a312c4f70a2614549df8e7d0c4a3a021f2c1a11cce047408d80371cca084402d802f0d7e0f9407084f70a26145414b93bf1cfa3a041b4862591724fd21f2c1a11cce046c08e86bf072e39e403f8031005e123c312857109fa0f94740836927090e5e0d08e67023a046c018802f0a1a0e5c73586bf091e15c415783e5806e399410896a9020a480c9f343978a1a0a0601b8e6504225aa4082803106d608b445a83e4845b454c438815524363e5a0d0c0371cca08441ec82a9020a066c11681a90b9e0a040d08e6b072e0a6414d97a31bd90a06289850d1cfa174473c41a180fe5aa401b8e650422016c154819b0502031485e93bf123200c401781a11d02189434d86b91cfe1d6c3a04625806e399410896a9020a00c4017848f0ae245c4157c3690525068618d86c503410a0601b8031005e13dc14093850d8a0d6cb5b848e850313dc740850309fa39f473c977126ee1e5c863422d90aa206c248849d093639d46f692bb1cfd068614b848f06d215c49f9411990b222e4445885510e209741b582af05020c9490c4037806e046474083111cde0c6c73581a1022a399c18e8e73062e39b41d89867045a5aa473881751bda05c40398e69102e100c45983e083430a648f44119845a00dc08a8e6700fa046408b96a9034239bc185830d1cda39ac312886f0c521a6c4368f191bda0a7473f86b70d6a39da35bce6b00ba140441880ed1cd2458c9a346298c4a00dc0d08e6f061a39ac02e81151cce08b403e96a930da20c478c8e711f6a37b2312c1151cce00dc0d08e6f061e39cc1858e6d07620c34735825d2d5218a20d0c03701c2046408b8031005e068473586251cee1afc2478163052518960d08e6b30ce3c646f68501005e045c08c86251ce20454733822d00fa5aa4017837b05261a6c4024625853e39fc738837b05261adcbea41a1a416619c1168037022a399c03e96a9034239f428186251bda488473b86c70d3e5e8a363d2211cee48f4734805d30ce20dc44f92891cda0c5473989710eb65e8a312c22d00ba0454733807d2d520cbe8ba91688343619cb54801b005e0684280986d1cee1a6c248849d093639d46f68e7f0eb64aec40f889f126a0cbc8e786ea83430174c33822d006e0454733807d0232045cb548031106e227c89781a11ce618946f6923d1cd225c43ad84b31cfd1896116805d022a399c03e96a922d200dc07080310c4a477473b46258b0e123c34d882e8343038406683151cda0974a0681a11ced08b601b80e1019a04547338119022e5aa40188023005202cc1078203041a39f47348e7324b248f49d383191d0237b47378e6b05320684a688e768343001445d85871cfe1ad42474037804600a4002803701c624f41168e7703423a040148023000a00dc07186250a0639f42c3851f2a3a14cc9dd4625822a399c101862503423a040148023000a00dc07180e50d8e39ac02e96b48c4b08b473b81a11d021b1c735869f30f508b60d08e81110a00a40118005006e038c07286c71cd6045473396a90d4614044b741a1910a00a40118005006e038c072822d1ce61b1c735805d022a399c03e8119022e5aa40188d691cf22f24312889d0f361c347048e6d06d2058c12e912910de21c48a788e122d20ad40d088e68c4b00dc5e487570eb2001408a8117023208b47398d691cf22214014802301c6039473396a9020a0e2c31283ff07fa0ebc20083391cde0ccc44c885327ee39f42c494b89793001408a8117023208b47398d691cf21a6c35d8bc91ced35a6385870f0c4a1e6a5e4c8850052008c002803701c603943638e6b022a399cb5484f912df5eec101893d820239a2473c677097e603c2198e76910b00a40118005006e038c1168e730d8e39ac9058e6f1ce20ddc207964c8c4b0e2ca4c4037806e08b473986c71cd60454733811907c63a0428385090a0a39dc73e85ef1cf21a8c2e88625110a37b407780ed1cde39a40b98e7b0ae6458c0ad8d68910b399c2828e790a1239f42e885071d02221425986cc910b39ac2838e770d462f22312d20b1cde47a42c5c29d1ce24a0473f403789ee08b473996a90b1639c41bb80368b17141408a8e670d8e39ac73c84f700fa5aa402e883911d245a440d858b0ba2142473e458b89ee12fc21984311cee39d424b84951bda39fc14e8072845b1b1c735805d022a399c03e96a9041a08b41f1858b09ee145428b8511107239dc73e8e7911d2))))) (q (q (q (ReplayFast.packedGroup 6 0x47408d96a9020a00bc916884f11ba06848b8807f010200347368e7908fa1a6c14b871107121e6a0d0c02f03410a4e0058e6b005e0a4c1cb98671cde0c340d0c1a10d360a421cbce73072e054473b8105006e3994149922d109e23748a9800b1cd6084c2bc80c51cce046c02d96a9005e45c4a02800d1cda11f4189869b052e4c54546439782a239dc08280371cca0a4c916884f11ba454c0058e6b042615e402d96a9072e45c4a029856872f0314733811d30ce39bc18697e70d360682149c00b1cd60e5c737986706d200dc7328213005e0a4cbaa828e801700dc732800b06d61ab4739400b8c4a39bc0a88e7707c63a0435183e5006e399410985792d5204140d0800b22e11ab63128e6f02a239dc1f18e810d460f94002836928e239c21f2c1511cee00dc732810506160c3c7368e7306d60f9491643e38c4a39bc01b8e650426054473b85792d52041418883e30d59189601b8e650426054473b85792d520414c3386251d021ab615791508c4b619c01b8e650426054473b85792d521536351920b02310abe03f808130d639b208cd2cb2f7211f2062c119018906a60c68dec82330abc74080230052001418891d9055e142c74040c5855e3a042858e6f006e39940628e6b03520dac73983690232066c018801b004600a4002854d006e3994002819b2e2a0abc7408e6f023206a41b480c51cd60dac73986ad1cfa619c10596a900fa016c312883110a6041400283ff0e1e0ebcc3846ad8052008c018801b005e226c1ff92fd29ee52e41e44625806e39940628e6b03520dac73983691cde04641578e810336054473b80310036008c014800509f239e4387854d87fe4bf4a4c41a99cde04640628e6b02a239dc01b8e65004600a400281a91ce6153427b91c901c604046f689531cd1153673798670c4906a608c9867018a39ac31280371cca008c014800509ee038c07e81011bda513c7344119b0ce0abc74080c51cd600dc0cd97151cca082c0a88e772d52041400280e1063a0c5c7398e6d06d60ec408c8625035213fc2e78e7d0c86450c2a69176855f031473580371cca082c0a88e772d521a8c28082af0d6a39bcc3392210d5a37b41b586b71ce51ad615780e102a239dc0628e6b0d4600dc732820b020a0014185830f1cda39cc12e968707620daca1785710aee25ac73e8e7b10de214ca3f81a8855f054473b80c51cd61a8c01b8e65020a008c0148005055e1ad407298670342038c737836b0a1214147398e711cfa39e4207921d13511ad60a88e770a02031473580371cca082c03e805b2d5220dc89786b51cde482c910940d305237b235ac0371cca031473586ad1ce20dac73982af30d11ab60a886b51ced0abe0a88e770a02031473586a3006e3994105807d2d5204141b488070343054473b80371cca04140118029000a039407185090a0a39f49608e78818b00bc06281a130ce523473741a1833603140d0802f055e189220dc5090cae18ea0d0c1511cee00dc0118029005e001427b850109fe3a0473e831b052e038c1ad811f0aa21534b2140c5805e031418c8375051d031601b819b2e2a00bc0628e7f0342619c737918d061a12cc8da835b072637b420d80ed1cd1068673980c51cfe1ab435981a102a239dc74086b58a02189601b8e6500fa082c140c1052d52201a0d0c1511cee3a0428080371cca082c03e805b2d520414018802f06d20e5c7379867051e5f1c41880e11cda214c1d881a90b9e4e2a062c19b02a200dc73280230052001436a81a106360f8c06284f701c65fbc40b884530a2451a062c03702a2066c36a81a106360f8c35e8e65041601f473b805b2d520414018801b004600a40178005018a42f4140922d27e639f42b885170c861544b58828e83435c5449b86c90f2a047a0a8c49d1bda189434d815106d200dc73296a9004600a40d08e6b06d639cc73886b50166084c102820b1cfa39a4733851308224d749d38e6d1cde097414c913705051ad601b8e6502a206847358e7106d639cc24e8ded0d6a189434d83692d52001435b86bf0d8f51c473746bf893a37b435a86250d365aa4c33829922fa20ba35bc30f062a39bc736986705324a220d0c49d1bda1ad4312815106d200dc732805b005e1b1435c918d2f8e0a3c7408e7f1cde39b418c875b30ce0a7c739821103424efc1ed889f2f911ad635a849d1bd91ad635a84f70c4a05441b480371cca00a401780050d6e033435f8e7f053e0a7473791db1cd51afe35c8e6b06d60a64739858b1cdd1ade002828f1cd60a7414c8e7f1cde1ac484e8e808d6b1ad405b80728d6b13dc08280c1006e399440b8845029e15c40a880050932126c73d8e7f0aea39f43148e6f053e1ad429886408d6b207c44f8817228a02dc27b862502a2008c014800501c61ad473586c506325dbc7408e731cda612c1ed81a08d6b189434d8151006e3994011800506d621b473993791cd918a601b8e65004600a400286b68c4b00dc73281050062141c2478571093a37b431480c1016e053c89c86248c5300c4283849d1bda124473a803d006e126c73f848f0ae2399408280230052001435a8e7d0426053c31490bd01ca03bc40e80e31cde01c4186829d1cd51ad62838151006e39940118029000a1ad473786b7a49e040c73991db06d639aa35ac507093a37b424d8e7f006e39940118029000a) (q (ReplayFast.packedGroup 6 0x81c9048971080646b4391823905a30f5c32442cdb0ce1cf46dd8dbd063a0c5c7398e6d040e48244b8840305a20b3411c86498c9226122edc50b000a176c321d20b1cd516162858005247a04046f68585053218a673585db86361acc9e84585b0ce16143148e6d102e176c735841d86361072314d23d0c4b01cc6f645db800a451489481711cca0dac739831d0822487a2c2d23d1bda04042858005010e0c5cb9191f900ce399473b818b1cf615dc03991eb2eda61aa20ec6b32779005673f841d0d6639ac2598ded094e39d401e8e71236239a407680152745107673f87690a1642621efc0ed2b9d03ee01098671cde001403483e312c639dc0768e691cca03ec2bb8e7b031639c207dce650042619c737800500d20f8c4b18e77016e02cc05a83df1cfa47c428480651cd603ec350947728da11da1efce650042619c737800500d20f8c4b18e77016e02cc20e83df30b201943508e6a883b236446e90bd1042054ca31836900064bba1f2d3291cd10f8e6f680ed1cd24f3473298671cde0c34735830f1ce60dac14e83111d021a7c1858e6d10da451440b8873217a02cc0a6800300e10f7e00280e50042619c73798551d02258c0718e770a0a4d842198e7886eb0c6446f84fd277a1a6c3a34293886613f446984770d4639ac34d976d0ae2017c46488830102002c00282931cda535c2e783751cde0c34148825b056a0ebc1d883f91ccd0dd600298671246502c1088215041a39a49de8e651cfa399c0709507049618ea149c43309fa234ca1d8476850308249d641a9892239d401e849b1cfe00842838067000a038c4b180e51cde01ac40b88df0e7d0686323968882a300dc73e84ff1cee12640a581908187040cc2a4037818a39a46f680b70182030c0a88065006e39ac737876f1ce20684739858b29fe0da489d41a180ce39dc27c8e79016e03040328e6b1ce2036406484f70da203ec1a28e7f05da107484a84e30a6d0546062800502a20c448f840c58112008473c8e7f09f25d9201bc037016e0304005800500ca019c7358e7712a6513c14c84f906d239cc73c807329aa207420080c507fe21ac9b78e67075e08e432281a082a339a46f68e6f016e03040a88e6b035239cc201829306d20a0432291950472000c157c86910364e8a140c3691cd2100c6f68037018213dc00286410c7e0a042b88e6702a6213445c92191cda1c3492a83711ce10a4e6f6803729850a0627b8005052619020d4ce691bda054473584f7000a00dc0d4864105020a4ea188e7909f239dc3628eb305210a06002803726de399c0d083af06ea0ffa0d4c14b28b5054601b80b70182030c0028953289e39c41b48e7329aa0ffc2008413075e05449b78e67034219149688239248e21ac34d97e88343030427b8641295215c42e791b312b5054627b800500160ef40628e7909f239dc0a88641295216042c285db0f361c143f74151a5a25c2492392a50d750316a18970928f100de18d831d1cd6513c739400b8062054473b80c51cce002c27b84ff09f239f473c85e3099a148ca18400b818a399c01b8e652d5204140118029000a002c73e81a90502068474082af0a2e038c08091fb1cd251d473741a1801639f414080c51cce008c0d091fb1cdd06860a88e77052639ac351800b1cfa0a040d081a9006e3994b5480230052482c08c8205258639a2140c1a9052639ac0a88e77006e3994b54828107c60f7c74086a3246639cc18783151cde39b4905886d10ee23749d98f111cf218f473a43e381c206a41498e6b001639f40a88e77006e399408280b330ce39bc3148311061605547408e6d109a1a8c72243df83520a4c73580371cca5aa4082831d062e39cc736821106d647b2140c1a9052639ac0058e7d018a399c01b8e652d5204142f18e7901020a041ef8e81063a39cc10891d487bf0314733800b1cfa178c73c85cf03520a4c73581511cee1a8c9dc428181c206a40058e7d006e399408280b330ce39bc3148155108e23841ef41a9852639ac0058e7d02a239dc01b8e65000a15c42bb8e7b0352619c0d08e6f01c2195c3148311061618ec7408e6d0d463e5ca1b83de8353054473b80371cca15dc73d8571001639f401180290352081473492c301c24eda0d4c2931cd6054473b83e51ce606a41878315063a39bc7368e8100fe0974351920b281d06a62b883e3006e39941498e6b050239c41b483e51ce6054473b85771cf6016cb54800522d2206c31286430d8e0a640d44643852639ac0628e67006e399402d96a9005e4a2473683bf26b64d749ce82cb0802449c737462584f601ccc2242818ae20a021f2c0371cca15c41498e6b06d60a0614080371cca5aa4082880707c7002c73e80c51cce008c0148005010239e428785e32c86038a140c00b1cfa0314733800501c20a040408e790bc6190a140c03705023992149c293001639f41898e6d00fe5aa41868e6f30ce00dc732805b063239cc108883911d20f7c0708105000a479c8a843df818a399c0a88e770b9e178ca6b8e78872f143c8534293801639f40d080c51cce054473b80371cca5aa40828023005200bc00292c30a1239a4071820501fa37b41ef85710aee39ec32b863b0bc639e404088328343008c014800501ca471a005c02f001639ac14983193092002c7358293063200dc732821302a239dc2bc80c51cce) (ReplayFast.packedGroup 6 0xb3602e8e6b023203ec17c82851bda0a64c338800852714249db41198d460a4a05fc06f00c6046427c80bf1cf1046607d805d1cd60be41428ded0532619c08c854d05271a8400a8e80817f00148ac80fb00ba39ac17c82851bda0a64c3394d11d02005418b86a11cda21b443b914511ba205c23c80072eb501be23980fb00ba39ac17c82851bda0a64c3380051cca39c4037869b017e3a0400a850b0daa008440084ff1cfa00dc32e8293059a39cc92c8641031650e4a2942cd85320dacbfb8873228a42f440b93e700065d6a149c577031639ea05fc2851bda03ec02e8e6b05f20a64c3394d080df03ec02e8e6b05f20a146f6829930ce016405f8e810d461404562806e817f03ec02e8e6b05f20a146f6829930ce005435089751cf21c3c1868e6c80bb02fc18d8e8101f60a146f68293053e39fc738849b095e129c73b8e7b1cea514402e4293862639b403f83191ce60c6c74082f530ce0a146f682cd0eb639fc24d84a71cee39d4280842f007a01acbbd8817042a083410388d3052639f47338e6908ea39e432e8571072d0b3617a831b1d02619c1428ded059a61d446f8742859b0bd418d8e81062639b418c8e73050a37b4c33850109fa140c73b8e791cfa126c2488e7f1cea4aec40b881f113e25c41998e690802197493481c924ce50c473340bf80ca03ecc3382851bda016400291591cf202041668e77017e13e4219829f002a39c474093bd22aa530c1bd82fd0d3639cc732821122cd0b3603280050a0e038c010987a817f019400280bf1cfa14240718021002a273c9de422d899e12f205fc4f90102019407d9867050a37b405f80151d020bf411688050d364ef2116c2851bda0854739837530e902fe27c80fb30ce0a146f680050042038c2858e810d3a0bf44ba8e71017e084c73240fb9cde03ec73f849b045a03ec73f8e77002a3a0416684a71cea10bc1428ded094e39d401e850108ee2374410837c859b03ec73f8777059a5f0c73542cd9cee03ec73f8777094e39d421780151d02140411682851bda016423b83a522ca162c1ef83491ce639a418580ed05990f7e73b80fb002a3a042808e7f045a0a146f6858b1ce239cc25784a702e239ec73a8e650aee10bc1b5821128dd0e96280906104ba38a4736438d861661321c2c30b282d0df69d183e4845b613c73580fb1cfe005474086a32ec903ee07d869b071a03ec01080050d3e1a847408e770622471207dc2851bda08b40328e6b053a2714116806700ca018c36a86d701f60df43dc8395081e019c03286d524d61b321bece71045a03ec06c986881f70a146f680651cd60a7403180fb1ce60c14168422d80420a146f6800b000a08b414e8e6b1ce2476c88f825f06fa0dec27b837101f64d3c73a8507209e39da116c3a51d0200841428ded000a08b473583df23be038c73683e3061b44dc436422d8c4a0e947408021000a476c1168e770a0a142473c8e7d223e0a146f6843326c2237441080210f720e14038422d861a008411646258c4a0e32134c269052118961d28e8100420a1400283df23be038c73683e310da451440b82850c490f7e1838021050a37b400280e109ee0f7c40089631ced0f7e1428ded07be03ea1d2c0210d590e369e18e6a870b0a146f6800b000600f473a911f04be4d3c1b4838530dd0a1614286b11cdd0a1607e838d0d36127473b82851d0212cc73f8021247a39a4030800b000a619c28584a901c639d417a831b062e0c742178e6b1cda39cc8eb829b00fe097443682071cf6302c43b979511ba399423c857107490e3607e849d1cee12cc73f838d1cd61a841428e81004248f47348061000a1ac4737829b0a1612a40718e75062e0c747368e7323ae100c73d8b9b2f2a18a421146b1850a3a042598e7f00420184356c00501850e361428e81096639fc0108061000a0c6c07e9178850b12cc73f82850d3a5182142c49d1cee14042598e7f095239d4217847711b644bc1c68e6b060e0a1407e802100c200149108e6f1e3239c4732836b1ce60c3c20780e30a42528a142c0fd096639fc0308005050a3e5c14d8e6d1cde477c18582e30a420d121c6c38d158a127473b8501095239d4217847711ba017c91e8e69278a39b418194bd2b3620e4c3393c31cdd0e3624e8e770a0212cc73f84a91cea10bc23b916500be1cf4010923d1cd2018400580050d9a012412f80350cf21b241c687b91cca447cbe39121040a39bc7368e7330ce5012324c2fd22d1190e46f88968c5305d473245db8bb606fa1d2c3a502c9176e1d792bc8b0b0a64c33917485a339941088f2080bb140417e986700ba39b403f82d11cd6482ca6842d19cf64554a5e8e7306f639942bb82111c3d017617e986700ba4f1432142cd9cda081ca02405da9a24aba00ace7f0bb6469c73f86b11cee1a6c02e80fd1bda0054737850b0ed239c42c282cd1cd60a6417c8e6930ce1cf46dd8dbd00e65cb4a5a8817103e21ac060985b228a227c1688e7d050a1004201836929aa39ca2edc05d1cfe142c3b49204859b0334359875680bb142c73f80050c5239fc8d38e7f1ce2005473785db096637b417c805d0b0a39a4c33850b0e7a00146dd8dbd0b3201cc40e881f10d6227c2538e75007a0b343248e7328aa038c35680850406399a356c50b000a038c93180c522950b461968333047208cc39182d08c93))) (q (ReplayFast.packedGroup 6 0xa9235fc74d24a11af622593ce8d6f1e0c84246b58cee007c00e86d3051e5f1c070938a8d630d3c1ce930a8d5b361c32cca9f0f4a362c3d48c770f4e35ac54d87a30c9305842db858b051619242a5848b0b2519261ce86250bb518a633c848b0d91189602980490329176e01a812d2311162e1a7839d2235161624494128aff0d3c33796b88a9b57e43af44bd8112143c9cf44798fd21092230c61f1b01104e6cb871f1b410f963dc839287c7088cb0443df8f221e641c943a5ad321c521cbc33d08490dfe1eb872916590df61eb872901221814aa3428586ae0a121bbc4611e150dd6233856b0f2a4c621b9c73d2eb90cce39682c7144249c2197c10b244d0cb637b973686171b9c5df42d18b3a026a166c4490d1d0a0e8de81f6813714ec22586010ab5002e04d800b0f221edc6ba82830f7231f43d187c512c2231c09c827305a230ec67b8bd507a64664adc822b07b6506465b4285a5f60a14b09400b8f221edc6ba82830f7231f48378d970016354c04d87910f6e35d414187a312ae0b346d0871f272e112c69597b12d2e4c02166c7b71aea354c29d832d11ea354c2ad968d0e6a131cbfd400b8f6e35d43d187930f22051c1b397fd089260d46d0830b12ae249c166871d0e4a002c695430b85065112166c791028e5ff4224962f0d1d0a16b7895b681371e44abe828480171e44bfe944b014a026c00597fa850b1ec46c382850f221edc6ba828312ae23d41688cf7059a1f5c3dc8c7d2ac6354ca10844906161fbc3fe9585065b365c22585251a550c361e9957086171e7438e93950e6230ea168c7932bcd0b363f685f10c32185c6958d53284211242258a2d1b2d0a163db8d750f7231f43c8906f050716642ce90eb1aa504c600d81311a8d099e39882bf0e3106a61bc841307f90686263927682a31fac3f484f5014f03e4053414d8fae1e84b2c40fb863a4e92062c10f2ef902fe078864880df1fac0ff405d8eae144438c403789ce02b200ac4c100271cbc95c400b89d64f02002c00506d201bc0628e6a800b01bc73580131cca0a146f6814d006e0174072800b000a02fc73782fd05ee0bec7408e6d1ce6005413397eb01f6614c40b40fb877e4ea49ad83f90c1a3c32037c03700ba03248f1403780ba01bc080803680df02fc73782851bda0a6407d8e6a806f01bc142805d006e39dc0098e65019a37b40d08e6b0352054474041a18342031207dc0fb00dd06860378369034239ac0098e6500ba0a146f68101020639a44a98e6e8343017406680371cee097c009828505221b14740985d0202064201bc0131cca0174142850109fe040474080371cf903ee12f805d019a0a146f68291017e39bc14f8e7f28121accc308e7680df03ec03794a51cd50536080805c80df01bc07d80131cca017407282851bda01646dd8dbd017e39bc0a684010342205c40e881f050621ac44f8e69065a0ccc1028e6304721c8c49185ff07ae01f451c41a180de017407282851bda01ac166800103410a0e2088e70829b01bc07d80131cca01740a6828303410b3602e80131cca0a0e102893c834301bc02e80e5050a37b402c832e829b004c732805d01ca0a146f6807f00fa02e47368e6728e644ea037c05d050a01bc6f640fb80ba601c07d82851bda068414c814d04be39aa0d0c05d01ca0a146f680131cca39cc10881a10da239aa0d0c0fb0189053602e80cd050a37b414c828f1cd503ee07d8e72823319641cb40fb80ba601c07d807d1cce00241b480131cca084402e82851bda002c00281011cd2100c0a69197109a072445c85da81f70da40098e650422017407282851bda0164491916910ca454c0098e650422017407282851bda016400580050202040c7348e6f228e100c95b8e672882398a037c299300d004e02e8103050a37b473780fb1cd61614434806f002639dc2c38e7d0afe39ec737805d01ca040473482090c8e08e47388401080639cc1bb964c802739bc07d8e6b05f20a146f6829900de15c40d0881711a6451408c8283002611e20d0c2851bda39bc07d8e6b05320174072807281f701bc0b080c580ba0334a61406f801600140b2936900de39dc08c80bf1cde0be41428ded053201bc73b800b000a05949b8805d01ca200205fc10300b901be9d8800b000a05949b8836900ba039406782851bda04040818e69033239bc1bd837706fe0dcc7358e732c060a6417c82070d362c8a02ec0bf00de39dc03380fb00ba39ac17c82851bda619c02c80050a0e031400a802101c60c5c736807f034245a440d92bb092239d20d0c0c500de39dc0338507000a005401080e3063a39cc2838005042208541038e651cfa39a42c390d4818b3a040378e77017e03ec02e8e6b05f20a146f6849b0b0a39fc49d875b0d3e1d1205fc06f1cee019c07d805d1cd60be41428ded0532619c00284f7017e0b4473993791cda031474084911cea00f4035849b102e39fc8a2869f10d903160d08e7d01f6017473582f930ce0a146f68299017e0b44739806f1cee019c0629258834303ec02e8e6b05f2619c1428ded053202fc1688e7300de39dc03380050a0613ec7408e79063a456205fc0c100de39dc1428ded01f601747359867001600149b881650afe161c73d8e7d0a063a0406292170b0a39cc4348e7102e20684734406f8016001416680c100de02fc2b8937102c9) (q (ReplayFast.packedGroup 6 0x2de41948b9ea4a30b3c92543e5a78605a41f245918c0e1fcc2a4925d0f6618ac9288590a66b19c49178e60a653099c28892e4a5a3132c97e51bd8fb233126cfcd4f1b3e35fc2cd8d6285ff097417f82b09f2746f4b8692d09e3f1cc433f82bd0e293c6e9d5814e84233c6c105820504223e4a78dcf1b040608347974f1b9e3e3c6a444c2bf11114c9e37f9616a3171e748c55315810e532a989c5752291380611083bd1c014c2e07394d09e6b3cd458a5303a3fa10ac12980faa5a74b4c980404b809611c297fc3d717e94bde1fb92fd26791c6e06a84c90bd617b492c87950e3544ae01f80eb059e04240e9912aa5df07dc0ff860d2da54bb6b6a911307ed4b4601d80ed00d54b2e03f82f722d14b0e929803d304d3b0603f807b1d8147868ec91e12ed94b0615f975ca57b1804225953f0d794ade3c987970d954abe9578d2f0e5230fa957c7270e4a306a951c72112cd4a6e263801286ef170c1bb436d86da102293ac79f0e3e23a2442c3db24ea5fc20a6c53d033e1f640a692f70c8e2212454c3db1152486a94cc5a1133d4a263d286e10f854a065af85a1168d2c7e58f85a11631436628884cc953728c45088a7913422a6c1ed90d8a4e31c8438f8d30a4df0ae438b526b8f2e1e540b1811ea4c70aa46d3525182e2199a91ecd0518aa59445d0522f8eaa4ae2451c49b114548b6146967aa1b3180c0cf853d21b1482e9058868a1b343641da52278b2a5b2c2c9431987be0c64897520ba2a6452279ad20b164d38c671881751e69488608f949ca43f36dc5f4832b1a0d48760748096a4370f6c1da5219968e17fc6a9520b87b62c2a904cd650bf63682902c79706b657425d4cba90e3e2eaa901c7110f3547ee18283011fc10a5e833829706365d728fac7930b2547c608b97f2920324042f651ed8f5231d23d7c7af190d04fe3d38d6a825f04bc09f8034834f080c0d351eb8e46572a759c7251d6539ee0808e7a906f1edc41b42f985f24daa8f4c2032ef10abe01e82aea3cf130cbe546a78f4a1a9a8f1c07f3009477607c9766a3b313e4a1650618b86418273fc7f51cfd3a063fd8e80a3af1cec87146298f6e18a2874c2e721d1475602491f6a39f040c93751c981ce5f3a8e3c505266947162b99774a37b072cbb551b580ca5dba8d9c5ad262545de016917690e307a443851b18e5a49c28d6c72b2ff53a5603d8e94838f087c0e351a7869e57d28cbc0612e5546560c59690a31b1cacb5344db8bfe136a8c1c7292bbd45f63929600a2f3181cab75177803256d28bac5fd25d945c61ac958ea2c71c4c38c85152991452e07a948487c7178c1f1510980a644220d3c0e9034d452610597e0a28b0b3cbf2513d80c6021410f851ea27708849bc5137882e1fba897c791296544a694d94eea24f17f422585a1301944660a09628880b1014a7650ffa9e61f1a86fc737251543564b3916f0769431e3d69744a14f460ca22509d8636530a0e7d1a5039e4c9a83ec7a70b4217ec8664a198df2286283cc5432af9418609f84690ad5403e9c6956723313ed6390875c9e431e8497b4b5b8ff62d6c9814f1988ae159a788c5f9033e575a785d3910f85158622485609d671804ab24e818c2660aa73fc7b121bd39f61eb8723129939ee28580fa9cf30f54b924e778df2567273ac5432aee48ba1cbc7f9072d39ce39195ba9ce336340cf8b6884ff01ec02c80e7201d054e073803900d6205c42288d300f6016410984ff28c615e48a5801102a609fc23e4e6f8f6e164a736c39d2f4a04f48894e6ba6ba1c6a31bd66f0992038c31b8e589cd30f5c048860520fa0b82733c60d036a351a732c6711cc7118c98c4e618e321c4c722c3170ead382633795808f1b14ec3c68af684d30e4c1ca831904d132be1878345019632ba1d8cfe107623fba6f6d7c725b60f2418c822107f936f61959018961b0d3cb5c4aed961a2bb46de8c2a86db43fc1b64dbd96f60eac6de86f9188a1d642cc93db0fea0d0cb7d8bef04f652f47f14dbd8b3630ca6ddc72f211535a61f383572615302e09c8198961b30ac5868aec97931f641a68874961b166c6198b0d165b0cac5bd4b238a924c02586d0e1181d2bb63228e9a947306843ca97b0935316f49ed480780be201a4c2c59f2889026e2cd809a92eb1b0491d496f8ff24ce24b5c53b0f4e4f724a9c9532de5256e102823492a7183430994a8927b150c263949f0ad9029e33881a1145e013c17380a692771accbd74935926a2bbc1e68aec926b0f4c1e78b0c92330f5c1ea8c06920306fc0e282230bcd23fe27e97d891d31f64bc348e7874e5b5205bc5a311fe2404469886908ea030405b823491b713fc323857308ea60cc2d148bb91aa206423a80b700d922e62ac8128855f0abca6c48b7821220f245ac4fb270d22760fd804d03f1226e029804f03f9226602c829905f2452a44bc94d0f061a1a445c34f2df258ca442c3d125fe446243bc10f038121ce026954090e3043c10b81c090df0134054486d8aa2153c84648598fee4ce241cd6a30f3520de2dd91f4906718bc72c482f8e5e50d240fc03305920c5ca4a48098cfe0682403ce430a022022402c04101d207349c181a4900300bc00d82768ebf583434447478e6a1fdc83c47458e565fec6d3859528211cfe37489f706564672375c15d06ae53e2368c7492ead1b1e37489f72336) (ReplayFast.packedGroup 6 0x25ec8fb8117027204b434d818111c2428c03b817b00c25f141e5949d006a120ca0387310d924e94071977324ae0884874831b071212847e78fcd1f963a9425f8f90894312848a381cd109e3b4c76c8ed511ba4712250cfad1f523eacbe890bf1c810e267e98edb039a3eba18dcb6916d62c9c57586e91b790a86024811704be12a4096814103022384851807702f6001c0a5806900c2447c147912101a6038418d8423272e527401a84830d9235c43d184470ef2148c851911f2242108cbe392db04f21284150921f071218a49a396788543448413c82a1094129065f38c49064a34124bdc4a912d31cb451648e18306045a43cc041039a492a403c50108f5194e3dd859328721e640c34117822e194a3e6c3250656311a3d7c79f0f423562363c7a723d91b0e03f807b01023b0a23bc32b06522b62135c5bf031b183c2b74117822e0e74be38da7093a0184024825f095212cc08b839d051e034c895800702964e5c8aa97c725b6447c1d583a7031a09e403484770a461284150921f0f4e0e243148c8519863594b9d859d04d518a63d386c7171e18a45d743899a0a1b1c5d042a187120a846428cc31b6e359468283db0b3a4072150c2a1171e2ebc5d08be90c532ef43ec83cd0e4237f2150c2a10dd221e46438d070f5e18a466244a1af8e4b6c13c84a11b022f1463a8d830f520a84363887918e632c4675862991425cea250cd8119da0cac5e2447784be045c1ce8049051e0384be3911f07560e9c03b85372a1647dc39d82f309e248421c4d0290aee40920c3d5e12e31045e259811682eb15dc9d7411784be01240308367069e0a3c069831b0941001e12f804900c212cc003816902ea4ecc1b396d5022e0d3c147833f2f4a037418d862902c9001e259825f0712001ca4694bd278a0a44b60969926e20fd406e86c302f60604a6993431ed2108c0c38f731e8a3c8c23b91c2830f108c3e681871e911f369d88f2c8d87001c329d189297911de79b8f7308063d5a0c3c75b19fe2e7468140078966097c024806108ee1b0c9dc828f01a6001c0c3817b06ce128649b84832d45001e030804904be12a425986c327720a3c069939722560bd407080dd2f8e4b6c88f847709421a6c1c4807726d212746b88007030204b409c93432146527401a8211085a111c3bc852310e6273c32988071e71194e74a8f690f9a25ec7a7400784be12a425986c32772018424e84a1223e4da4024828f01a64e5c89582f52f8e4b6c23b869b071201a40c983ab0ca631a4003896911c21f347c58f7d1f1a3dd477c85590806337466f86e9172523867ab8f4f1ea63d347789377085e156402188d5119a44cc22688b9099e072495547cd81e21f3420188e10eb63dec7c28f45085e01fc4bd48e1948236dc6748cdd0b3a23823e6cf731eda3dac3e68f4092d3081c7b98f6f1eea3dac7a58ef30eb615646b2400792d2001a634c1931e6e3cbc7188f2b1dde3ce4798875b0ab231a466e83db194d25a61038f711ee63dbc7ba8f6b1e963bcc74492a10eb615640ec81ff1685001e0038f391e8e3a4c7ba8f591df200fc0ec82cf0806492a003c969139e201c0038f771eda3d3c7a18ef71d1a100c02181d924a1001e003897b085e3d324b4c07f00f63a12003c50100be25ec05f8007002210bc41f8e8b1dea076409148079e6e3ca47998f310f9b01fc403465384be12a425984a103260eac36193b900c212746b88477126e447c9b4828f05ea038406997c725b61a6c1c4807700924884108811f006a10b422387790a461f3432981f925563a544b48dff12f6273e4e78f2b01d63a0a6ffcf251eb1273e07880e91d0d25a67b689691e6925ee02f850122cd23867c48f81100e3de23e6c4a93036475451687e924251de629b87fd09c6596a361c47709660184890849d139e4daa23bc4a909660e2403b804900c20c6ca6191b10d8646ec362850b0636097c8fb8477071a0bb49d2925688ef0b2c1ce850b0d362b0492c85db01c610b41108731274a495c874877908ee3c723bcc7791efe13ec7c1477989fe13e47c3447788ee3d3c7a68e871eaa3d4425fc5d10f9911de23b8f5d11aa3d8441288e1256a12fc2e88e908943097c25984a1030606343bc438989620e223bcc3672312570c49b4389896612a412f804900c212741c4943924e647dc3bc96fb29791de69cb95330ede02321c4c4a909661274290852f0a4a097c024806112f656148fb87371bfe4554890838907024a3c889917f02824efc3b7877926d61b243f793a5010a1e542f7861aa77f02349ddc74926d537fe12f897b2772447c147831b1bfd4ee63dc91ba9bff12a44bd9585093a12cc02491f700c202349b58dfea76f156446d497b895212cc292825f00925234a5e93c52d820e74a69970f255649cc4bd91f69ee3081c1048f70a3770d3c8dd53b3a97a05a48c444518ab2010c22853b19eb6100c7a453ab8ae63d7a0a6c3d102994e9604493851cd944ae835979e9e4b3be47498f2522563d1a23bc4771ebd4e7e3cd93918aa24e429cbc8370a96543a9cac24b0c2607e29c8c54f00694e1e2d08bb8a70b110cb7c52218f2a48829c1c58f0a9218fa9bbcf591e9e390c7a6537184be5b049e292da973b1b845ce536f8b3a16845df536b8f72097c36486791cd94da61d38422a68f16746b250a3a1460fd4a5e4be597ca)))) (q (q (ReplayFast.packedGroup 6 0x291c1ea87a901b20324032806320de46bc4b0822f118e2aa420385c906923fa41b58f529323296c523899d0ac228442ce906f12c2231c5308aa913220f54aac4991a1420184031859d20de255c47a8aa915ee04840c885fb12be2484a1e84af13322aa403380632b5a192cb4d86e30dba2644a85899694c32674508859d14b615842e4943d01b2035c03280631fd23d4c1b583fd2039296e2b089d1148e0cac56649cd816601b24e3ca8901b20324033806500c627341a4827b1e763f9c2bb8fe893630cac4e6499d99d22b4a3d6d139229115866748ad3134228443d6899d0ac216842978aa88ac3180c4e3906f12ae23d42b086f70a4a296a2b0c06700c226c42b084b4938f29844d049b181ae03240318061138d26763d68a11134226c44ce49c7938e06424d8c9b114c3291c30185990b9241bc554895f045e54124d8ca4700ca14bc2928aa9214226c42d0822f1c21267667487ad0a4a29823d6ca470f5a0f544d047ad8f5a019c0328ac313171d24a9d47ad8c021e84508815307563a142cc85c90b7606140c58aa9133a2744523906f12ae23d43d680170192133c054860100ca09ec3708a43045e37f44c586fd2842377475d84d727c9290e6ff906e933b2aa400b80c9099e02a406d80d700ce01940318a89148626744e6827b1e4e37547dd8ea31e0615e494b81d31f82134c7c7863b0bc63ef2742c15300c6018429790a11c630d940c84e1184f63efa6feca47045e290c4c88ceb8e4a449a5cec59d2f4e180c5ce4ce98756054a639c5c900c2018c556c24b222d29ae0a0819094d31c9433590b49437019c03185bb2e2126061e6921a82a7054c5238aad13022aa46398ceb14d229ac3d3898512be24846748a1b130e08bc70897209437018c0308e1f155229a44c28961118e08ac0bf94d32daa27e47448a1a99d3260406b80c900c6018422f8ce9032d33ae4c080d7019216ec741845f19d304e412c4c7381ae032403180610b86117c0cb813b04b126060a98a790b922602556c15318e629dc54dc5c31303050422f415398e6054c569497d91ea2bda0a9caad1552291c2aa806500c601842e4845f032e048409c822b1bfa054c2ce944519d63d8c7fb895706d623d4674897c82a7172422f813900c2018c0cb80671302054c54d94bf15152a6e5238a8b0c3a0f643158871295e2a6a4c0c139148e035c033806307aa0f344c58981297e0d4431588712679054e1158a4700ce0194031806128d23d6c8168fef1c9638c436a829d304a3b449348153206538c6c0f8a109bfb01840318aad155217240cb822b08be04845238065071e50541ec974f19d71674a22895712c223d4463910d1bdd2ab6523806300c217ec2d08aad045608bc741818f1c6204846754aad9bfa16843228aad29a650543d195891c23019c8508fcd00c63cb42bc8e869bfb16843228a471c223a14556862913fa37f43e28961118e3a1c09c96d5143e3a261e683db08113a1e523806700ca018c03090a113163cb47e68fb71c5a0f54a2191ae955b16842fd806700c616eca5f845f0c3a04845564e859c22291c115822f1c623a0e03180610b76065a718c06300c2262c70fc139031d38462d085fb00c60184a22853b12ae23d42ae8121285217ec2d094451bff54144af4dfd8c5256226dec06700c6018470885791c9d33fe1a8963094e729cc4ed917b04e629b2675d445102237ba674c6031bdd31cea0f8c7299631ec43e84c7381b231cc38080c90692291c06b806500c60ff45668a1113a20cac9f04c73ac2e035c064806300c21734b62912898d3605c96d4c2d8cd6571a60fc5f911d1238e471918e973b1674a10497b8282283a49bc24d2cd124ce0da88e1260e4b44b0948e18f3243249c8487980aa574a3bcc2bf260e0f1c3cb83570452453497246298f4e1ea44fe45df8f2e1e4c3cc86cf2bfa24da2b1c5c306a743943cb87930f3205041d3911321ce15ac22f835301a60cfc9fd8933032a12b424b86ce88bf0184a324353828243943cc856b00ae15a41d390e706aa444c1a99785006a117c3f587ed00ae1e5c13b871324be1c6498191fd062a456a1a9c35321c912fe23198428943185c2b743758b860dd21f2c1110ac644221c4c3db2e8a4fa4944431b983e30b42ce8c2085430214a7540078966001a0bace1f001a4a1a08bc07b01023a72046c5df0a1e5b2a03bc08520ee4e7c43b400784be01dc14880d300c2012408b84a9297a0604003814b2d825c3c096803506324f14a46849d088e0234c2184e509ce0bcc8fb408d893a023412f80772d82001c08b817b09520604096829101ba4dc409c81bf291a0bd4b4c88e121464aac0ba91b123a905d6165827317ae41641508fc71fba3e647578fdf01d614040ba42a1a06a0f2c2019018811b045c12f84a900ee52f40c0800702965b04b878139278a5234024927323ee149439b831a80ef045c12f804900c204b4150807701a2037401a94c309064eea03bc04912f647dc1508737022e04e403b808d0a4214948da91db06374aac179408d822e05ec024897b23ee06041508a8506c6034c502808d298646841f242a1809225ec8fb811704be04b403b80070296018415087b9051a4ee418d83ef15820e221e5cfb1207e3f5476e820b10f10e2601a80e30906501a18dc0070296097c25482a127720a343dc83690092) (q (ReplayFast.packedGroup 6 0x1961d387fb230d018e39c920c802f005c4e84061a0863fdc3519052804f1c9409440238f3247d200bc98b1552023c1d38a9b002e16640119789282a5ccc0908ad32e9e29e4561966b27962bda011c0170b76166404783a71536262c5548ad300465b540908a8b142241bc4ab897d14f1008e06b808f074e005c5698599004617c43f5898b155203641ff84270456290c508401795a6262c04783a71536009c0c789bb00ce018ca5f80231552168404783a71082261c06d80d70192019400b8f650c7e1edc30585d9135e02a45268eb51fea02442698a72804f023c1d3806100c6065c11580230be2262c5548065004e539ca0a84150f46386c36a8ad31bfe1f02013c08f074e117c090806100c6065c1158a9b004617c44c58aa9004e29dc0c28a8915ee23d448e8650830b023c1d38a9b004e29dc506845f0242018403181970456008c2f8898b1552019ca5f861d0c9a247447a855d0a7220dc55f827b136d009e04783a708be04840308063032e08ac54d80230be2262c5548067004e52fc30e864d123e256483792f113f1009e314822b011e019c032806300c25b1c8218ff71ca23d8c20a829d2062432c1b5857913f9008e4cb8a9b004500963fc8f1280470184032808f0046009420f84211c36262c4d9818f095e5b1a012c08f074e262c01180c901b601940308017004a1fbc0138e1b0d2609dca1f8184804f036406489c705da05fc0138344830b1cec29b4023811e0e9c0c289b3135626444df80d71316036c320806500c2271414e8023095e386a011c0d7011e1fe406c80c9004645b420b838d068a4b6c16581bf095e023c20080631ece12941e54991811e03640648017004a26443f749c580ca3edc07680671fe6018c79e973f1ff212bc2528a8909fe3fec7f886e1209d264621582ed13220d120c2c9c5011e01841d381851c5927164d9898b138a26ac06d80d700c2008c0bf818b2daa0d9c0df87990c8217a4a248e52938f023c06c80c9002e4a1421082ed068a3c4c94949c5931626cc0c78061011e0e9c728418f954e60720c2c9b31316036c06b86410456023c0318061030a0e9c0c74185845626cc4df8185283a36f45448dbd00ca018425789c51c361ba49368a86938b01842578e54937f023c03180612fc526ce0338063136652fa4ddc08f00ca018c1d0912f143526de0328ff69367262c30e8aa9011e16ec1d38f651d061e8c1158ad32b1229e24d8c1212f1126ae04783a71081269e398871493431cd4979499d87a25e8211dc32717bd08de11d80b3046d26662f888e89317262c4cbc3a7011d264678982769317172439f4841811e018c03082491c3d1dc62e5873f811e018c0308257032d101636d923e804f1cd43998771004d0dd630388588683182498d41e78b9e13320f0c1470941054e39887ee811f054c1ce808e82531f5cb94408f82a628440f0898b080a1e743d4836504e6023c0948467134e2662094ca4700ce01944d98a7513b6079c374873f0e463c2c4d7873d0de61b32047c0c901b20d04523806500c6018400b85250dfa0dd452680ab0a5e26cc4ed87291bea2aa46d883d3064a00fc04780910bfa04a4420881d00da383c6dc8e3706d6423a202c98b03c2101467486fd133a29da202c1e102a610144c58a1102a6170c4ce86f30dfe2afc4c8836528d5262e0a983ab15a6005c01282770596054c1b281e11422265c4d08a6d131629cc39285251499262e03380651315268639b80d70192170c4cc8377264a51ac548822b134e2aa412c844921d61e443ca944913422a0cac8859f214d2686033806513421b5436c86e70d9e27124d0c7a90f86255c493868f0e4a298a4cbca110f52054c1b289a113320ddc4d38449132e272452e8ab10dce1c94841499788921ea45238997306a26fc37495ea934f569413590a09343078453c499d80ce01842e193d69333018c03085c314d5265e38f872114b126460a983ab1322271a202c3ab14ed079e51b89da83c3079c29781e10272079c508899d0f52018c0308017004a2aa42fd85a10f8a257c490840504ee1bf49668191094a46c2202c99d04e6101455b86e713a110161398a11133a079c55b87a9155216843e289571d66149453141e79422267452387bf03ce07844cb895713322aa42d0840513920c944f2827315621b9c7598a5d0ffa2aba202c5a10bf6291c194832b134e09cc4df86e3080a5e824cccc7303c1265e031806120de16642d08aad155126460a98a47075626c456441e799d228440f08ad30f52079c115824b155215862fd85a11bfe1f120f3c7a9148e04e40318061032216642e485bb0f8a25844638561080e0f6c0f38a8a8ac31ea452385990f8a255c47a83d3079a079c4ef8a1f26a650645278a7f04e6520c2258a8283cf1ea42cc87c512ae23d455485fb03ce5b949a985610c3e26441688997283228c24cbc2731525264650b941914a115863e2895f1242192c55441e78b321f144af89211552192c033806500c6018430f901f1c9212bcb4d829d135650644dd41e1942215844ce8a5b1322268406c80c90692018403389970b32291c0a987a907aa266420688c112b21f0c36a88bf10ba180c03181e1032249a4a5f8a872ca226da0f0c06500c60184090817d03c2079c7958e2b1c2e082c08580e71e3526662cc815300c601841158e30932f) (ReplayFast.packedGroup 6 0xe7413a826f1ed649cc22c8a5c9eef27f433a86989ee7119cad2474b8e9650027b8c15d07e60e3a7b7c7d919553dae0108f5302b219d27b2c30b0e663d86516845900423d3264fcc9f0b3e32827acc497000e504a5a4cd530b3e351259ecb4916793d5e11091aa9eab55141794f538f2e1e3c7a54f518c3e36727a7c12d138d3d361378aa6955b5cdc55683969e970e544a483928a5b14b428e80e29e93033c06f82589e8f0f4c1ea8af89e8b18045984f43800e12d27a0cc09079e323a746c5c3264a3a3499d4a3588ae28d2799c7252ea1355656985ee99f316847998d5497e31b64373905f176f16845db493599f21b845cc46c9926a1b241e883d717e13ce6019801f04ed3cde3028d0e9e671b845da4d919b222f32185c30b1e5b3cb47994d4d8c023532799cbdd0dc236a2798c4272f7e3cbe0b3838e9e5b1b64795c6e717c536463708d909e4f00cc1644f1d869e464a781cb65188202446984ba78bf618045d3456d819657ea185cdf5061515aea53856b0ada16b430486389d47150c3cd4e9d938a29fa185ce7f1d46534c1858f1d0a5e149459487c512ae23d47818e9d1e4d3ca6290853301c50c2e297830a9e4f2ef43738d5a86170c2c77986e71e4b58ec6a64ef39762167c5d9430b9ada16742d0830a9d471ee436a848902c23a8c7794f2387e20fcc0714f2187220e541f8927c97ef0f4c5fb4f1d8f4e3c0eb168d7888b7185423685690ace116c097446d8c2a15144e2812f08da15ba364c3d5126916063ca85810d913be606b81fe9def1fb43f5877a9deb49f40cb4ef38b7620dca8d94390a921b24a5486b09de3043c0e249b78be626da777c35707ce5424aa44e7f9cfe3b5637386e317cd38ae3ec8e2a9d67185c3cc8a1f08d24baa757c67724a93a960b186529d47058401086d5106e12243ca951b2e0a18cc146851e9cd31ca47344e9d9bde3a4e09091889d1b115c097435b86b65c5a745c28b2e093a2609980349d0f17f42fd8d0e9d0b2b4c4454e8387de038a73fcdad0dd22f7273dc973231139b61ea8f089ccf152c5454e498996099a71bc35104e24c1c0d889ba9c63112c3474e2d836a0d4467f80d904524cf25e4c607259d21b629e886c8d071a0c5e44e2b879e55c270fc4cb0e25385e052861903f5384630988589c1f1ff48454a9b8ff646a2128c25113e62a6c740497d8c3225f2701c7530eaa038a440c881271937fe2ff918a9bfb185c99c49b78b3e26da6fac39d1b9d241e48385d69bab15045454dcf8282444a6e3c5470a8a36f61388db984da00d26d8c0cd213d0cee0d6833a9ae33b7401c80e722bd33ae2f990ce99d30d0c80c4c73844256aa1f2c8010381005e00b83e496b7005c98a42a1802e0a82329c0170ca501de00b8076961b005c9cf4ad3802e4e420c3c017030d2b3600b93a49593005c9cb4ac3802e4422097c017025d1c6e00b871a957f005c97b4ab7802e458a558c017240918de00b8636955b005c73d4aa9802e44ea553c0171cd92a6e00b8b5a92eb005c4ba4333802e0cca324c0170c9115fe00b857e8bb7005c2ed44bd802e12f2549c01729392a2e00b96369073005c41c488b802e222a35fc0170d7d2a2600b9158950f005c9a74a83802e5e12061c017018503ee00b80fa94ff005cb584a79802e610233ac0170ce929de00b8e0294eb005ca7b4a73802e5f72536c0172f2529ae00b95b28677005c19d4a63802e455a530c0172f59297600b97a494b7005c9d04a59802e5c02528c0172a31293e00b96d0949b005c8d34a47802e5baa521c0172d5d28ee00b8b0c946f005c9304a35802e5a02518c0172d45288600b91948a37005c28d4a1f802e5a7250dc017253d285e00b951c942b005cb1c4a11802e4bf2506c0172b5127f600b8a2093f3005c51a49e5802e477a4efc01726f1276e00b93a68483005c12049d1802e49624e4c017249d0ce600b833892e7005c4b949c7802e4232071c01701c5147e00b851e806b005c01a49c5802e41aa4dfc0171ae126ee1b992e4936f187c85349b3a52217aa4d7c6e30fca112c4c3877f0f023e74a5d49aba65a1e0450a499782724d4a4c8c73521c5262e300844b19d61dfc3c08f9d279d261e75994de86db09ec1b6497d814a4a9c0fe84b72b4524ce33b971c923f1864bcb48e1a22257fcaec486d97921a0ca4148418f52462a3b8c02f2c091cfe00b97b12602131c39583bf0e2e14b492c46c1857e562c13346938122371a326c2c7078502be0578a0b009a15b2314c54d077e5ec22ecc5172401153639784c703421c5c33b9246882f4c04a678795082d134e00b95770a8606d40a389332f62399a1e5c60d0795117e0488dce8843005c43643cb802e06d41e592fb0286238220bc60b098e0684bed85ea882b1b84afb43ff802e4e44bc6803487970d440da94cf11364c1c6a3438d8f360dce00b86c081b309c406c4353865615320c7c2a906e5061639790e281b7167c86640d9802e533497d82bb2721035e00b81432d49023e1459646802f023c00b83a9002e173400b877114762aa404790e101ae1fd48528e7f08be0d4ca2486d50242036c06c8a7915862adc57b866b257a23e4531892b2e7a438a06dc6ff002d0366047801721c22a2a06bc08f002e166406b8aa9147618749c483532d15035e04780170752166439f40c9860e4c2a033c53b1e41))) (q (ReplayFast.packedGroup 6 0x21b647a886ca3bf1c9471851dbae4e255a8eac5a12dcd44fe3908fb52d265d2c3b197b505fa082489f497d933e520c090897ca22b0f541e68b148a3b029430c87350fde04e488a8a0500de14749368f4713f2288a8e1cce10c062c9a82fd29d20bd355e3798d56a377092c646c1392ff24aca5fbcbf50b4232341e68bf6a2c7092c09c81f926be458a8d7cc2b0b3a30ca8d4c24b132d2bd61ea83d32252167457a51958496184c09c92b3232a07e28d3cd5b0b3a35e2639ca5918e600d28cac0f32ca9464e1ed88bc938722944e1437782820dda686c27113893426686859f1a11461e3008c12992b17f464a517f879237e443b445d88ba271a8b1c1390c26092c0ff85c922c5459e135826d191d458e0c882730a4603ca646cc8d180d457e3039490a2b3014ca504aa585d24b6a4cdcaa525ae266a545d4f5151531ce0d88c73157d455e89097c725b5322614c900c97e70f341e98bf297ff2ffc1e78c88a2530f541e98af296030f541e68b009e83039c8944e3789663d020dbc35f036d292e5028e368b031edc2c043cba78e0f2a06cd3c701b1262e52584d28b6b16844c545918b6a16421c4c7a50711451607391448d6f1df435b4ceb8b3e33aa8a3c6f32b89161637985849d1b2294746408f8cf6023a89dc60d262d44e630591e688bb19cc22e411780fa045a3d7c79d0f5d0e0e1c191f09e231f6478846498f6e192244bc79f112d226607788988ebf1c9c3af437f8c0a0dfa895c501308d29865028a60a253010493d4915841e2452526c795149918de2a486368667021c19948b9808622e235bc7db0d6d24f6305893ca24f03c4a05462789fe189a182c305246529e6ad38a7899170c1ca684c4d869e5b0a59ed5a72f01136e39484da94e73bf45394a6bab4e29aa59ccb3d0b42167c59c4b0f961e0f4497f4b0f961e0f3c5794bf597ea30041e78c8a97eb0f4c1e68bf49637300c1eb8b1a960731341e88b02963330041eb8b18962f449c58b83d717fd449e1e983d515e1407e80f8b2707ae303a88bcb6507aa33f2886c48b2dfd3616ac88d84a21310ec02a8470a1d73c043938efe9547323c55150e798be181458550e5964e181466a50dd86ca561c34750cf962a17e465a4cef9ab617ec6cb4cb999de17cc2fc8b5e991f11a422b8f6097172714a53456f8ace15bc2a2812e96ef0a6c80a4b7596ee1b743748b7496232e2c3738cb892fb11244be4af995f22c441eb8bf895f30f3c1e88af896432c8458883d5191d2c861e683d116413d1633c848308aa153cbfa462b8b6618aa5d3cba7176617f45d14d578b0a570cae24d1182721b541d395e70492177c68884890092013cb89434b85d60d2a5e8cbab0dc234ca5bbcbd116ed2ee66ab86e7177134860cb90c92fe5344601086d518db177c2418a3096a72d4c3028d2098c734ec3028b688c571524315954c98c315248674b9b973631b46314b9b8b42167c6304b43973634447a24b3396662d0a867c5bb2a99432e2258b9c98df1e9c3d48c6ea193066408681969687344c3028b429e33271478c5025844245327eec6cd29ba1b2c248964e9f5f11a4029856e9e33170c2b485c31e3204ba7bbd2db1bf20ff27a3d4af25b606b416280e298db16746364b4996921684b1a4f41893a001c3664f3783763cdc2f587992de13cde0dd85ec9e4b5bc499e4e8784de3dda6a4d56d1a1e17dc6a44ca38b42328a6c8cfaf1e812cfe8128b3e9adb35b47924d4d93fa4c6267cc2130a0609fa63dce871a9a349259fcf37167d2e6e6888b4096db3d1c7ee8b20926b24d436c86e717352b6e6b085a11b392b665b68adb07a62b62633cc7b0b42319a5f8cbf10f7e33e46c850b587ae2ff2700ce010442417e9a183669b23417c6c84c8d879e3232853ccd507b63272851cd310c02356a62bcc5718b218046314c578bfa17ec62b50a199ee17ec670509f82be20da846cc7d0b4231aa845c0d714620d9a841d6b32dae303a835c229044a163a82cc26f138e035cb425043a07e2d1c3008b36a07f180c3028d16a053550c3018601162d40963018601165d407e1ea83d315fd3fa60a09746937f57244df4fe787d64b6a7c5c44b19a9310e7c58603188516163db8584999b33343028b209fbf177c0ad8a8a9ce308bc8cc40f581ea0bca713ce71198506de0db8e2696a72d4c2fb8b2e9fbb0f5c6044d218bf234827e7c245032120463d487c510223f2c4d54b338c0618045994fcb8f0a156a5b6c3d707aa2db27e3c6030bf62d7a7e0c3a7142a3e727dfc3a714b93ef630389009f772b4c0dc92c69f5f0f341e98bf895672acc67e4a15874e0fac51b825314293e763fc8f9d08493ea62ef848b14613e76213824306713e66086970e88bb1174c214f879e86504a7c2c04f00a607fa7bdca5103fd3d9656985e69ec327147bd430b9eca0c2c7c38f8486170c2c3968f6106153e462138f8f9392199a7c6c3ed071d3e2e5d1860515bd310e3008adc97a31b846214bb79f162f4436e8bb7179d2f469c38bd09f171ba43708d990b4235727c4c26f04ea2714bcf4f878dd21b846d94f8597ce3e0e36e8be29f03040c1a24f7f819a038429b4d4f9a9e1ba4779d36f1de53df69da90dd0a6d3dee09794a69ed719c4b414d198b42167468c4f659eca3dac18543a5a78a0e927bccaeb07aa2e827bbc0210daa3dda7b5c0210daa) (q (ReplayFast.packedGroup 6 0x3f2e7e58938a0c7418c7da84b7282d50667018e1ea82f1cf49825415a08632ac68b8b47177a35943ec83d12cc1504e1878348a8231fbc0ff824b0ff92b2e3fb8acaa81f2cdc3948afea44b4894426540d8e4a1c9c5f550b5a81a42d458a51eda3da1f649d9d3b3231547b662887a923d92fe664c872917f150361e783d115fd502e30385e8995f1fec6574f8f874e17c459487fb04ae2a6c03285c91f1d2cae4748b2aa1972ef45ee8aeb175e432c5e24caf84ae32baa04c7491b4e46b4be385950d99501e57585f917954fde3ec8c9ca7eb5d7498282c901c2500298dc0cb2be52f9692c967f009e4c6a3e6c7cd17c91aae355943893f7031c069834913f545ae301855a981b10ec71942ffa2d60bfa3e6c7cd1a061f3460653e9825a4f9e09e8034a5df5f0497742db864e0b6a648c72319214bbec07871687cb0d441e48df907c9496644d8d469b4b18340d98130982317f42fd8c10885744d49da4427abce04e412483a706aa10ac21392ef0697013c1a548a9879a22a265fca69197d319e6339500975349645d48bd898cf319c8c5436f8f520d341b74d339a661c946d243ad8b320eb2606c32718192ea63908ba89b2b0c94a9c44f18e6e033419b831509e23d52618cc291862166c61c4c6d84ea1bcc6364d599b2a3562689c7251a254f863ca8712a7970f6c73c4a69889629a271ec27104da38f292cc72517513bce1378d4c97873bcc5e98bc30b362eea6a6c6751a9907461ed8981303e101c0e8847696bb119cbcf4b4d96ba2d142cd8b4c9bab200492c4c91864e3c2a4d0c60b1341311e36a91b0964b4f2c60d8721188d05260a48dd490af59fc42b95d496272c4c59283d119214f5e15f917ea7a3281496d8e25279f0adc50b4d9bac3625326bdd30b0069357e6bd8d5f0b36366a589c3d5079a2c4a9e6c7150e2e19f426653cb8e521c8c69c53c78d7e1c52985cad326154e7e77d939e903f0dcc40f8034a77f5484b8385e8a7434e846f84975806a132c4ba4e1fa49e021c1b98e1f00692c6e3938af095eb1efc58c8af50b3a2c6a9ddcced0b3a33829d9c77f25994ec633492f6a6f3145c73052199f8e4862906d20d0c064de29d0c7952e3534fe2e995950a7a34fa656c98127420eca64fcc9f0b3a16846564c678f4a1ea4633485780a24c6a085c2030216069442b82fe9943180465053af99260f4459353a78e924e9633b95be98271c943938c12a7430aa40cd8a38a73f34c43948c40a5d71f5c6c74cdf99be0f4c6144afda5d62bf460653978f3e608257ed2eb15f94e46649834d18a94e2622595130d793c960da8f2507954e1e3e18957231655c438f8c48a6f317d45aa53179e6a17e467890cf07b631da943c0a3006930fe9438c470e3e30fa5fdd31717f54dde0dc85e8a6e3052455147058cfe1c129b7d6a129dd4dae33b922f27361c629a7c71f0e4e2bea382c3730e0a021c9275347888242e4b01532d95a617a298dd67f0156032c1fc5317879e0f4c648521b836a18342a784cb0bd936ae070952497f72fec1e68c0c9a5f1e6490d4d0f9a5e343c6d5529d8cfa207e40f929697ff32dc67b83db18f91c161b9870d0e0a034c94e434786220d1a5f9cbf317fd095612a819695eb2bd41e98afd87aa2bf298ac7d718ed308e61187250e4e3042985c4cb088d4c0e280847488ff10f423f8e609a1f1c7c3928d389847308c3948d0ea5ff21046404f2f80623cba97ec6e30b694bee58a8c9d01222ff297bc72f24ee495c38945c58b8a15a4894c7eb0fa12c668948b18a5d70f5c1e98b24a5a31f646614d2f8e421c7c6974aa3938a2a8a95ec3511462207c95e52cd8f3e54aa8c6c72b231a1c4a963c0310c12132c48052bd8f2e4a5c51852a79d360f5c94052a19aca16846d0529f9a4e168468951a3a3463622928d39d24a13ef6164805c9e5f132c7de44239e5e108a94ec67d249e42e43ab5297898a49da7a1c481096934b6b5f85e88d9f120c21d8f430d9d18d62648634984b2d041eb8c24987b1f6465d4c15987a1c8c390871f182930f694b8c3d0e5234b294bc7250e4e3062948c3eb295d4a1e39187271b5549eead887c4a4e7368c6c7861f1b0549b6ad887c2a11709b4138908aa4d35bec1a796250bb549865038e668917122c2ef494f8a82253a3afc0910ebd497e1eb80912d59399e33b94f51cce00d2093c107024d484e10e914298170e9c1248c0a955b2ab45424e3fa942369a212c9492786109271eca31242532c63fa8cb08d4338f434f86a1209138f67f9869d1ff929165228e3d0d3a38fa92cd4a1249d017602e8714a4af0c5c1645251a49e426402e867d2171493e38a871701120dca8adc2e707912ab653e8aac948b1a7c52244f189e20bca23cc0e1019e456c1a284789f030e9c7c0524b9a42109a890d11f22421092919ca0506a22c327c0ca9b00ca0c3c7c0414d8f420532910c03b007200124dfc7950f2226fa230c4611b41486e3cb8446a42704bc1b3446188c236328adc0e122b548460808536995f10ac6578426a41b2d1c2fc8d4a95e72bcc3028c10978f090444e4a97914a26542fc8a9695cb2b942fc8bc6a40b2a4c53f4c7998d6180c5854b0387aa2c2a580cb011605319663c8c64a3fb09ec6eb51f5845e47528f8c22f2dcd225e3e1895712b2249c44b51ed8d6e462a4bfc087010625fa8f3c1bd0791) (ReplayFast.packedGroup 6 0x1f6e35b918b1f8e2d1c6ff8d528e871f6c3f093868d831534198868113422cec23b87c312ae1efc3cf96f7231655c46158e9b17de2ff44368c348d0f182c50186288c2b18542a184c7127a2404224802f27621a1a2a6d191066111961a8854c8147028c2328a2e8c53131c13386c10f2a18a22a6c2bf25c24ca49b18a36882f0afc96e854d082d1a9e3ca92d28d4b2b942ff8ae288ef2cc41f243318d02225c54d8681130e09c444b8477066234ac62f8b3719aa08bc1ea981f07b20f6c6348c9c86630cc43f1917b0d02261c138826d112e299c59b8d3707a219dc64e82bf06a2099c321cca50792132c0de803486631a0423b8c170e3e1a0420089870596225c5d78c5f28d21ea419687c31a6e257413d866b10fe24c435282a3054a1a9c17e80ef0a021d0c3218330930f1a0444b898715371b9c5d749878d02225c23b8987162e3bec60b49878ac61a044c38b0f08ee225c35b8a9b16052c3e88087490dee51ac6d391ad0ff21cac3bd84c91f824e7254dcc13182a308c6d387490dee1684be383a729ba41424c3c8971536158c4c34a9b8fc645ec54d4987ab62225c23b8d2b1df6526c68b4897912e261a580c2bf2eae1d547bb49878f7e11dc4c3872522f62c3c5d58731184a38fc58086770ffa50ac652903fa22a4eba580c98708ee1c945878bab184a09c41368b0129161f0c33489571be2249c4e2868f1f231124bcf4e3f9a020f545b34c258e4a305eabd89f2975711dc4c387252af6407c4f94b0f88ee261c3928b2913e62c3c3bf8baa961f1c943e18957124e1a3c2258c62930f11dc4c38b0f0ac61c945d586690efe1f0c4ab895d124e203c347844b282a51b46b24b0f8e4a11dcabd89f328e21ea43e18957124e1a3c225856328fd261e23b8b0f130d2eae392948b0eea1ea48464b0f92de17c419695b1161e1824392917b13e6522c5b3866907a232946604b0f8e4a45ec3a7cd9d0b6a3582196c7490659121e3a784872a75261e3fc87250e5625bc2f88987285651ac8bd89f3188a0f5c5b3498792de17c439284770f7e45ec4f98b0f254e261a587cb0f184a369c598c3a7307d11de23b8b310dc61b9c2978baa96632cc460b852f13f611dc138826d0d6e335462f8b37175e34eca3487a907aa27fc5519042982f1adc5988477162e305c60a89f3166e2c0c2fc897b1a45305e5988477162e1adc77d8c5f166e210481f85f922f6348c69b95771c7d2cc623b8b3104da09c460b8a671545305e60b8b3108ee1adc62f8b3720861ea48c5908507a219a464e8ca50e622f2260bc52f28d12cc62b1852f182a11dc35b8b0398be2cdc5d78d3b208630743d483d713fd2a6e60b83d7166111de23b88978dc61b9c44b4477953611dc1388f9113f609b45518725208627cc631844b0d1e24ac4ae87c3247a1ea45814c63968e0f54670447795363e44392901f13e6181463190e721ca1ea423b93a69f232a6c3fb872b1f2250fc8af8a910be21c944f98b01291645e43e14b018f5256c43688b00a2f3255c3348927194a1a3c22588029f231cac5488a9b2086407c99a4a9b953614bc73f4a9b8ac61c94a3a852f0f521f0c4ab89270d1e51dc4f9844b291619a454d873117925054652c351057e4c1ca328df9006207025a0cb4107a2329254dc7fb220220045878351074e019412b85c9153660fc1f591791f2151fe5a383d7185551de3d487fb0be21fbc39885631666310c11d8af0a8eb1c9487389f328e21cc45e48b0b07a20e9c6289473adaa60fc1a8917ea8e32c2c1eb8beea8df1bdc556546db0623ed2a35c6f7281145c625b82a90e312e263748b888abf112c2af4e8d8a8645c4746541d8f3a22fc460941d12714e9e3928bdea66b1c944f952c78cee29fa898c60513e5432e392844b0ed53fa6be3981a912f1b545f38f2d251a50247f490ca8ed71e7444b877f0efa1daa13ec27d22614a7e39580dd062a4f1a61bcd250e5230da579c7250e3e4a7a3e0c44b0f812bc657986010c062bc2634c27318d1109eaf48426a52f150c9634a1580362852558c72d15614a3637b93a6a0b319f494b40778f3201da688d4d31a213eee06890589f0f1bcc7c34f7ba51a3dea716ca051c59241e2fc89069e230f447884f59895a3d6250ac0d11f751cfe5028a1487ff512c1ff46298e7e18a420b4ab181c24cd238dc0cf0e350d661ac8ab0900b080c40254698e4a1c7c69d546584ce4ca4266546187420f9c1cb545b96be23a465b54559b1a2da460f8cc2a82b5054a29c7a918d54eceb78864095370e9c54d433b857e1b041e397310a220cea740c731057e4b946fc8e0300b927ce35b93b28c673a0431989f29bfb1fe46fe49878b6a261c3d48c7ca8a30c9c3b1544f891216cc73754498f3a512449c544b810a02242f5543b914a150c53f532f84964cbc9594f65a8763072134ca4f1ec9058e0b182688e9719c439687190e965d72a24c7d718691f063ce8fcb12ae1f043be95bc9f9723d47e549f393e6147aa20d3572a924f14a2054438c2e006c0a2967ea883541c1c7543d87422a6a144c28900b950ee3948721189150de2fe933088d711ac22c8a58a86b0fa4a4c506392ba203c4ab88ed20c550be13d8d60a85b1f645c749b3898e20bc30582671cc2145c06f89b2a8532ebc0948bcaa83f06640ca821902c950763be94c4a82f131c417850b1cc1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21e63f887010f9d051630b814510f25ff2568c14508d25ff254dcda30bf6359a536c72f08fe13142234a698f3e180453441858a9a0612533cd3d0896359a51acc11230e308250ace2f1d4e3ee47ec80c91fb526ce980882f03425ec42b6822316b526be3979301098e1d0a4d2cd191a1120de0b0883715920a2c897499dadda2f524c7cc3b0bf630aa4c3ce0326e9260e39593c6839f362c0e78b668d4f416415c8a168ca71c7c30086a68c63058424488372a3615241ef94a90b01185600397aa8277185c09d95a520f255f422b87950a8e18522dbc09f28850c663989385257109562db8161106e12241ef912f0632546c835828b0c62194c071807504a924f69c291ac9263606c38c87532d9524063008cd8912f28d453648758e3e34ca436d5a5027611a499746298a4a18a23eec6771c0656fa314c5230c511f6e0d883c88e874de4389462989161cbc0e887bf1c1d176631487950bb1122e0e8848b0ff24ce430c84268917122c0e887bf0d0234445eb448b89161fe40e886810d82109a245c1d10e86122c3e0c7fb084d122e2b187430fba2bcc8bd85990f8207445a48adb074e579c6058ac10cee422c24584ad0fb51f763e38957124e1d0c3e081d128d21dd4347866908921f6a1ffc60d2cce0ffa3edc73104e209b409c83a7049257a421395e7131e422c3f5806f06aa11fc0fc82eb26165b4c9b447c18d0207443a1874f82720e9c124842725261fac7c2474383a21a04360449f8da6127c36546c182720e9c124961d26a64a4a353c9af0f8104ae0d8812b03f111fe241847e8d0f27141c6433b86762222314c4c72c25176630c84c7105e533c0da8f370bb1185639894652cfe0b9c38c87150a225b2a2add573146d11b64af892112ba203c4ab88ed25b244fa198c74f1a6d075639392cc83a31a044808e7f03aa2404198868103a218541a88b01203e1a1c1f282a9307e0b1c35386c10f521f0c3a18957124e156c314846d24191b063cf8c8516fe2c2c98a8c7717de1c7c19585f920fd1a9e19881d51202074430a868706a22c0480f8cf10fae1a9a343c7bf0e5e281c30584c7030a48bc79b851b0ff9185648087bf03aa0cc436086870ffa475c44b86148d83075481f89010f3e5bdc35386c10f521f0c4ab89611156231c3ed871f10da24e23edccc31c4e2602360c1d5207e5bdc35389010f3e32145bf8b0b18ee1c7c19585f926611a9e48081d518aa1ea43ed468783aa074433b8901066220bc0d093230e7a0aa436387c312ae2574455880f0d4e1b046568b8f0d0e330a360c8ab207e34145938c93272249d41dc91c30336600a353cc8518aa2dfc343c71f2b9918560ea89010f86257440789571156249c19881d10cee0684154882f0e7a40fc3a186152cea1a1c3538cad162a180c8f646a79a0a2e846488c0e8d0f321462a91eb17dd13b67f4952683a324043df833103aa1cbcad886870ffa07441a887ef030a13b4314d01f0d81074634381d5120256c43e189551142255c198903f0c520744b7b8cb90fb6462c38f87dc83a307543df89010d0e1ff419891d703a11a1e0ea89012b621f0c4ab890906621cbc3538351140a1a1c43a92dd057e4c1c9eb8dab24524dd4136827103361c5c33484b7210a2e2c38f8d65231e363243ac33103aa2404ad886a70d0e1f0c4ab89270d02407c3a183e5307e0b1c236920d0ab7156ca2446878e5e1a1ca0b46a78662075448095b10f86258446389551142255c81f81d10c521a9cb7b87db0fba1c7c8c5886da80e4c5c45e47dd97ce36ccbf88cc28fb734145d08b2719e21c7c2fc89fe8d4f1cbc4d986878f2a42549804629924e1e7c6428c831616314438f923f24ea307c2248c79127a31da0e8c1d5207e2404ad887c312c2231c4ab88ab124e0cc43cf86290e861a1c35396f728aa4e1c0e890ce8d4f1cbc4c194168d0f320c5f7938d16fd13b696e82bf08ee36ac9148717061e13b4444446d940a18442e0846d21b918a66808ba1271a303a2adc72727a51536263860b140615248ff930104461cbc3b6926f0a5911de15f8f7683ab1a040ea89011cfd104e33b872f0d0e028c2639139245e068415e8035142a285a0eac33108ee07543c087a92b621b1c585881318f231ac291908d0f8e255c47a855d02420e9cb6a946f18a22674b2941d58ac607520ebc12111cd07563e18957124e11dc19884130fc6075450284650cd21a220eac33108ee153420987e30fca1f0c4ab85250c521f744af8921121223d43cf945b074e1a9c4748cb51956075c94c853d0b4204840ea855b039e0d9c8c784491d5a09c43cb95ed14611a9e1d388f506621e7c5858b15134a2d1c9408b55069a4c7c94c853d10ea1124090866b06ce2d9c1388a31098a120c69746298f86257c49089570e761e7c30584171406028c89c945b146209b48428ad30cd24b4c3cd89b30f6e2d22209c7c312be24844ab854d08ee24043ed88f511560cc43cf86810fc21c7c2098d65254232143148d8d253221b409088e7198518a6568873b0c52028c26386a719861c641a682a9057a0ee4569819b2f612406292833088ef153423b88978efe1df43d48bef18fa2c2ca3887270bfe4b3223bc56308ed1b063a18cb913e511de19887bf0a9a1b043f2947f0fc64a9c87f8449216a1a0423b872f21c6131c517804f02a11b062a686c10e86) (q (ReplayFast.packedGroup 6 0x19f473d43138f3243da14fcb7319f62e641938c08852f4884036421196722d320abcb471856024468b400ba36210dc0448f4d0112141433891b1280210dc02b800b084220e208dd39d0ef5002e299867123621414a00800b0f22046c137849128f61e4425285052802022454182110bd21fac7038f2902ae163cb8a87bd06ca44b2108c1b9022a3ca42c78e070fe21ef208dd11f04be0a5c5418f051b4e1fac9bb91b480e71e6c859811b1505002e14f8a730a0a46c4a0085e300ae10dc2248671011a18740448733092212a425297410a5e14cc79496950d7e4f1c1898e070586289c16286fb148e0aa43fc8a8300164b1412c80730b1259ca039cb29020a15c4bc582112e2a04840398eff1c2a2ffc79a90f51c2a1e845ff85a11a7a46f41be4073853a01cc8108e5f1eea37cc78d4073853a2854274814f109e42f446e881d00e6395c72e8a45100d01ce076807289d3384c7b68f3f139e322a14fc505236250042f184e915a21db4789429da0022d8414f829d1fc92d86723829b1c752b4606e91b100ae10dc33887330e2a2834139939a90af19c498c476780be020427c91688b27164c2c78549218515ae7ac8a2c8a8f33ec5b0822f1b25124e1e995748267150c5688897006a0ffc24981330ad5128630b93252c8212842a388568ecb1d9c3b245b79b4e16dc15f80488b6f2fdc49e85b70f7219dc6f88eb31d4603222dbc6f7235a131433b8749105e37c4580808f0b6e3a725fbc6770dee369c3a486172f8e3f72528ce530ba23882328c30b13e5032637b87450f725022024c52505523b44a508053009e002c36a86f70e0230dc024860d227655dc44d896f0336534c0648d911e02194486e83b72b626052064ca512b6203245fb8bf90ca260541dc4bf9ab621e243289085069a5032064ca51019219443c4834d281a1dd2528c7af1a2a46f45fd90dd193632fc65440c9ac92255c32888ab07720eec1e78efe809330dc768800b0e021bdc36a94a1009e014c00f801b04c2012416490d117ca510c06e80e10be2133431f918d093612bc33487972a1a579ca6980c91e0228846d78d6d20b50326b7b80c9255e2fec9664a21a34635e2064d5b1273e4212005c00b00930b1476894a100a6013c043804903ee06b479440498a422942005ced12942013c029804904c20b249ce908721a240fc06680e1062e1fe4037800b031612645108e1b2d560322005d03f0fe23b44a5087eb00a6006c5f295770f5e226c0cd826105921fdc3fc804f00de08ac070804900ae0aa425a800b2ce2161c9468625073a304c328c6511989002e76894a10092015c25a903f0fd6014c00d8be52aee226c0cd826105920c5c3fb87f9009e01bc11587f1210e007c1548fbb193e534c1b392b700162fe486e4c9fa07e1fac76894a100a6006c5f2889b003e015c0248fbb096a1fc4abb87af03361fdc3fc804f00de08ac154839d0016304e86e90831826433c1db8bff1e02327c8bd928d1e0d433e3ec88b12d1a1f9a609d0eb1846433c60950dd8fb21ebc68a92af17f61f9c45883b9069a321a64fc7d9193d433e1db94e523a9327e9cf90832d1a2d249bd4bf98fb24e7c841968d1e5a319a005d087198a002c94686518ca232ec8bd8cc08ca33bec5fc400baf8261dc3d1800b193e1f144af892123aa32543284fbba35a5a7c8f24ed18dfa098404391b108b25fe429985211da20b142358f2913f23eea768c08704c21bf48d889fd2d76369431e40c99fde392c8168ed1019240da61bc6130fee3c4ca50824b1f09304e6098c36a0f306b4822c89b294140fe13082c9273a1d34395877a9fd3167ca944d9b8e3e366a7edc3730e253f067e085d89fb31cbca0b4fc7a60e1e5c1334fc18e5e4254a674fb9a4822ac49cd4f8d8ce2398ca8587390a32398226ac7a12ab50b863cf8729124e223449c942309aa0b827a5c677130d0bc6bfc82f121293cce07592ca85134f1414483a49c3b161c9af4cdd908a234c2bc84ff1c3a518a1a4c0dd0691300666e832b064e300266ecc27064a3372753c3cd14d10d26065834885db0bb41a14e4981c2474271fc445099938be1e1830f1eed389e3cf87a1176903fe07f83489af7038c8fc821b07bd324602c805f1c9d3046281850120892f662858756952f1cb464848358a2e20d2538cff309fe3fe252ac14114a9185630a858a932b26543018a9714e1058e889805304de058c51d47cfa5ea468417946f18de21f3a5b9cb73064a441a5b9cb7306522f62605c47f1af52c0e13a812d0cea1a6413782731a6635ec5818c111f7a302c0b383ed26d130467de8c111f1937fe57191129a671bccbe086fd08fe603c9824d198a1e18fa50fd3c52d820f0a339c30f29f5058e3ca86730f76287c0b1803481eb03d47aa4d118e7219c4a0b4d098e5a597266cc2a920fd3246338805c98f31cf461240a78bb2029a634d1bd25d60d5c3389254984b19c44174c218dfe0fd260fc72327b2578a60bc7d71b11304612f83a498175b8c9284bfd8cfa2ff20a4c13502912ff672493d6884b1fe4bdf946f08492eae8c2838e97175ef441b96fa96771cc4265874307fd21b6b05886c8c631b543188bd6964f2fa436d8db4962b1e7c7994b0387ce51043dc8eee96031ee46d390871c452bce3ec8bfc95c71ed43f8954f0fa205b45714ae58b9a443a571c34f1e95) (ReplayFast.packedGroup 6 0x65a2ecc4ef09c23ad41408ff48b13212cbb6458382d238e22bdc1671f6d14d624e8e3888071d640108ff3002e038c35f82f51ffa1a84280982e87c745247cd42b38aee0a06c1691c882ef05ec7db410b905a113a081d1e91f3504060e685cf10ee3e6a07ec1671e7903962e79400812f05dc79e401781ca03e407e8eb51c7200e40368819104a205c469810b1ffa03f471c80f91d6a00e40808fb702063f8c0728281056603041048207040608147fc8fef1f363cf44a981152ed2025c7fa84d11fe2005c2488ff2856720744358819104a205c42880fd1c7204047db80f91d6a040c7f180e5019a0acc78781d9257e08cc8a282cb08063f849cd82611fde0ebc9ad92151f350ace15983e288df0b3c3878fe085670a0440c8825102e220c0858ffd01fa38e40808fb701f23ad40818fe301961c3c7f082f7228a0b3c0e481cd05663e6c1d790c9037d0f8e40c882501fa38e407c8eb502063f8c7fa83e31fe6126c2488e1b1fe24ad4a1282cb059e1a048ac8fe087c70a047fb881711a6042c7fe80fd1c72016407c8eb500f604047db81031fc6032c27c976d2fa2449c2b885730d363fbc7fc92470a6a5a52190c6471ff10a060808fb702163ff421d80e502063f8c07c8eb501fa38e42cc82811e1e12641f14281903a21ac40c8825102e01646ec8ddb03b24afca2c9801046a08cc8a282d30bfa0c847f0870f21360a047fa443b8412081c1028ff91fde3cf42be939287c73fcc40e886b102e21140858ffd01fa38e402c81011f6e03e475a81031fc6039421d84f914e23fd432b83e30ae215f479e914928623e6a1f1c65727260f8c7f78f9b080649fa21dc81711a6206c03d91271e663fbc7f0843b0ae24e4c7fc8cdd02da3cf221dd76d0e1e3fd2085c0fd1c7203e475a803901ca01b42378ff30a02042c7fc81031fc60bf407e8e3900b203e475a807b02023edc07288170876248c1018f9a88df11bc7fb810b1ff2195c2bd856c821704047db820901f23ad407e8e390a06040c7f1846f1fee042c7f8805927fe206c95d84af1ff511be0818fe305fa03f471c805901f23ad401c807b02023edc07293a3102e11bc7fc85030412248a237c0e5020603f407c8eb502023edc0858ff11c7200e49d18819104a206c02c8fe308763e6c0e682031e82451404988b727fe3fd47f082cb1e1e14040298ff30e221c2445194a088772064412881702163fc40818fe305fa03f471c805901f23ad401c807b02023edc072843b224e248c7f782051e7a045404b84d11fea178cbb481c7039245141df8fe0812f025c04a82cf03924ea47f0443b81960334063850109fa3fcc7fa93ef0bc6146c861410b82063f8c17e80fd1c72016407c8eb5007201ec0808fb701ca12447f98501094a4e8c40b88d3224e248c7f78209040608147fc8f9b1e7a005e07e81010332045406380170ae216242c18475085a2b0a00bc11501fa040406580c729560e0c1c58a870876099485980170bc21dc2050c79f0e3e259a012d68d243200942ec9562804b5a34397810b059648642f880252ac6131c64b8a0319de02842374025aac628d4b4680250216131c5d391ad131e428450c8cad115a24a49c6899c974f263c9048a352d1a009408587e521420ca440ac3db102a32b254dc7f1267d28d66638c94943336742fd8d60931f32dc2fd8caa9203559c9c64025ad1a00944804947898e3ee2012d50b133a0094480c6c1243100962f880252412558c63c890102161ba4522894712b21f1c9448ada92032a6c48092190fea109a440c3271101240690c85f126a21ce4360410b82164864b46898f103f09cc360446f903e0984404436f87522862085ccc71996342c2e7890108de34544c78ba7243207243f28c570f521f0c4ab8955115622843bc8a3507b60dbc1d989812e76042cc0f4779836a0afc3bc4ccb88de263c66592189b9f3c8c7a34ba7974e486468a8ccb8e7631ee2928e0e974f332c5d3827318f52e9e66586e7174d332e18582730c5233ba237c46f131d331ea699218992f06cc2a897b088df558c2378c9699431ed4b364c9784e633bc64b8ca10bf62f52650cbbd192f325c65085fb1ac932866d08c97a4325a343f086e521420cac0528a2f0892289264acc6b0bf631f2480ccc71202332a51aca351942325a51ac5fb192911be3f8846f0be24cca237d21924b628d2050c0a108de13d253fcad314fd364e2e6911099f7081c49144df8e46137caf8907e8ef31de4a664cbf8dfa39943a591b099530d440d8915b2ddd327e6f1981099370adc1794c8b8e624b8415f879700b930de0de897488bb06f422e4c2da3221f02609c47725c20c745254c098092369a503ca071c052fe6819902d0ae640c25fbc3511eed2e661a88e2e96c315cc8e288d91206169a5a6c5e32f31047e3ca8797023d2d1e3d28c2d2a690a0eb8f8282967319d4c214b298ae2173c31c4b03a4a611ec82086a31fe12a0e0e68edc849b09340714a73a6ae0d5c6a88a83073629ccc1f4ad18e86179a541c7b915060e84a698eee95072a0c1ab8d5126ae0b1cbde8ad295071ee41ab930e94e74d5c163872d0ce25524bc4839b147609d408789fd1de6534c58145c582820c4c2e24a478fe641ca522c7232bc528568d880570e5a09bc7d49260939f525473d480782da5b1a37dc3ab1b9d1bc63d886f089d3))) (q (ReplayFast.packedGroup 6 0x1b6c672417f95c22f0c5df90a5045e2e520bad6172872610c3188bd70dae26fc5454165818a38e424e8ff303063fdc00b814102d23cf42bb85891fe210bc2598ffb000602243ac912d02ca2f0c2c794311f364524426884f113e23749b08ffd13a21dbc7f78fe312e205da0b2c0c51c7212747f981831fee05a479e857709663fec0bd8fb702ea3f8c3b781651c6e1a847fc858f1c6905d60628e3902d23cf40bd8fb71d6a03a424e81831fee05941028ff30aee3fe45388cdd0c8e05d44328323047105960628e3902f63edc0c184b3225a12747f98ff7028205a479e85771ff63ad400185050b1246c4a3d840317e236d411186db1f3607345b140c59d6a01ec00185050b123fc400b80592392039c40b881b11a6031436a84af09363fdc7f991c5085e3fe40b2817f0a6e1ddc3b48fe31ffa0bf4280916924a60804494417f80a6472440c882501ce16247f88041028200946ec8ddb099e252c04a942705960f5c340872729423f8416782a310fa25320b2c0c51d6a16247f8849b1fe610bc8e4881711a612bc7fb91c5000614140a0801702ca14dc380876917863ff42b8930282cb014c7fc91c91032209440b80e700b216247f8804100f6000c0a080251bb2376c267894b012a509c16583d70d021c9c400827728f2096c1318f9b0ffe07340ce864f170d03160968ffb1d6a472440b88d300d2000c28280890b12005c0628e1b00a6059429b84cf09ca2ce44a582cb04ee0d1413296e282cb014c00180890b123fc442b876f0ee63ff47218ff3087a25cc6ea40c59ff601a475a80030a0a16247f881410242005c6ec8ddb00a60314340868502ca252c16594a104ee3f8413282cf1fc605fc29b834509ca5b8a0bfc72b0ede1c520b2c5050112133c225853717662b7c0488b6f12e62ab421e8b93075a12d2062cffb2392206446680e71fe201042828089004a005c6ed80c5099e135c29b875910ae1bb45738bcd176a168497891d503b626f2062d42708a610b421789c71fe62f3424c8ff70b3616845e0961717b5000e00180c5029f05b47fb40c58b123fc400181691c7200f4062814f1d6a05949d187ad03e23eda0b2c14f1d6a005c00181691c7216247f88ff50862205c40e88c910d605941138219043e3fe47db8f9b29b222d40e484cf10dd05960a78eb5018a3fec01080170282000c0b485890b3212d40b280c5000605a42c48599096a141c0a78eb51c723fc40e481f11f6e0abc3848ff882cb05a4086959922da25cc1b18e1b090211045e187b502c9053e0628ffb0042000c0b485890b3212d471c8ff11fea10c47a091c901ce134440b894b284e2324165868100a6059ca508fb71fc2073416788ff1f363f8c7fe821f0622258a062c00302d238e42c48ff11fea10c424d8ff309f2031475a91c909a20a0440b85710ae623247fc84bb0a12089ca3e40c59fea126c7f984f90b123fc400b800302d238e401e80590102020c06281c903e207b47db8f9b01da4e8c1578203102e3fe44918509044e0bd407140c59fea126c7f984f90b123fc400b800302d238e401e843102ce21bc7db84cf2746205c46988c9238a494c25d8b291ff1000e7fa85891fe2005c79e8003095e126c2598ff71fe638e42bb803d0bb20a04bb68eb511b2237443790bd1042133c8a493a323c23e6c7db85cf042e0312001cf3d1fea053c7fb80530005053e2c48ff10306126471c8ff309f2053c140976d25863ad446c8e1b217a0f8c8b6414f89323fcc27c81831c723fec02d80810b123fc42b885791ff214240a781c902a259c47db41518a1200f47f9802100b6005c07682052e8646e482788170d422144491939305ea3fbc07183dd04464e047cd414f8a1212647f984f90b123fc40c18e39007a3fec2188081002e1eb440b88d311925f4435093931fde05fc7db91271fc61dbc116853680073cf42cc80030ae215d42bb8ff91fe6142424e9671032d000e79e8ff50b123fc40a8849d1fe65db446a88d9104a42f48a48f9b000607240f481ed1f6e3ad402080e928ad000e24e8ff32eda236485e91491f3616247f8817b1f6e0814720814f06d2000c19084cf09a24aac75a4321aeda236448188d5119a16247f8843123c2113c2e781d110ee169c111832082a316647fd80211e7a3fd42c48ff1002e38e425a803d0a0e17643d68817108a45247cd8197042e21c494a94db14c21fe451b853727a205423d6ce3900e2472470d916d1d6917662c48ff1007a07247a08eb503e207b47db8f9b0f5a4e8a2c4c14100aa12942548491094e3fdc71c8ff30b123cf42bb85d91fea0a04bb68eb511b2608c85e83e383da0f8a2ecce391fe63fdc79e85770bb23fec00b84370a0a11c429b800b0806086c0cb4589894e3fec01080550282005c086858909c210dc28283730a6e11c4005929f24f916260b38fb709223fcc2548e39094a3fdc7fa88a3043e22b40e481ed0b123ad47fc828112531424a1948ad843e608c75a82810ae215ccb4a8ff891473fd40a084a702ce3edc2488ff3095238e42528ff71f36228cc118eb5050207342b8857304223fe41fa936e9147005c2538ffb0042059c7db8f9b040612447f98ff509f212a471c80ed094a3fdc0e485891ff2142411380e305ea50cc46b45898ae61624a6c484b91a6211423a8011029d20b60bd8e388e13161c32045e180d2) (q (ReplayFast.packedGroup 6 0x15cc02580b3042a084c7f78f3d062a03ec4ed81151fc23f8c16780eb012607240df83af02de38e414b88171106234c922919e81d73fdc001882722ca47147f884370c7a1384992975d1c65012e7fb807b0a0a02240018017045a039c0758e391fc6030c4f286271fe210dc31e84e1264a5d74025422d8ae613fc02f91692c4245942e791c50c7a3fc20f8c07b09fe017c0018f0f002e082407481d9228208d417a88691512454c10f8f3d0af25b320edc0031e1e00fc03d84ff00be1914084820f03a6076c7fb86631f6e03a40d38fc32282219c16582f510a6069490a85cf075e0aacb678f271fc1076e0018f0f021213fc2b989150b9e18f47f8814ba38a576c9154101a68a502c247849b0f221b2a07ec5730af2025c7fb405b831238e2001c00300b63cf40ed8ff102d238e40ba81f11f6d03163c98a468007206446681011fe6076c7f880fd018a000c00b849d0a4614bc24d8e3910de3fec862803d1d6a052c216843d09063fd42688d35089d052e0808ff309363fec010805b1e7a04340a587990f262b0a0a5c1011fe6005c06280030a4621bc75a849b1ff6008440e886b1036141c02d8f3d0c8a059c7db81a71f364aa40a585871c3a472c3dc8f208297016c79e8003227a0bd4086821f2ffe0314954801701fa04047f981671f6e127471c852310de3ad4073807b00b23fe433382090ff645a416285032afe0f0c8128ffc80b7052c02d822d1c72040411cc49d1fe508b607e85e080b7000c02d865d1ff1016e02d8f9b01fa3fdc98990bd103a20b40f8c0c50006005c8e48eb50cca566483d886e80b7016c07e8ff703e23fe42ba8213045a0314438817b1c72000c12b85cf042e04047f98645002e141c15082f500a647cc84b8eb500f647240738817275a58847fa85030e0e3ff2116c0fd029604041028ff283e3052c0808ff301fa07c4102c49d032d07c632e800282eb00f49d141018202148c001410181fa3fdc0ed8ff1018a005c4378eb502ea3fd426881f11e7a05a471c8f4123920a0440b85731192059c7fc91d91f6e089c08041f182ea3fd427c8017018a21bc75a81db1fe21344020842f01fa3fdc00186450aee494c8f088d511b2173c46690bd1206113c8a485a71f36074408788771ee207120bac017018a21bc75a847301fa3fdc001864502ea3cf42bb81f114e219747db820530263e6a102d20b034d05d607e8ff703b63fc406281691c72472440b88d3238a3fe4bb4817483e3005c062886f1d6a03f47fb81db1fe2000c322857724a6236446e90bd122e20848a491c91f3638e4087947909663fe410986230b9e46c4a3981c483d308847f741db81fa3fdc06280030c8a005c2488ff300be608c75a807b03b63fd427c84a91c7247240738281102e20742b885730aee21ac7fc8f3d0a1219741138fb726de069c7cd80852686038c79182f519f63fba0edc0fd095238e421b84e101120314c118eb509223fcc02a8ff72392205c40e884510d6240c0ed855508e2271c086810f1e7a3e6c2bb914883b703f47fb80c500061914be985a31e7a15cc08681671ff251e47cd81a71f6d05dec118eb481fb172400140c581fa3fc40628eb503e23edc0f68f9b0406000c0e4864502ee38e401e819d81da45cc11a4177893a000c7f9852301fa3fc40c18ff7018a3ad40f88fb703da3e6c101804d0392000c00b80ab05d619147f180f1046a21a48b291c505e23fe207ec0c51d6a07c47db81ed1f36080c0e48003092203f40b2c4a91c7103f632280ed046a21ac8b084ef0d5e0b9c1788fe31fc229c48f140c582ee3e6c07e8fb702ca38e40628ff1000606740e6c4a51fed067604280e70392191400b91c910322074412886b046a53641038ff91fde142455489c902ff3f848a28fe282ef03f404580030c26547a07ec0c51fe2072400181e91f3603f4105865d0cc63fe47fb9313108e214cbef85cf0ba218f47fa4165818a053e2548ff0818b031407380e902ee38e2062c003018a3fdc0a78f3d030607243228e390cc63edc4ad8869103647220a7c14f018b031479e81650b0605d67cd80030c8a472440e886b034e15ea0b2c0c51e7a043422481c90006191400b821f03d23edc0b28ff302ea13447fa8a8902d238e415791c91ff2205c40e90950bc6234c43583f9046a0b1438380c12afe2c0c2b8924c82eb0104023858282cb07a47db8085018a3cf408680410392000c322801702ca133c04a882910d608d410482071ff23fbc2c385131c3a0e0c1c58f23026e580c22093fd240905960f48fb700820724001864502ca02544118829119221ac11a80c104123fe49f797d91fe9059626881751fe903162cc80c50aee15d47f98ff90006052c24e865d032d0316001859904a201040e4816511b220a406280951fe6133c2688ff50b2a173c0ba8f9b04160cba0bac1c927de07a47fc8fb7055e14d20b2c1c90006191485e886b2292256c7cd81e91f6d031621780410c8a471423a976d1ff203042808ff50cba3ff47db8fc30596473c2378fe2808f47240739278800704e40018017008e139c4374047818a38e400b814102f63edc24e8ff303063fdc0b48f3d0aee12cc7fd804700061414044858902ca14dc0ba817f1a9e06746bf86e50dbe35dca858d5e833b39dc85287d30f1e610c0ce81cd1ade08bc5a541cd8db61b7c2a3419d99ce) (ReplayFast.packedGroup 6 0x20ec05f8fb703ea023205fc0031e1e3fdc05b8f9b021248ac41f80bf044e03ea046c731039202342878f9b0112000c00b81f902a612f410e865f05723f849338fef13a2106438a924f279a34b493583f6820700fc0d18eb481fb000cb6a40b7807e3ad425b801709ce03f47fc81030bba02dc0e492ab258a38e402580ef01da3f8c7db8731250a425ca6d40b78206179400b803f1d6a03f47fc84e71fee02dc72c82172556608c7db8e39055e3fc205bc017007e3ad42738a892a8a040c00b803f1d6a03f47fc84e71fee022425b81eb2cce3edc10480b7022a38e4076804a822b0bd402280f3006a0b2c15c825b1e3e3f84158965f03e102de32380031e1e10b421b843d1fe23fcc2ac8573016d040e00b803f1d6a03f47fc84e70a0a3fdc0018f0f2ebe500c2ca84cd03d63fc47f9842d276e3eda07ec4e70bc6088c5a68031003e19f41fc80ab0e624b9484a9142807f3fdc0018f0f011600fc07e8fb701d207640c68ff902063e6c2f1863d1fe2156408a8f3d024a1914a184115aed24acca18410381fa3edc0c68ff900063c3c0ec8ff701f6089c05f883f037d02fe43480be81fb3fdc04480031e1e049c71c80e72392040c7cd81d3116e03f408a8ff08207049c71c8ff7034e3fcc8e4881d12062064466881711a612dc0818ff900063c3c2f1863d21523fc42b88559085e494ca5685a508a2140436c8b46834f12dc09381031ff238e40d38f9b0cba50c20d3c43d00063c3c0e981a6824f12740a78ff702de3cf47f9842f00063c3c2ac822b007e37646ed81070aee076c0ef92530182049a0efc559007e235446c88cd2266240c226922b0b4617f426b81df0c9d076ebbb90bf2389063625b810300063c3c7fb80e9041207643238235095221a47f89165238a08e2081ce3901ce012a080c0ef06963f8a02dc0e700b5012e0258ff480d7000c7878219043e040c7db404b8c3a3fdc0018f0f1c7200ec00b8505009601ac29b806d102e2074469884511be240cbbb8f3d020212442538ff314e23fec2b9840308f6080411286a111ae3fbc38791fa8203141400b85371fee000c7878ff110ae15648e28ff30b2a126c99281991ff61d64044801723f20bd43a68ffd0a061d0434d97c10ae22fc42d2406b8a0a000c787803b002e133c27384e309ca3ad40368047102e07240ec81d3116621147db8f9b2eee0a84a6d8f3d05ea1004bb192a91fde0ebc10a83e08097148c32285050c3a3fdc04480031e1e38e401d8017009601ac40b881d11a6211448989032eee3cf40c68ff10ab247142d185a91fe615c42ca843d09365f042e78ffb0cee0c2c9af8f9b02023e4c70182451f6d06363228ff71c7218f42e7861d0112000c787803b002e129c7fd84911fe629c42b9912b0c463ff410a92171fdd012e71c818d094e386c248834b1fe63ad402581db1f3506363228ff700063c3c01d8ff1031a15640368817103a234c48191c50b523fcc24d852f1ff646c43748bb8802305940018f0f007e011c8e48965099e205c40c881d11a644cc43582030022041691b8f9a80233f8c165802100063c3c082822d1ffa5d742488ff326c210b4008945d1c6508b600b850b0ede0c441a393b50542100432282371f6d04167f182cb00ae000c78794a104c21a5c348812300063c3c0828107149e3cf4389821f0185080e165805700063c3c01f82cf1fc2528413096d50d2e1a440919257020a293c38941a78112000c787803f2392011c2678595169a173c07e8f9a8347005c2758fb3011210dc84593c081fb000c78781d30212205c40c8851104a03f40d2417f80063c3c7cd81d31c72039c01d8059021201f400b8ff1116e3fdc28284990cc614dc7f984af085e25948e48ffb102e206446988510ffe20949b0825b01fa3ff40d1870b0eda0ebc1568e0705923f8207ec0031e1e074c00b820f041a3fe47f7850f13f2276c0bf4097899e12dc27084e7045a3fc475a88271052209403d80e922a621ac04b8f9b093a03f204bc0031e1e166408481a7100a41948a4809681fb000c78780fd0446178c20d85710afa5cbc79e40fd9fe6017c0018f0f002e3fe4538820901fa20c4b6682f51e7a087c54441e983d212c471c41e984063fcc0018f0f002e03b41288817103a234c43581e90392076475a975f30464b142f18ff11ff229c42178cdd08ea3cf42b8821f25524d7c54482bf2afd07a62828017094a3fc414b8537095e3fec7218ffd0ede10ec0f88fe3151203ac0f442978c8a195c11a82091ff1094607680031e1e00ec036420380063c3c2588e39007603b48b98ff3096238e407680031e1e00ec7cd82030396166425b8235094a01b48f48ff1102e206c83288d3108a02fc8a492531e7a089c53841bf80063c3c0e581091fee06fc915814f1c7108b60018f0f099e139ca2c8eb4817f005c544850500063c3c42a9215017e3f8c4f2830f076102fe0018f0f0212080c42a81a50b9e005c54481f11ffa03c411a822d1fee02fc24c8ff2817f080c03e805f0a0202fa116c6450c7a3fc40018f0f0212141407d922b0c8e20ec7fc88d30c7643042b88ff30a02494a0f8c311063a3f8c0758fee837f000c78780ed116e3fc431e85cf23d104562e7863c81f708ac0018599032503ae07891ee809713fc28286450112000c7878017011600fc0f88fb70cc6085c1508ff705ea)))) (q (q (ReplayFast.packedGroup 6 0x10cc27c944c808b3cf47f9803f1fea000c7878e3900760114028976c808b3cf47f985710af215dc7fc8ff7001e0a4c7db401180063c3c79e8107007e3fd47f984f9001e3edc26780111fe2134475a80451c7202b47fc821d0cba24a4021925300a3236446e90bd10422734b66404580063c3c083803f1fea13e40078fb7008a4aac8a5818903923e6c7fb820b0aee48ac425883a80233cf47f980111d6a059401f8ff5094a0acc7fb40119e7a00fc7fa8ff309f2003c7db80031e1e608c0f58f9b041600447f184a91c7200ec07781cd0aee01b442588168023608c02882ef2399003e0078209007e3fd40018f0f00223fc4021805b00be12c424c8e391fe603b4036881b0ecd017e7fb803f1fea02040088ff1001e13ec104805b011a38e40018f0f0ab210c424e88db1fe5016e007809700b638e424e84b11fe615cc7fb405b812e02d417a80031e1e00447f88043007e3fd400784fb00b601b440b80b31fe6413c2b98cdd1fee3cf4257805f00d63fec7f1802101861a82059c0031e1e005c24c850709363fdc7fd977700423cf4071806b807e3fd410f977f00d5025e05a80971c72000c78780111fe2010c01f8ff5001e13ec0368817103a234c48192531fe612647fb864726e5025e01f8ff500223fc4218800f00063c3c24e84b11fe64edc7fb405f802e0bec17b82fd1fde3f847fe8087242d016e85e881d016a000c78780111fe2010c0364011839a0044007820900063c3c323816500760672008c0031e1e07240ec8176801f00fc7fa800f09f23fcc008805989223fc2008cff900b600fc7fa800f09fa3ff47fb80031e1e004471c803b274620744358819119a030427b80170ab210c422684cf09a212e475a91e901063e6c11180e303e20724aa24011807e3fd400784f90471003e0078ffd00223fbc103805b1fee3fe401f8ff50102000c787801700be38e401d80ed2746016440c881d05f647ec412886b1fc62d6c05982231d6a3e6c17281cb116e45847f8405f801e3ff40088fef00b63fe41158003002e02fc02f809723f602dc5ad40e991a2210a05fcff900b608ac00180e901e23ad47f18083018602de1138192812f003c7fe80111fde081c02d8ff7007e3fd404080031e1e005c8b488311246233c412886501663ad40228097039202a4267849d09523fccbb08ff0812f081c01f8ff5010220c4412892310ca02cc75a9169119e03ac7f184a9012e3fc2059c20700063c3c0ec92bf01d608cc1658fe30802473a02cc0590165003e0088fef0612081c01f8ff50102000c787800f1c72016401d80ed016744949d1400f829e00447f78309040e00fc7fa8081011a38e4007805f80be08e2007c03f1fea020402d8ff700223fbc1038309011a38e400780e901e23ad47f184b31ff6025c46588d31c8608e204bc03f1fea10c40018f0f0ab2010c22684cf0695003e01f8ff50102081c184808d1c7210c40018f0f0ab2010c8b48831259220fc467914f10ca113426784d11d6a011495580f303920b2c075922b1fc6003c07b94b11fc1023602c80ed224a05d2008c05b0456000c0cc80031e1e016c7fb80111fe215647fc803f1fea005c0468ffd215e274475a808509a23aa4049c1091f3502360018f0f00223fc40218ff90452005c28489df1fc208ac01f8ff5060602344e4808501063e6c0fb8be11d6a25dc268880a811b12cc7f18fe106063fc47fd875b0472390c34e956a8023059407680031e1e00ec7fc8229002e14244ef8fe127462064412808d1d6a0764049914505963f8c008830f236e3fea046c8192266205c44180031e1e00ec11480170a12277c7f0808322c2608c4e882cb03923ff4a58800f0245016e7fc84991fe600fc7fa80031e1e129402d85710afa5db40598f3c80b700fc7fa84991fe613e402f808100063c3c00b8ff10a1212c42578e391ff603b482791b900421a8440b843b12460bd40718223044e3e6c79e81cb02a1012e37a8a9a807f00fc24c808d1d6a016c7db80031e1e07640258ff1008600fc0f484cf012e011c71c408d89ce0232059d0bf2e5d023602d8fb7007e12640f4405b80963fc401f801700b63ad428284e70cc6126429b8ff3096212bc02f8e391ff6023406e82f5017e3ff4a6e86a11c861404562904f016602da05fc0890d7d02de71c9165020245a2046c03f0a0a12647f9804b1fe202240018f0f002e12f453191f91ff229c47cd8f3d0af20424046946280b7016c2dd803e80b7000c01f804b1e1e016c7cd81d3031238e47f880430112011c4b284cf059605fa02dc07b007e000c78781731e7a041c08c8ff90426298c17a80b71fe629c42bc805b22a102de24c803e815b518c2bc808d909e2374929404b894a00fe02580ad007e125c7f8403f817e0724056843d0a1a02dc7cd808d1ff2083c0018f0f021200fc75a8ff7245620ec42881a50b9e139c26640bf807e3ad40258045002e519a056c03f1d6a012c022801728ce02347fc8ff71fe6000c78780b71f36042401f8eb50392052c0d18ff0809702347fc803f1d6a12dc71c804b01de3f8c273834a811b00fc75a84e70a1e000c78780b71f36042401f8eb51fee005c0818ff1011a02b405580f30392007c71c922b116e133441d80b30b9e48e2046c03f1d6a013c0818ff101fa000c78780b71f36042401f8eb51fee005c05481c92456) (q (ReplayFast.packedGroup 6 0x3546f88fc70c7e1e3c19f85b0823f204c22b91190c120cbc2b2854120c216b401a815b2c96115c2a0906110264464304832f006a056c2b2860f0ac61cc487685ad1e92500419982bf023e1c4c9099090823f42ac70c811e86671cc491d93cd01ea296c855432f8e6219fc15e8308864700d4508980a864359347aa43098e2a436438c403b8f7612247c386f30b0a19bc8a3802904b600ec4fe837106f6034492a91430b1d0c0e33586db03a90bf674885771dc50ab651b83c4839f1af43c382ac815b0ea43fa87d50e020c0c3fa87d50dfe0c240e782fd27b602b45ee9399125a23ec2b18322815b32c488794bd039e0c840568c7c86431fd43ea86ff1962443ca5e81cf06421fd4658910f0612073c17e93db273224b40a788fb18ea2bdc2b18c6a86472f145ea8af717790c8664080ad17b90c2619183210612073c17e87f50faa1b543e8878f0f261e4465886810cd64d542b18303307e51cc1e189af07d2017438e8689125a23ec1978d530a7607d4693432f95ee3592190c32106471fd43ea86ff1b590c862b181cf0cd61fd43e8830905fa1e8c887832106063682190c79f190a330c6b287d9069a1e32184c1cf0fea32c49ed910f18e252f40568be6839f1fd43e8879306ce073c65881411ac1073e3fa8cb127b635f43fa8cb10faa1b5417e87010dfe1f443c8878f039e0c22188c44b2a220ab2184c53b1b6636a46ce871f061224b447d82ad0a4634da184c68f0896464469b41cf8b3617ec57b88f911e623d449590d7123a36cc6d4871f0d1e1a2422587831a6e26bc033891f039d0c0e12b87f50faa4f6c88784b324950bf63fa87d10f26460217dcb4f0c06351217bc90510850bc66ef908e85df0354549883485cb60fc9ce41dd87a61c9c44681dd27a505de3fc817685bb1e7c8df42cf8c1e323c2b7410182024c143fc83f700150b3639282c9924e38c2160c30b0f850ace48096c885630b340f041638afe058a116c34f078652bcb6a8261278a06f40298e84808f534c11640398072011a07bcd5101ed00a600d8028855f1e9c7f442ad8c02157a155c6e329010a860798416852f034c94f42939be2260a105c605041508261e982088503153c79740f986d218a201bc0f9006d09a62fa928284b719ec7454251874235a200ac753002909164e18024847319e436742378fb24f2a11ac7a11f9508ce019930a846316744b5422d8c26458a10cd4d3232905362fa814c842b512c134420f8e425142106c7210ec5082e39483a284131c8c16e420784ea3bca101c67d08fd07d6300938883e319dc38241eb940a3d1a0f4c9250b9641d433384b326dd077e1d0905083b71c84a1b41d9a9a618a20e6d493039a52420e9c3512666304c0e6d2dd09e211da0dfc39f1bfd069e0cf8cb6812723d44848092834b37bc6a941a38f86255c4ae888d101e067649f818f23d5064e1be917106fd063622c8a2c8313602494d417f866e326a0bbc72b00923c5465f4175aae61fb449b4173a54a0f020b2c4c70e5e4dac305929b04ea4af421086a908ba17b20a8c3a70005053ea5e80ac82970eac2e241278ce25d02092c467188d046e23389688233495c9fa411594e6122a084c5fd08d904167d88a831fa9040e6448e4a82031cac08d975c81fb5b8478240fb858255fa079c9910fee182c50184c701e63cdc162852c81ef28dc1e140f38e6a182c26393a114721c5c0dd874d0a5903c66838da3045e2daa077c1390496184c7c2929281d7380cbab40e784de005c4fe8f43138d030e8b3826d26e103062f29070816b08c4b7340b38892311a056c27b0005025e38f809719021c7c6bc830b0e3e02cc05687e11d2625aa056c71f1ab5025e04b871f06d202b405b80b50e3e33f43d487c512c2231c38f87e3017f22f45ee40b787b24b7478040b58e3e469a056c6c10e3e02cc3d480970eb21f8455d8d5b1af22d9473f853b074e4f740568b9c8167148c6b640ad889204841b3826d04e21e643cb8a6d14b9025e38f87231881024e29e897c80db39fc3e3406b8de60cca02fc3851731016e04f82f280b30cac372871f27a621ec45f82a32f1e22f2028d4bd0005011619483d308020b2c1a18ddf09bd00feb9a8984807700ec2c28efd02c500ee00b857104be00ec34d84891aae0da4648803f010a021c041808900423b7472a900b209a411c7d880e72fa213e446c9165217a4fcc7b38387206a0834a02403f807619bc12f8a3b1aad00eea5e93bd01a6058a014c029005e3a92008c3a70021005e25491b0802300c4014802f14b9003e5de942f18d5000e008805900063c3c0228e39007600440078fb70a0e126c00b8819239201c43d68eb51c36013c8e6834b241e13ca00bc0031e1e01447fb8559008a38e401f8ff5086200ec0078fb7002e2334899844d099e134475a9545039207ac049922a80a312640084045893a00460078fb7002205bc71c80031e1e00ec02881c9008a00fc7fa8ff30866003c7db828111763ad489981eb02090146022800f1f6e004401f8ff51fe610cc0018f0f002e05bc71c817300763fdc1408eb51176608c4668ff12ec2133caa24045801e3edc00882191fe615c40228ff70ae63fe4b4a8ff3008a3fdc2b98ff9001e19747db4045801e3edc0b980119fe6003c7db8f3d008a00442bb81891fed004601f8ff51fe60044bb6803f1fea) (ReplayFast.packedGroup 6 0x4b7c8d243dd838e16543d994470b2e38fc06f949687970f043f891c6878307bc0a943ad96b20eb21d8ceb91dda1a8c77143ad8a4646ea1d1c0b1001201ec03f8df71d8a20f475f438b8b8e02b21c2d3290e620afc2ad437f86962b521b8c08100f648d475b434b8b9a02b21a3c16d222503ee1a38db5073e576457183471b6a44141a38db501f61ed41a7826d13965764029839f143e0e540868bfd006903ee1a583471b6a57640298277294203ec1328d930fd201721a5c347184236d21a3d4d306160d1c3e196fb2cc90d1e1a5834712ae22341b88be316ce3114192925e86e32584463834b068e2f8c5b38c451a6e466411785231b390d2ea6989cb069e39ec5fe9188868f29cc68043318e72399470742c994fa26320f0cb670fb219140e8830b0bfe0f441b883311ac2340456d87c72a06255c6d9978911ea268409092991b1504ee0f0813b06fe18a42458cd509160b44670413b8916078431481d100da0b2409d8c068593074430b837f03c2122c03682c913160d2c1a38c04859318a416481d086ff122c05a81e10c5207440368c03199204ec6718cd72c5616d21a3c90b21de26da0f0c06d03c20dfc61d41e183a20784314813b070a07440f08347131618a4036838b0c2e0e8c0a38d46874711a4ad2438b8336242c61a4385816a0dfc0368c3286ff07841a5c629027607421a3c1d103c218a4164c13b06f6074213ec3cd07665cec8c9894283c302d431481e10dce09f44d28ba503a218a40368c1d09160d04a22895711ea18a437380250f3a4fdc16483cd12721a14a108ba2859318a43738b8084fb1b8c37386d9004a1e74392827d05920b446a9898512ae0d1c7b78938868f0f345c142c9976209f439280250f7e1e7422582c9170a0f343f389ab11622e6c2d08d9f0766498c6b742c98fb232ca13ec2c9089609f41a342d18f4e0b442ce92f8868f0094036831b2f522dc2164c06d185609f60e8848b0681078605a81e1004a18a4036879d0d8e1f0c4ab88f504fa269460e82c90fb2540462f8d171a3a508429d8682859318a40e8848b068d09f60e8848b0e4a1dac8c5844b0745078631481d1091601b41e686c70f86255c0f082cd06fd07861e68347183902d605a81e104fa0e141a5928d059231f463592fd19090b26392848b03a201b434087a91cfe1f0c4ab838b079a0b241bfc37f18550e2e340848b1cfe07443d480250e4a01b41c5918b074730ac1a08f6e87170094392844b0ed61b8c9508810870b1c948bd437f868232aa1a5c27d0c521a04796833084fb43b40e841e183a243b405a848b19ee33842da86d90dc634049468d04816b122c3148cd503a243b40f0848b0c5207440368025069656c460e8c5f1a2e34dc2d0953512ae25544af896111422484463834711561f641e683db2e765fc41d982dd016a09f4203434b8c5201b41a58c1c86fb0d446f6434ba51a18a4a34834b0f7e122c94687fd004a1cc40e8862909160d0478a8ed52dee210462f434b891618a40e883cd068f32741a0c351182507863148d2a80db07840ec806c83c301b4314834b068e1c9c165868122f62d9c3dc8563203e194473a8cb880db0d2c1b8834b0e4e1e741be837f03c22b1c69b85fd00da0d044ab89591c5633046fe8d0107a604a42698d8a870728441e44341930a43b46be41e1869616dc036c34b0e4e1a0473f806d0892476c3e387c30b32440ca6986c680db1a0473f834b028e0dfc30b8727059607844a783410b32200492c958d17ca01b49ea819b12ae0f4c08a890919e24694676437f86fa0d2c3938d9d0b6e36843718bd5064e43b46ba87a717bd0df6393917a86f7051c2e184a086e337d40e8434b87060dfc165834b07a6420c80f8ced19c233dc83e861d0c3e0f2c678434b85960dec0e8837106fa30241a5438389160b2c34097bd29424d5c165837b29a642d21bfc2cb0d020dfc1c1834f07365efc88d438386fe0b2c1bd901f0f7e0d1c1bf837b07a60e141c187fd069e0c2c39387750cd249546788ce122fa36ec66a4385a9a62c7a1c1c37f06f60c2c3e38957124e0f4c5d0938d251a34021bdc30b06f50dfe16581d106fe30241b8437f89160d2c314837d07a633dc2458cd50dc616d4670437d8dc60dee012872713e50dc624580250e4e18a41b8917b1e5627ca1b8c72707a645ec3408cf319b6333c49a85b48697122c012872705962f9c373862913e60f4c8368cf50b6a33421a3c1c903a20c2c1eb872705961a044f980250ac60f5c39381d1061627cc2ff85f9004a45ec79c83470f861e8c73a86ac868f17fc012872712ae258449388c70d1219a41a581dd163a0d1c67941dd83ba46621a5c0250d4a2f3c1a3d57728750d161a281d10e4a0c2c1a3834b07ae44c21a5c34516be1c940e885fd203e19421a3c34515fe074418587250c0a194448c85b51bea2c621a2cc4117ba365c67e8b65045e0c948cc962724bd0cde1f68e828667142c38940f58e6e0cf407a8a84865f2f5c9cb40858a820214bcf411f80660cba042c54120c243b44098df508ae1cc42b191190c1e18242b2832f010a0ccc08f9799066e3d2485d43378b5a150451f8191092e50e43a1433382b6541c01a8a4f1f8e0cfa08fc5410b5a553404291190c121cc422b8813215652fc1848595090a0ae43ab8712810b4464304860f1bea047c042808901a2))) (q (ReplayFast.packedGroup 6 0x230c20383d9073e0d3c7d1839307224aa41169506817b02e41ea8ad5000201ec03f80bd17ce0c9416b889310c241d44cd40bd95aa1ed405c83d500f601fc1cf834f2692553c4eb8ac50daa02f4393866b2c1e1a2205ec07b00fe270419282d7111e224443e88c305465e3c20340b98002268a050c0b915aa00041bf807d010201ec05e8a9d1346292455585f907aa028453d918f1222218c0f281210756031487b40a195aa02f455587f30002268c1bf8a4907aa02e454e85f900fa020403d8085151a14fc2eb8907122208ac43181e50242028205ec00113460dfc05e83d5149102f605c8ad506fe01f4040807b153a292411789070a7a14fc53d8a8d0f66052a05ccad500020dfc03c80b9134628cc52483d5023a2aac96b822f017a218450988c50f6a0e7c20483d9045a530208ecad50fe6181c0a940bd93a60dfc52483690002268c1ea80b914662b5496b822f10c2231495881d3159d02e600089a315aa02f405c860915561fcc0a940b9817a02e41e68ad500fa01ec5558a7b0fe6181c2c88603023a22bc43081e304560eac0f4411d95aa02e403e898120ea284a05ec0b9079a2b5403e807b00fe17fc96b822f25aa217c42d886111ee45bc46283b90f1602ec53d8a1311c2274c3f892b1159d02ee6fa8a1281730dfc52440b18f3e538a050c60f0b8209aca5398230c7a199c952811680ab18341a781b5264209c465482bb15a60c8cb0993f10509000656a837f075a4414000400d86a23c92000c00129a628cc4f68a49210601f450983db076a22ac45f96c913a5002619289d2800304741e08137022e01ec040807f1d8644140008edf24622aa2000c081026e01ec1e080b11dd602840009105022e071c747800d1dce37246e58009017a02e405d80550ae229245198a652b1a10641ed83cd02aa4a8c91240b1823a000488283c1026e045c0e3800d010201ec7ab8edf030202c42dc858e816315c4040807b022e071c747807f1d8602c48698e44816302c405e808100f61a6c36283051d6d06061e0807b010204dc88281170002071c747800d1dce2a342ba85cd1dc902861e0808100f604dcb089105159e09cc0068ee71b96000402a85af149228cc54e8ab9004a0f3420b80a0823b000488283c1026e0034398807b010201fc761811701be0fe408e936d038e3a3c77381810a2a1c34770879b0af21ecc5464181822e071c040807b1dce1c4c02a85bd215504de006910500020f0403d813701c2037c288850d07f606bc0c0936d292e1304388879b07ba1ed43d881ab158904de09b81af80f60f0403f800d1d8e3a546e09105000201545558a4914662a741ee83cd0be6105c1399611157202845674137801a00041e0807b0e1e04dc3d987b50f622b14be081aba0ce01541d84137a20a000409b92f503024db4a4b9202830344141e0807d00f63a645248a3307b6284c1cf8e96826f1c3c1e080791e3e04dc30c94950302035c0fe4181a92a3c7c1e08079042e06ac9f39488826f00348828001078201ecb658595026e071c1ee8a8d00aa0bf45558a530832246c3254137801a00041e0807d00f63a84a7e8055951a2aac30f8a9c801b00041e090b1001a037c111821d044e045c70b86390b72489a006c001220a0f0468c90b1022e0fe49b693fd005e1e6c31f800580f6020407085170a2619dc56292ad05223ada000c77900021cec1e08005035e1f3c040807b00fe131c51794d31d863b7cbe3939d09525aac75b8ecd053237ea002c60d00f207f408b84c307c500063069333078200040fd811709924842000c081001a0f0403d80011d564a541798137000900063069333045606cc1e0800d00020bca006d431000900062a4860d03fe020403d85e71dae06046fd808100f63aac03c807f1d860af4398800101ae007c33e910d167500062b8800d000202f403c808100f601540f880350e8610d434d8ee108fa237441093a2826f178c03d808100fe0f0476182b90c1a18d47bd400585e615243d981b3035e0f8430693330782072403c807b2d3e132c09b863708620ae45139197158638cc00285bd074504de179860d0c6a04da179c2f30ada033c09bc0cd078218347bd813704da0ffa179c3c1035e1cc43e7860d02a60f849998079085e007417987950f32179455b8713140e2b141d2807b01023b7c1b88ca10f922ffc70a8e0d0b363b92179c07907821834999842f003e1cc40d7813708620bcc4d38713057213247bd42f38e6201ec03f8677158a10cc17992ef1d823b249e186a31d6110ce33b8ac50c1a054c040807b05721c447bd85e71dd6144c770869d1dd21f2c76b44318e62020403d807f140e10c4761870d15a110c639884c90e1e4264179442f836636e420dc731036607c40d7803328322cea1f1c36521150f862a18b50878302941e087f10e6e437cbcd802500fa020403d8a9d14ca29ec8c7890d11de0f8426e844b07950f8639283cb84e62ae21e0c0a507822b3c03e808115562a7453283e125b216bc47594f114f50f061e080a50c1a471c98d96e887830f043f487f107960f8c0d781b30132027c0f887130e320af45ad83fe88332a7420bd16f21ae01f4040807f0bae28cc524878b2655100e0f8826687c70f043f88aab014a01f4040807b14ca0f842d78acf153a29ec8ba92df231d0f8603e808100f62b3c54e8a8d22ea) (q (ReplayFast.packedGroup 6 0x4deb7b81c902a1044e6c68bcb0dca04dc2aa872f02aa2d54089802502ca0f348828cb482cb36345e5832b0e3e1e7c99841559b1a2f2c195871f0f3e1a040e48603075651cc65a823718ee41d455a8d8682a30eaca3941379b1a2f2c372832b1a46112c08ec71f144901ee6788bcb064a0b2c1a18d8d023a361c1d58de11bbe01ec5aa81392dba534c9768cb518ee0f6c806407b8e4608bcc1e807a823b2f2c1d59075148e31dc3d880f5829e362a079cbcb06d203d46c7836f01e609ec6c540f586d2047407a8135874e0142097c327233a594207ac11d06d2122c6c4826f0f52542c6ab8d6b01ea32d48ab8150823b0da42458d8904e630d45e5827904f6362ca8585851a4635ac08e8d870b3e460c0648d8c823b1ea41b4848b1b122f2c13d8d8b2a1609e42c28d6b01ea32d41378275153e2a8c2978d4b2ad2363429d859d0dd2075c9ee40f584e630d4691872904de09d454f8bcb0fb20f3cb818d87154614bcab489ff1b1903ce1d4836f00a102ee6f082f081730c5404389f91de9028617494a0810341747ff829b203901fe77e84671f1101f615f8c37260d01ee45f945e80f31ccc0da921b0dfa19c4b6d80490705012e3d09248806f0f3c60f400987ae0c0a002c5f509bd0006000800512ae002416087a5158a1e9c18587c700f22a346fa8a7b0b421924555400993a600144ab800125122b140048a130f5241bc3e186e7159e2ae4946852f02362d22004c001000a255cb288a12800b0204025807d000a223442e803700f601fc0508009006e278c96b89788143262c87680b88103012c002888d006e01ec03f860f10b2020410489ec810300dc03d807f13ce58645f3404b80fa0afc1a88df9000a09c496e807904da0284b6a804b0c2e292c6548153063a06a4343404b80fa001413680a12daa01e41a88271138a4c1c96e800104e60afc398885d124e02ec01881bd00961e6c33b8ac507961b64000807904e209b44e2879b0cee2b143d286690101012e3c7837900960c2205dc0a12daa0afc1a88df904e24c1c96e873100f226ec34381c1063a06a4a1540a186a201e40a38bfd025d01f60028a33115600dc03e898101750206138800100f209b4345948b138a1a1c2248a65026a521a03bc72f09820cca025c037000201e431489931ec24b5c550400594f6012c03b890900fa02048c780a114ca2a743988037080200043df8079098e09b413891d715a65ec4980822301e61ff42a6856d1366190435f800521d21c5a079c65b260102861398077921201e403e808100ee19c4050918f01ea27644f08c2503420c5c9cd80f302ca344207ac88d006e01ec03f800987a6002416b40a1911a00dc03d807f13ba0f4c16b8325136901de55c888d006e01ec4f68a1d13a5012e02583cb111a27b401b807b00fe0f4c705404b91da047453d4037949201dc025800100f200dc245839b0a5e2e2c05c4037957200dc03bc077159d00de4e9852f009600dc05080b9800201f454e8aab12162a32050c0010a5e4a24562866f0dde56fc2dd8d1f0ea200eca6140779492000401b8077058227dc3e287c30dba2b1400086d5091601e44e08a15024a26e42ce89b480ef00043ac80370f4e1e9456280b9149201e4bde839b106e2a32025ca49009601dc55c89a10ff209cc05085330dfa3c4c13a80ab207e1b0c2ee8e9480ef00dc03b80b98002284c4e99651159d01de02580371492000403c839b069e2ae44e98acf0842058c4fb93652cc9012e01b8a490002122c1a789d300962b3c4fb95350f4e2b147578a8c80970004245830b0ff22684395837514ca50ac55585b514f500de524800100fa01ec01b8077159e1fe402589a11572122c1cd9789084a1cac08a8f1501722eac07a82e71c023a5a08ec08100f61c9498e404b92ae242445589270ff2047402593572a925ef41cd978929420b9487482e910e2531a025c00100fa02042458a95231e012a08eca33000204742458ab8823b25bc2f887f9000201f4040807f06160e6cbc4842517560f641db83bb0fc61e243c586890bae2a5203bc07701422b3a08bd21b138d028613a826f04e601e43fc873325e605dc299820727f20284062c52f0ce2049c731861a814300c40de8a792522045c1f48a8880ef255c03b80c51456000418597bd04e65e2413780a0818b00044ab807706162424455888d00fa020403d807f2f7a09ccbc4826f0142279c1e783b905be1e2c3f087290bae297c4a38a98814301e43fc8d4d0dfa043c81f8fa080ef09cc455888d146627b403e807b00fe0f3c1dc82df069a1ca4504852513e900de52480770002122c55c827313da255c4468723006e274a03bca4912ae249c050871f01720004185807900fa020403d97bd07360d3cbc4826d23a61a2456286690f721e6c05e8fab1dae07b403b40bd8f7204449c2803481731a04000807d00f601fc08a97bd07365e24a508ebd1f3e4fac0f691228143255c4468ab904e627b403d807f0e4600dc16f83cf14e626b2025c56314dd00de03d807f05b500061bf8a49014227b44e980b9064a0f5403d807f05ae224c43092d7017a2b5400083ab006e2b3c025814f158900de500852f141100061928ad5075602841bf875906860004040807b1d9600dc80940bd81720f540508ad500020dfc03c807d00f601fc3da80bd0eb20ca410483431122) (ReplayFast.packedGroup 6 0x96e53982c904da0e6cbc497bd072e096c17f8289071e108c086833524a10bfe7cc837285bf4e74211425b94e65e24bde86770f7202f478e871902ce4e749b4424f96362cba0e6c67f005e0b1c1ae8263034254b205fc1d119f9018e1b481d119fa018c1b481d1222e2d9416f80bf1882096c5ee40bf9a62181434d8369017e1a6c1b487a9016e3cb45ee94bd049e0e2413d8003045e32ec1b081cd1b2d02fe3df8dad17ae49c4a0e80be85bf0da40e8911700c61a6c3d487bf05be0bfc6d68bd70f86258446380bf816e02fa17fc2df06d207445b2911700c61a6c3d480b71e5a0c1412742df86d207445b280630d361ea462082df05fe25844638bdd23320c1611787471b2d0bfe3d48f2d0f850b7e3df8dad17ae0ca43918bde80c70da40e882ff0daa0c145b282df1cfe19dc1b491ad1b4e1d2429484c71b2e018c11789b71af25f1cb2b42df86d207445b2911705fe0c1436a82df1cfe0da46d387490da20aa41718f0119763bdc1d98859115643c46cb42df86d207445b28d310c0a445c17f83050f3a31049cf82df112a1f9c60b834506ea39fa16fc09124be0b7c19482a91b4e36b2182c36903a236a217fc7a906d207443e18961118e2574407895712120bfc88b8b651b52101c20683d91e0202dc11794af1882365c0cd830520d236b2182c72b235a0dd454884b700c6463c6ad42ff8f520da40e887c312ae22ac5ee8da906560c946d68c411b4e1b4415483b3197504d613d813485fb5f1cc0c422984522aa455f42fb9ada3562179d39f12710bc6306873b014a130c22a84f4850706c4b268dab13f20a0a174cd21295d02c695888c701610b6e3cf87270925027e04c809f2e720d5c791930726520b5e0d88372831f29140c78e7285a31ba40d14185a6460612085c10b24390b06043808924ed09a613495951a810aee309815285371f5caeb40178966005a148c7d70bf224e2146c6d5097d0a160fd93e303fd09e66df818b1b8909ae0248cbe84b710548cd928884770fdc00596ba846f512c99642358dae1b3428b93b2845b523c59e4215aa6e0852113c1bd1aa9088e014926c84130bfc7cb41e59bea04ea0ead54b0ef500ee7b287290075046e1ce811080eb00a44ab879d12721f5c03d4029861600a403a82c10f4e3604547811b03aa0d3ca6982731cf6462417d8d7917fa1c7c75689f283ab00a418582c10f4e30cc3e3811b16921e946be80750efa1dfc7c094d3073a2bd417d811103aa35e208dc30b00520b043d287a71afa19dc54780751b021e8c1a7811b0f363a8c03d8d790ac61c7ca9e8dc7186601b41e989f30bf221b45a7403b8e4634ea014cdf52df60c2c3e38599091200a42a5910a805300ec560830b0f8e122401d8599005236f201dc30b0f8e166416087a50f7e00ecb7d81e502c2192455e93b880772b6c74d803b00da07b6b1f81e283cb05841d081e506161f1c2cc82c10f4a1e8c56d8489147e546cbc585490a960f7c89793ed0516189485c41e586161f1c2cc8257074218520e9ca7d03a5023e1ab83f1051a0e6203ac52f06161f1c03a859905821e943d387a316922a3c6be8e8d0dee1d243a2808f08b501d66fa807483c7365c0ebc06d187501d618587c70b320b043d287a315b6058401d86f7091228fc12d951b004615242c091432426034456480752cfa12d4292910883a70e845c5408d873651ba000c001011907060008898835f0fb42114111835e1bcc337825b0f721cb477e91b106b227f40888366835f1bcc24891b0835729048e08b2d181d06a600c8276830309b456691ac82cb359c6d18b6b029a33120b1c27104da29720aac54b090253f20a5ccfd1f16338209fcdab251d017e1fb964d00bd04de2628f8c82270b9496d40f5829605049a040c5818a3c4a008c01b002103ce3f8955e80f7018c6c780f315ca33c40318d8f01e61ed41cf8879080201ec61a8273026e3622079cbcb18ee018c6c783ab1cee03d2031c063153e03cc3d487a5027e31dc6c5834f022630d40368d89228e1614526970a822703cc3d48c77061604fc3c080631b0e09cc0428d891a96009408985a119e21f1cbc493c912ad03ce0318d8717962a7c0798d8900da1b9c09d8c350f860d3c4ab892702aa363438f9399210a362c33487870f721e6c1368d0d1a96009408985a119e226c49ee41559b12149469180c90e4a45ec6c540f381e6363437e8273186a018c6c381270ce246c46a580251cc611243a585a11a4601243e2872916aa255c1eb823481e709cc61a8bcb0dd21c8c11d406381e6018c5e5852f1b1a1ba4678832b0cb2362438f8bde81e7018c6788bcb0a5e3634374865904e6068c61a406380c603cc63b406382aa362413a8a9f04de2a8c6a58bcb0a5e363437497890736048403181632ad208c46b54155979614bc6c686e90cb2122cbc482c10242255c49388f52322348c2b181cf1a9504de08986fb1a95044e08981551b1e04dc691872505a245ec6b5928d1b15055608981518e02557209bc1130c520c2c0ec8b55026e1d1c6c341378b421f1c4af892123e1044e2aa81131b1e04dc90681d92ad104de6c681131b1e1b8c38f81511a4604dc5aa83d513e505466c68bcb0656044c6c786e30e3e16d422586ad0ed62a0478583cd07a6362c39e8cb52eae30d209bc11303b2363a089c68102265bdc09b910516a9))))) (q (q (q (ReplayFast.packedGroup 6 0x444c79c82cd027a4fa4a508a6b07b2073477d814b0aaa0744185802912ae249c9e9868f0be20094621885901f1052e340814b03220c2c014895729a61b2458c8f39140a0b3455381cd162d06460e8813b0c5246ea0a5c1e503be1f8c340860f0b7e06440d4814b0f864cec4ab84492e4d077e3d3901f21da54f41e98c328353216476a41918b7e06a4167414b8fc61a0400e87c312ae249c15894a107ca1b2207cc5550dce1a0460a814b070608ec4068557283901a6373868106d21ea407c848b0276074430988590f86255c4b08927118e01a41bd8c150d1e06440ef844b17e6052c11dc383080d077e5fa8c01080e33820c8c3691c2a112c85340698dce1ea407c83690276074430988590f86255c49394690d1e04e434087bf0dce1ea407c8369091604ec0e8861310b21f0c4ab89270e6227ec0ef826d04e22574407887f12121724125939528223c340cd90e9047601ec0e3819100d20a9413d82490e2a1c6439e84b7231e51a40a596151ac9092634086690cee21d4344423b8366106c01a41d58e3e1ea40ea95ea83bf16fc0a341d596221b8c5c4411988b219c477e872d04de271c06b8da506120464141846a82c33bf403c823a8203185c1bb8faf112e00cc33f83a880f301e413540b5982e003461e40478e5a4c14bae81010992002c162821503a900861b4800d016a077c85183690eb2058401280211302066c9a28046804322ac45f802083bf148c01241619956180464e8629098e32ec1398fb8816b1ea437187c312c2231c1b48629001a00863f280210c022ebc8c98c9c80432ef48c98caa800f00840b0839d0b1616ec0038196804302d40108257011f0e7435896fb157a0952010c249016a05843dd830b00420d740ef955704a2023c375828b1e9209641a685bb06da164a0efc35d049202d41e182430b760f042c58243049202d40b0830b07020f2c0ef86ab0d724954849858e879705841a6850909190f061e5816106165704453967b2aa2008c1e0851306990f2e1f6922c878702d40108db12cc61ac21e0c02306db618c828435d873a02d2124d6fb016b008405a8257048f07441ac40b5804202d40e88377010a091c62d85630689091e2b18062816b00840e88d970456008405a81d11ab61ea42b040b583a23202010c7bf04960924a6980b5004208f63978c7a816b02d467e40218492534c12580b521da091c11e822b06da31943d483c106ba23044ac80210f850f061e983cd18820d046518cb686db0924a69824b016a08ac74f895f12c22484463835d07a60f3462083411b2e5a4c64c435d881210341ec80b71e020d745b9402180421b543ee8bf0869b166451f84892705053e1b4814f1b690bfe59892da85bb0f4caf78c3f0e8e4aba06cc2791b99015630681b5264233fc71680d9056e015431682412cd23c8a150c1a100f5094e0d882bf0806099c38b805b0cee5eda0a3c1472c82371c2504175836a183415f8779078e05d438d8a3683fb1cdc84b41c58b42158c6ad417f84e606146d7817f016106161a88ad7030a18640528253038a0fa450b41c58c32029412993cf078506161d381c482ff0bfc8d480a50c32341c39d8ad70272534c9a981fd190e08f40cd88a9198a383c0bf852c8163341c5f48ad716d60f5405891d70542131c662913905ba03c43fe8185235a360c6da87ab1cf6321cb5e834d06d90b761508cc51a0e0f5439d8ad71596487c40a8e7b190d02c66838b6b07aa2fa43cf8ad700f64bac2fc80b10c2221646db871f05ba39e44a283d92c2a4b7439e89cf2d7902c65b5807b0bf24bac68383d517d203c405885251b6d07160b28ad70d4e058a0b2cad704e20f040b2913904da3efa0b2c3771ace01ec29e8b6b0f422b5c1e08cc5033e0e9c291801102c6090c1398a85038a11546d78db71f4e1c7c0b28f110ab249cc2dd8fac87834a441f5821704e60e9c0899368877740f481c85d11f4d0ee66be8bc1174a29a45d843b787e6030207bc2c501ed0ed640091f71526127a1d8c34f2f7a0e6c8fb9554875b0e8419b842285871cb433882c28753098418443a3a8a61f0a1cfc60b00f50e6680f818e870f2fac5828e7118b10e0e192832b18310dfe5f381a316f50dd66958baf1ce230721b8c71f1a250dbe3d48c5486bb012496d435980c6320211bc62f037208da10acefd0ce21cb4b6d8ad30fd646c43fc852f277e08540de8a112de24cf47b5864085fb1cb484e82fc8667193453c43238dfe1cb434c4317857e1cc41e18f771b560c749e642c386120464161939a83df0cf4bc18a73057e222496d8fe703de0d44a1a43058ce21cb4920975d06120634c1c92da85ff08ac4cb42c9946e07aa129c23f2a2d061e1ce947283070e9ca3940c58ff203120b6c39b2f125ef438e82c902da19dc1b9810d1ea505b6008871d0592096c1f683ef1e521c7412d826d02da5b041f782c92f7a00d4353834f030e0e6c5398e0107da09cc572978900ba2ea45eb870321d24e7470d817b020a37d4a1e8183042241420b6c71d04b60b2413697bd006a05b41f786a7073629cc700827315ca0d3c49e888b1d0a0c6449895551a1e281c87486b30616094c082927116d105b61f7871d05921a9cbde826d069e061c1f6827315ca0e6cbc49243070e059c0b4816d0a8a10e421f8443150a12d438c8d0f1752147c7148b492d8d) (q (ReplayFast.packedGroup 6 0x1bf47318160811b04940d14027802a2f74013808d04e609bc3388bd514aa14bc5f38ba116fe2ef43d4837f0daa1b7462384bf17c6112408c8d5715d62e745e2408d80de09cc13a826f1dfa2f54043c0111a9a3e02037c01517b9009e00a8bdd004e5e2409085630052255c47a839d04e609bc0888c4d00da2efc01281a480db14bc7c04027974200545ee8bd50a5e09cc013811b17c5009e3d2830b06fd00862f88f190049005603680150042009c3ca85450a861cc403740278042009cabe81d080df0c2408f80871a1901a69b392c6804f37d4010c06d011a04ec0e894931daa008404681d100da04eca4980151a7602340e8806d09160d040108015011a122c0138c5300d22e42013c71f004202340e8806d091600541658c5f0f521f0c4ab895512c2249c45588a1118e0d0464e91d304f9008604681d100da122c1a0808d03a201b409d848b022a008430080bd21960f341b7806f0f85008608a808d03a201b409d94931daa02342458ce1079a1f6439281d100da04eca49879d0746255c4ac8939004e01ec63580211ac9045604681d100da04eca49848b0d0204546708c4f194e07545c14115811a0744036813b022a01bc3e187a918a101be09c82bb049601bc045860108961c94b474115811a02f60e8806d0276524c76a408d861600a44ab892711ea02f40e9808d00da1cc44c6811503be02f4014895712120c2c00a9469193a07641ab930703361adc7368b3702ea094caee807a822b077c05e802912ae0c2c00a8115059a32720efc0bd0052255c47a89270616077c0f089b1039d0786036873103be0784046898d017a00a44ab88f5002a01b43ce83a12f12534c5c5812102da37bc59541e18be24b3c01241df8fb202340148957002a1e74a3481d9079a24e4a69904283b3023405e830b002a1a046828cd50ca6001c9dd41d39d26073a05ec0151a2e534c046801506e200a44ab892712b20c2c036879d0d6e1a248e9866903a609c413680bd004e2c5449c807b1aa618145a18281131229fa05ec01500da09b4138834f03a602341b8830b0052255c49386890cd2474c4018b412f122b043dc8e670e62096c05e8b0d07de1c4c03d8e030a6235146758d5283a70c2c046801506e200a44ab89270d1219a48e9806d04e209b407d87b924663292046c02912b20c2c3ce808d0d6e534c0e981d90e4a14bc0128c63129907660e980151a2d074ea69830b0052255c493808d002a477c0148cd5166e074c2978d2a83a7257c49091f4811b074c3fc806d067a100439b802912ae249c18594612f120e6c04697ed072e5d8c0f981fd02da354c8e981e11955074e3fc806d067a1cdc014895711ea249c185978907360234bf68121072e5d8c2f881f31bde05b40e991d31af9075e17882bd192e00d200ac52500da18a400a814b8e76263473d949520b21a9c06f8e44802b01b4138806d0c520d3c39d898d04da1a0473381050a460052082c34f0f7219dc3cd826d02520ddcbc4839b215a4164353824305ca5e4200ac629069e1ee433b879b00da1cec3df8e0f002a4b7413383b7260d0056036873b0f7e383c314834f131a1ee433b879b04da04a400a802912ba203c185839d154e2b348c4831920b21a9c9178ef10e7a0b9c065815d1af6555420e82ab020a2da2094c0a3161903e615e8808812717cc2d08092812b006c11b851a80db03e404a806d0e5627bc245802912ae249c18586812f125ef41cd92f31baa04842f88749188a2e2c8e98c33273e08c41bb8c2a81f303e40368095091600a44ab892706160da434087bf2f7a0e6cbdf827729424e64001802b04ca082480587030f72158c094873d076a549c8038f81063504a6014895d101e0aaa07cc06d012a122c4f4978902420e6c18594d315f6158c6138603171608c461740ed8bce01ea036c06d012a122c34097bd00ca09dc1f783ed0056147a04ac0ed00da03e4a69809481f303b403686450c5204a2076c1d701f2052c3df879d15e603b4322813b0052255c4af8961162a24844638c0f183a0ddc012893903be1c74707934e81db03b461d81d90251075e0eb80ed0c8a01b457f81d701da1914340834503a200a44b088c712be24840368c0f03bf19143df837506ee30ac0eece9b23e1075ea698e11027506a6014927a825346ec076c1d7012b07440a5809506ee16fc0768efb0052255c493830b0f3a1a3c224933b052201ea076c09506ee1a040768725049d03b63ce814b03a20c2c014895912ae249c04a83770d1e04a459b409583a2077404a8aef0352148c814409583ba1a04031814b15fe07440148961118e257443f8957111a249c185872715d6508cb64938d23320c94b6c8a1d0d6e1a2417082d9054600f407680950cda0c04415828683bb07440148961118e255c18580f903be07940ee823b285a0c3211dc603177907960e881e50c0630aa0f2c0f915e600a44ab814b0d021e7449c8523273d077e6708603181e06a6014895701f238ac6494191982a01d2094c44902524d2c03d40f9832207440148961118e03e40a58681140a0e746fa9113307e3ce467093e925b607341ec8c230ca22bc4b648c42832303e40c881a90496534c3148c8c835301b4615419190da079207cc14b0d0203e4a69813b0c520034309885900f606a460a85f513e503e6502868103a20c2c014839d12ae) (ReplayFast.packedGroup 6 0x25603d800b002a001c020832d187a009c6378dad197634c46bc8e7f13ee49c42fb92ff07a22d9461680fd0b3e365a020c0950082002c00a80070192047c05380a31e02026400a8c6f0e620b2c33b869b0e26165436686d50f86258446389551142255c45580151b5a32ec67e827d1901029e33b97c7051e1d544d340a3801600540038f010cee549c04cc73d01310256003800b0f7e091c023caaf0a465792020cac10cee010402380f90342182c7a280a303ae00d404a84128083002c00380151e02010439e87490133009c00a8dad197633f473f9271079a0d4a020c00b002a001c56087310cee009c78f89a70e260aa415c97c70996132405387910f461edc02086cd013214bc05f8063026635b45598cba817f00546404099800e002c0538791002a0d6433b87310e26132426589a705723c7c56087bf0131010600a8f010f7e1b5437b87c312c2231c02080998c1a3c543fe82411066038c04c8ef8814f19dc00389a72f8e1b2c24d86d28083005403180bf164222f463f4007869e01040058007020a029c60a810b022a0d0c00a829f023504a600a8d311882460c6d64127802a0d14698411b802a534c1ce834516da2d5c6f08d1b27ca349208ac10b0016010408280a7182a001c185801514e65ef461e82770056534c2b18f8f15f235b4a80410b8082029c7c0800b014e00540208105182a19dc3dc802912ae1e741a1829f29a62db4962810b1d462cfc49c8f031b85042e00a8b6d16a60642053c1050082001c005852f0f7219dc3cd91ad096e14e40148957121200540858ea300f63614053410b805200546b680fd0dee46b433b87b90f3617946d38b011c4652bc8aa983e820b001c33b87b90f3614e401489571212002c00a837702161d248d6852f253612dc01281048217148c0058015008200a44ae880f061619dc013810b105e1cf4040410b86ee00943978041000e19dc3dc879b0a7200a44ab8909001600543df807b0ee228842e985d5096e066c97b95491c1e061a082c0a700f502066208a451b590106040852301022b0439886770f721e6c08280410b32045429892b91cf60e74701823902ba1acc897410580162b0433b87b90f3600546e381051a910106398811525721d4c33b87b90f36041449882b9018a0204560800b21d201043098a1b048207fc0fd836520ed010633b87b90f361cc4082893105c6002c874811525721d4c15c8ac11b8e3034138826d018a020416580070236154c216943d002a30f41858b212a020e7429885c920763b646bd8fd10082135c085411b8062176a08ac26d159903163cd932904ce0454b654081800e00a40058015010203146b6810501f9045613382bf2aa5041633b87b90f361544560826d04e23a1207ec95f124200545108d972e9634c2062cac10cee1ee46e3879a814f28842e94081800e002c56087310cee1ee43cd85390052257c4908957121200543df826d1b8e041409480251ada01ec51085d3096e46b47078d9719fa5c845b240478cee0b0406680dd0572261a003c00b000d005e82884ab1c35002e005872d0f7e09cca8596f5145a046c0238017010204643fe861b0fdd02061378efd04ea1cb40c68fbe802f1cb40c68a2d04e6542c02382c30cee0c241628efd04ea09bc08d803500223bf4396818d04de08b452e83650b92005c7e7851e808f09d477e872d031a09bc01a8a3104e61bcc733811b05fa108402386bb014e479c92087550ea6542c6d292c50cee2c34b7a800b018a03f45a48011006a009c1a18a5d07ee0d94b8a817102f2295c79a808081fb3bf4396818d006a181c11b853101c503160dc85dd01c61fbc29887bf00221ff2053d2570e1e06f44248235044d011e139950b04ea3bf4396818d04de00d46d28a3102360bf47338a2d08921bccb7a800b2eba1b3424b80111dfa108413a8a3104de09cc01383431c360d940b090d1053a38547068b9d1e69002e3968efd0cee1bbcac28da70e9246b4b6d8261086e00d4005950b023603245878046801719dc39686ef2db63bf4ac291ad086e369c13080350e924b0415c80fd0a0a138431e8215001502366228e7d16cd01be1ce8de0807f1b043a7402780de19c477e8175022a02340138be702ee1bf43fc8533018a14847038a371c4a038a013c08d033a2dfc3d4817500de0454013879d007e311c3e1895712ba2564476880f024e0ddc5de8351014d049e5bd8723175e08347da873d260a12dc26d917515d60b4c08b9428814f242477e86451f1a029c25b84c100f6463c0cd8527055900fe0ce8b7f0f5201bc77e80270c8a1124231869508ce2ebc0128bbd0b4200fc3e28bc520c628547c1408d833a2dfc3d4817516f601bc01386451742049c5f3837f0dba02346238be3004a2ef422482fd0b42161401f8bc4824f2e840ba8b7b00de19c43968efd022a009c3ce80792632049c73192c515d611245de8baf045e064c04885a101b106760ba8b7b00de19c43968efd022a1e74185802914e6255c4ae8ba1111a203c0ce8be700f24c6437e8e63258a2bac2248baf08be064a0bac27300dd045e6d28efd022d05864e388e7037a06dc99e411580de045413a826f13aa04ee4e28b5c822b00545ee8b8f04e604541e78b7a822b09cca1680270c8a00945de8b7b0b4202cc391872917ce39945d740b3aa0202cc4d540bd8ce2))) (q (ReplayFast.packedGroup 6 0xd3c185879d0686005c80f81ab2af601d44a68b0d0fb237846f48dc306f234cc34a92fb04660cca00bc02d00160104139803a801700b40058041004e004c185802b002a049c138873112fe1efc3fe87ef04da001c38180650c120e74b7d9189025a2a9c17d81f11c3e302c14497b7002d01966fa861a801700ac01680070f7e1c0c00a80130052255c185879d001602340328343053e2db46f4893880cb001c0098065140a00b4398807c811b0194502802d0082004c003871d182a01f6b9c82bf07e213a402e4065801600ac01680070f7e1c0c00a8041002600a44ab830b0f3a2c8461e89390e3a30544c680c3011e0e742e491a720a1002e015802d000e1efc381804100260c2c00a8b3f132a333400580c316e60d94674402b802a0104009802912b21e7453997bd187a01f438e873115f209dc4a6802b16ae01941f783ed0a3d01f600a801314e630f4bde802d008200a44ac879d131a01f460a88011e722be4a508373129a0c245e48b5680fb004c5398015008200a44ab816d011a4d3459f807c811b0054014895716ae01f600a879d16ca23a465d402d802600a44ab80150f3a1cac0468273005a29cc0b692f316ca266465d402d8a5e0104046801304e209cc395802912ae24241858007002a2d5c016807b073a37d4b7d9189025a186c51086391a7e415455d84b70eca3f6a016c08d04da004c1a78271005a272c03e402d80260e74046802d252e229471e402d811a004c889826d069e09c4139872b000e009c00a87bf012a00b4018867d2bc2153c2658975074a0bec15c82e301320e3c87995210bdd02660b48806812b004c889826d04e209cc0038015012a3d4c0868abb00690256009800711ca39ea046c52f00820234093809500250236395801314e64bcc2f8808d012b3bf4049c26f010e2a9a046c041002600a44ab80150f3a2be461e82f2810f00c41038f38808314940204081af121fe479840418026001c0a585230e5e26341bb80130052255c484895906161e74012804100f61f5c04086711f1a28ec25b8087011a39f42308268811b30ec1578c32810f2d7c1578b4e810300543ce8dad188239f45b2404186ee0094009802912be24840038fd91a221e5404a92d303c5008607080f68027004c13980072b62009c020802119062c2c62a8bef0dc24a2419281a312ae2584642888d118e14bc292925f070d0086020801304e6001cad88027004214bc0d580631a0231141688db280c71b8413d919d2511008600982730082407c00394bd04de09d43388efd2b62009c3df80210276018c370827b251225744af887f12420a8c0d593190a4a1bf45058ddd1d76462c0ab940f05aa560c0ee8c3a80c7407c00380271a022d9c6228d9d15b63652020c01304ea1cb402080111d0d0106009826f04ea09cc77e8087002609bc13a82730ce21cb477e8007004e1e740108011074e00d410389fd1816014409b803b00f6088c3eb895712b2010413d8b0b18fa60f45f74041811a36ca009c007004e00546408da9026a018a005cb3f141e2d4a003c00b000e0104040852f00260d44049824706c232ba049c00b0082020400983510f32184c05a862b289e071c0b580ee8027002c00a8007010214bc0208013182a19dc04980a70f6e122431585b31c0a025c60b8d4901321b5497f95270ea61d5431986131b222fdc50294a104823e12053c0810082004c0538092816b01040098081014f172410c40938016001c02080810a5e3e041234081802601040058015000e19dc04087b7251a305404b86d50126049c5ab80a706a21e6c2a48182814f005461e8af925fd024e0058041007e024a04cd1f712761ad204bc4890cee4e9468f85df137e5c2a049c081000e002c00a90ed004a0104009928d182a02d40498e7f25fd024e00a963c8103004c02080070016009c00a808103c635e42cf8128810300545878c0900c60d1462d40138082002c00a8007004e1efc1bb80930a460bec74f895712ba2424407809700261cf48d68080812f009425b84c700f6288469f40938a46010400583770126025600a81ec8127024c39780410f6e002c00a8007091224cc39e928d004e3a7c4ae880f010339fc0404093812a002c04983eb05fd024e049800b000e01045fb8095048e186483c4095812619dc1608a16812719dc16080cd01ba0b144c34041800e19dc56080412eae1d5404982bf08ca2fda049c0412eae1d5415f867704ce2b0400392dd06a22fdc138826d070a190a020c00b002a001c0138041012a0ddc9038025012e026465d8c811b2e356cb2885a112ae257c490864b121223d42d084cf002a1874591807b0c42024ca41929916ca010c0cf88e2814719dc276409980160054020832d1b59025e0058015000e010404a8377240e1efc17d8e9f12be248404b80250c96365a04bc00b002a001c020832d012a0ddc90387bf05f63a7c4ae880f004e28846d686e9012e062204ac00b002a001c020832d0e62009c04a8bc9013231bc0518dad13ee255c1368731179200546d6861d0f3a32ecabc927104e223a41ff8b6481470054005800718de00546bc8d972af2036a04cc731008202545e4800b002a001c042802518c218746408d970f5207148664095801600540038041065a19dc08f80a7012a549c39e8d1f0daa009c6d68c811a6259444ae880f1f69) (q (ReplayFast.packedGroup 6 0x22020bfd5a7067505e63ec90d4829f05fc0bc803f0bf2053a0bfc03f0c0601920bcc0750bfe00fa02ac05525b905961af87da80ab05940ba8a0506a205e402a831729a605e615f835102ca05d439b817902fe45fc8c4417f84da09c41a883c9140a30da0bccb99064105d619e87f902ea0ae40bc817f04364b9a0bfc175057205e4121842882f329f479441758a4a0cf429987f90e6e109c7aa4171836601ea0a7c97b00f5001e003814e82db001c16e416b800e36ba0b2c00702fd058600381848163001c058415d800e05920abc007186103c600380f08297001c6da413b800e2d8209bc007164d04d60038a668267001c634412f800e2c4a094c00719bd049e0038afc824b001c592411f800e343a08dc007187d04660038bfa822f001c8de4115800e1f32086c007243d042e00392ae8213001cb5e4105800e350a080c00715ad03f600385a481f3001c6b940f7800e340a077c00718b9036e0038c1a81af001c66940c9800e34e205fc0071a5102f60038ae8816f001c59a40b5800e2f4a059c00717d102ae0038c28814f001c61c4095800e341a047c0071b6d02360038d3c80fb001c6624077800e360a03ac0071b4501be0038c8680cb001c6b34063800e2fb2020c007171900fe0038b6a8077001c5d64039800e2de2016c007173d00ae0038b7c8053001c5844027800e2eea010c0071689005e0038d62802b001c6254013877e548a007d66700f500362a1807a80170d5c3cd4007801e09cc0138015000e36a494489551142003465d800b001e534c640827b218e01441d380b6801f0084014800d002a003c61e80130016001c0138da91b5a320465d872b07120f3c67e92890ff2588c4ab928b002d00860108029801e00546204021804e0c9c0078013000e009c00a8da900c63202007c013001a002c00380271dfa19c401081771f7212dc014861906ee4a7414689471b76088c03d8957121209bc52180d7083e07e40cd918f001e30ac6b2812f18d500a60058f730056001c014822312ba203c0068027005a0f3c01c820f193900e60058021001a0f3c0bb8cc2805b002c01081771892002c0108d090f7e001c01482230802072460e8c3b13d63a6c084402b80160084684802502ee001c014822312ba203c4ab888d00260034013802b031e2bcc01d8c66805700a4005802102ee001c00995b100760034968918a8053002c01081771a12003400380270dc21ba45ba8bd1024a2edc65e8d5d1b321ca42fe87d9079e02ca010c029001600843098007002602f4338872d1dfa00343df827504de04647de80cd01ba02ac0158a430062302c84b828480570d94a0840298a46008600587bf06621efc009800b017a1ff4003872d2b6200347b981191e2a009462396f70076420c8c54017802a1e7485182f2801b002c0068efd0ce2005c3098d0904ea09bc010813700ee14ac06b8dcf18e500860108531002d0086006800b04e63bf403c801704ea184c39680ab2dde271c90d8305058a147c84b9516802f00343df800b04e63bf403c8671002e36ec03b852705921ff200bc00b001a09cc77e8079004201ec00b872d0b32040401485a10ce23bf400380270f7e3a6c6ce8b491b420c9c51d8063211900a63df800b001a09cc77e8079000e008403d80170e5a16640808bb70446257440780271d3635941078d168043003400582731f82045a00bc007001600341398efd00f206a44ab88f5004e1f5c00b899f1ee600946b08c2b1aca1b8419380630f4a4b8c1e98c6b14e6338200bc12100420034003800b04e63bf403c81a912ae23d400b84b7260a2ac45ec4021805600a4b6a94af08220082014c029001500ae005802b005306c4005800d04e63bf403c80271ee6271c09b80288057003400582731dfa01e401381f90c32185c014cc2b1a2e460c6b240178242173c3df800b001a09cc77e80790ce21cb400394830892311c11189571212463c0cd80170ffa36ec01081f7009e02ac06580cf06a25b54a578e61267a0de471f402186a25b541ce96fc802f57a4005400d8016005c010800d007e0d0a006c00d002e00fc005400d802a008400387bf17ae088c4ae887f0e06005c009800b075e07240139177053e0d446f6800d1fda200479c82a700524b6c5fb90051b560c7417a825d056a4e2c44383731036013c8e48ece80533ce4a5090e900ae3b3c8118039099e1344b6790268043005c009800b00421cac006804925b62fdc6d5831d0a4a4f32010c00b147a01247f392db07d23ca200bc0130016005c0f78340802f0afc398800b0392001c01387bf17ae1c0c4c6822312ba21fc00b95730052016c1a8930700420b5c7404029857e0b2c18f833505d60a8c1538c8b081e35c4805401780260d040054013a9a6002e0058efd04ea09bc0158aa304e600a40208017005a001c009872d0ce228ec1448065061606ac8d794b6805301040038013005a002c396867104e609bc144802b00ca00a44ae880f12ae22341858399004d010600b802d001609cc00380130e5a19c4020826f1dfa0a240158065068609d4551802912b21e744a08b33129a06ac037406594e60e6cbc487fb1f7a0fb45d5402b800e004c016800b0e5a19c41448efd04de09cc0158a732f123ef406680e12dc60eb2015c02d001609cc02092c51dfa004c3388a3b04de09d4396802912b2) (ReplayFast.packedGroup 6 0x2cc037805b874e001a004c009011e002401481150686018c3d0807903ca016a03cc14b01661b7c6f4870302660df48fe806e80c7015c032405b822a052c059814f024e1b7c998402986a200a43378e0929ea067401083510e5a09d4163926080731e8403240298012046c02b87af06a21edc33b94f50f3606743eb8021055260fc1d38115002a053c093907e80430d4403c4009a51a005400481df0fae19c439580570a4a4c642248065007e064c046400980ae14bc010816b02960054014896f073e1f5c004402982d6052c059809501e2403a010c14b02d6053c96280631e7238cc0108085007e005404681350d250086962812700720084539805b08960e9c769800700510216085816b0cd61ebca954063826e05aa02dc0db07ae02da010c02107ae02aa014c0630051015e03f81410a8216b40428a3f1bea022419f80570dee016a044c48900ae1bdc6fa85df140a052402d4039811200e2042c0570a5e16b488180f502d6052c3358377010a042c2a085631f221a3449788c70166005404a80f12331015e0a0805681130f5c05e4009829e02cc00a8009007d01e66fc97d70791015e02b85ad261a068c3eb80f50a8259040a79311089246cc0428377024a158c09380790202016a03cc16b065e052a02dc5ad262211a46fa854109123f7c51f40578b5a4c340d180f50a824c4423491b30b5637d424a87032a2a39bc3db909f02b6077407093fb05dd00ce0488343022a370c734402f803e00cc392802f02d500ce30c808c803f17c40d28617012a007c3eb87ed0016019405980150f4200b4249401f8fda002c00f802da9a6042200fc02d034a1f5c30b85f1003e0194086937c803f186404685f1005a184c0d287d70c2e09cc3d7894d11ee1fb4005816b003e01d4a69806501361bdc04b8076805f1ca41398014805b1fb4005807d079a025200fc14b005a007c059402d829600b4059812f0296045c2f88303011a02c400a402d81661b6c392812f0cd6045c2f892cc803f1b6c30c861700fa023408b80651d4e025200ec0050e5a002eaf4808900660254044800f011e0ca4005801d00ca17d43d087d709bd003e009800f00f2001200ec07f0009006619488c7112a0352002c01900161f5c00280bf00b657a4044816b0e4e1e7c04a83d32bde02ca00cc02f003e006400e8005017e016caf4801302d602243f6872b0192050c0278ef9018e226c02b96d503c2066c016818b0add00b6393879f020a00b414d40c980261fb40638013000a1cac3f6802f003e006400e80bf00b657a4044816b0e4e1e7c0278ef921da045411580c9005b04541e9812901ae03dc016844b0dca0472064c7d70fce231c2068094805f02fc0098a050192002c01782768193004c00287ed018e1f5caf4872b022a02fc02d808902d61c9c3cf94a125b60f64b03809480670f4c04a402f805e00cc33f80ca817f57a4002823c80b7009400980bf048a016a002d5e9000a1cbc04680c90bee1f5c059808902d61e7c009816d01290016b22808f0112597404a832907a6002c3eb816b0f3e038c002806481c7004c43640d5a6b224fa068c5f52111032e01a82c7249e1c6428881e68193184c00980c783660d4482283c8814b079c9ef405b836600340a286170366016c1318e891a8d0226009801481070ca41e483c505520f64ad0400b8366002a007ca3d1319002e0d2800b0112031c06880d301aa45dc0f9965d14ed002e0d287ef0016020c131805b001e1e640d483c5079200d418a8bc6801f069402d826300f6197c00740838372071c0f9400b834a020c00581c703e6075428b93e081070b141e483c70f2e60ea005c1a500b6098c005800f913a04ac01a400b834a002c0f9821d2401002e04181a500b6098c05280cb1136296450880352c9a499400781a90e22002c9d940a581c612f410d975300f5020e11f824c80b706ac0e281d480270294a498c2d0c2645dc06481ad03624b7400983bd0e62016c1f88083111203fc7c2837300ba1ee48d480c480b71cc48bb937f229a016a064c0a504960322075c13502d50326052861303f60d448ad40a5a61207bc05281ad03660afc33b873101d64ca438c957303ce110ca988340814b0154139816b014a0234392814b0202023c5eb80c9128a249c9cc40c9857e0594398875d041a1cf418f805b80b626ea052c2bf0e62029430c8dbb0a3a288c3fe913702fd00ee06480d7065600ea0f9c1b3034a075a0f8c10f2fad07be50283510a32149c0f581ef01c6277c1878a2283df06b46fc89f91c2d07b60d0815281df06ac0ea406380c6024407741e5802a1c8c04741e3801a068c2b441e180ea187c03b40bf8be617dc05f41df8dfa19c40ce800b1dfa1cccb6d869908b2284410381b5141a0f240ef964d1b56017c11481d300f61c3c77b41df8a661484156400b8f76002a0c9c7a1032507762e7863e8387173c0e141d98b9e0fe203dc5e900f5075e2f5807a83ab17b403d41d38bde01ea0e8c4c700f5071e264807a837706ec03d41c5899601ea0dec4c300f506e6316807a836f178c03d41b5837a01ea0d9c1b500f506ae2a7807a8353154403d41a58c1a01ea0d1c60900f50686303807a833b152403d41918e4a0c4204fc3cd1109020e041809e831f0f348c940eb958203aa0c4c6710645061e0668296830b1e7c6cd41838dbe)))) (q (q (ReplayFast.packedGroup 6 0x4441378a730e5a19c4bae82891f7a0c5416f402780120e6c00580070eb2009c89a802f022209bc53990992dbe5d72017c00b000e0024bde80650f4202cc00a801729424d5c016c1170055009e00497bd073602cc03287a1000e002c00a8327002e406c80c8de1083a009ca509357005700dc03e402780120e6c003800b2f121d64088826f14e6495c0d78a9680234404a8583a700223e044e3818d0fd211e47be401981ba43f200bc009004a46440a780090f820092005c0b30016002400380172f125ef4139826d024205ac3728065020202340c8853b24d201da00bc06504e605ac00386e5001602348ef892d11f6002400b8049026a18043ec90b707a200fc6168075013601dc478875909b212dc49389450eba1cf40378731014652f4389814b0e061e5c3c7827b181a400a00bc00b011a001c139816b0dca0124300844b23be249c4a2807d0ec628a418f808b1111004e3008951129a24ac47b81ce801700e400580090092058403e803f00ca045c1e88017002600240b0810102ba0e7c0e88018802f00240b0807d001600fc1e88117020205740a78049096e148c03a896721ae005c1cf8019874e058c82f80ee802f0404032800902c201f4024814d2e92048403b83a702c612041b384551a5d002e40f8008800f02cc047800b009e005c00c806f00121fe400b912102ea440400384871f39006600b8019000e01ba00cc0090ff2005c89084870dee05d439f903f1b4d005e00b8025001205d4bc48101010e00640ab8bc329a63d3c108816b2f7e020429983d707ce0cdc08b84870059006600b80092f120484080802502ea00ac6a980a7016a03e400c853b02d65efc04080270ab900ae032801700125e24090810102ea0054059807700322bdc0b597bf0102009e47c83ef12564e340a583b1090e0ce404c4019801205d40808092802f002400885bb002e1bf4c1b80e6802f00240ba91010b76004479c80170f321e4c3cb8363232e396c00485211e52061c7ce4017801205d48808367027a436ca5082650a6614847ce82930b76090c0af820520d5002e1d380098016023c0328017007e002404a4013833e0342004c7a1002e053c005804907aa009c015801300120d0c08a8019016639e405d83651ba100661ec80b3295e4b6c163800b002604541a1835107aa1e8400b814f009201dc00a80190ce200bc0a58a1f00760e749af806f0f7a09ec0b98dd71e763fac2ba806680773784022402f8016004c00a92db295e04543d0802e803300541a8816b0dca137c00c87832b2d00be154806b2a1606d4840808c80570f5402481171cda22fc01580b3073a1e8400b814f009200bc0a586df29c100be1a78017029e1ee4088805902d500ae08488bd0165009e00b814f0092009c3d083d5022e39b445f8e93021222f420480410056072c0bc402782420f543d08017029e002c009800906a22814b6a8343022a0e741be802f0fae1e1400f8dd7004e02cc00a806f0106006413d935f037623f40a58dd30aea0dac8b58de52c9a4d74701975d1e9603aa017c4df0029009e3eb8dd71bce02cc00a806f010609ec9af81b70296374c33b836b1bca53547354017a9a6005c00e807c802f02540378047005e00941e683af0212002c09c93950336260445588bf080e00ec3008017031e009a017c3af07ee0424005802f0092013409c8049009609cc3d7404b879a1f640bc959f22b9011e1d783f70212002c024804b008e013608a8343193d012e01291a90016045403280b30bea027c9c7814b055219dc150401f822e00a403b400b8016006c03e8065003e012a007c00f0295012e292808c803f002c02a800b0036045c024844b012a0f3426a804b125622c4007814b1b4e0aa40c083b300dd003e20280b28017002c3a38025012a002c00f8049002a019405987a1064a003c8d68da703a20aa43eb907e801f02cc00a8025012a002c00f8735029639940b58303201e045c00780f0805b0c0c0a5401f824e046430c804c8017002c09380b30092023404a801500ca00fc048801f00524b1403b852f00ea03c42cd9199117e0364784401f811a01943d08095064a045c734400b8166023400a80650c02002c0b580950092007c0268117005a0b6a005c1010e66002a026c00f000a1fa4789404980d201243948014801705dc0058207005e01e2024c04d0119002e338800b00925aec98c975d0a22039203cc171026101a6026808d0e4a0156139816a809b1494026400980260022026c04d011d013e297808e809b1c7c0b582730eb20792019d2c5006500d610f8217032d00c67a88d7c80370154009c01300f20d5c983801b021e014c01a401b8036222415f80792afe5ce41ab8731131a00c41bc8e4927be111473d4031a22601e200dc0790026006c0189112806b0d5c98382bf2afe54bc398898d06e6100c02e80c100d100c61ab9307057e55fc398898d021e2ff4026803506e6073402e87b90189006e03c8357260e0afcabf8731131a004c027801b006206d404280a9019e0292042c731131a01e4b9c82bf013a3c8c260850b0e2d013e15f8013009e073482c9286809f0d5cb9c8379018a013c1b9407980f24b74b268013057e1cc44c680851eaa013c82c8a1108ee0c748ee8716810b0afc5cc4079a5ba5934a09888880c700fc1ea809480530074014800914e6) (q (ReplayFast.packedGroup 6 0x120441c4027800a16f40059031001a43846d88fc90c8e31f200fc01f0009008600280dd01c200340ee800b002e40cc00e801f87ee5b541a8933d220a07c200ec34b0009002e002834b0015005eac98c7c802b2b94002400b800a39dc002800b069e0f643da839307224f141fa81591b261fa420e95d9027a493a008cc210009002e00896ab00160054002815104e61bfc73b8343297a386a00ac005002203d470a800b02a25aac0068bff04e64c9c37f80150b9a0d0c70694bd0b36000c5bb9050802b00143d886f10fd215aa005c00500223c04b55800d00161b5437c87011e0e00547068057004a014413d879f18a2315464280170fb20f3438f9330802b0014008800b0df23c1c38096ab001a2ffc07a85cd1c2a166ca5e800304f6005480a801798aa0cac6424015800a004478396ab297a000c13d89f10b9a0bb41a197b702c6080c030400b800a0044b0b8e0d001a2ffc00580f50b9a38542cd905080170014008800b1cee3c1a008c0050b9a0014b6a805307b24b6c13094af021e281400889fd0dfe19d4ad787d480230f64c1f92da801b00143f9800d07b2171c49286ff002252bc96d96d5021e014c05087ef2ffe12cc01a4011800a249436a8011223a52f437f85c72ac2003400a96ab1e0e3c04001827b002e3bfc62a8c85271a249c4a29068802f00140088015001a447478396ab297a000c13d89f1124a1bfc780866b24ba38343f985c70fa21e4c36a907b06ce04840618e150a7607d462f400d800a24942598005002e005449286ff01e6004452387b1297a1e3c006800302060bb4bdb82e50e29003600280f3124a1bfc00b801d003e1f5c25b8a470f264d5436a87b10b9603d4008925d1c4e009c0108611175219840cb800d0fbe0ee44b6853f121e175c575819f171d008600287f302a600143f98015148e005c01480f317ce03d449286ff1c4e007c3eb879326aa009c9748939117e49740f4822b16f6102c5d0401f800a291c92e87910b9600443f981a103d2007c400941f00a6528496d92950cba01ea00fc0050fe607b200ec005002e005449286ff01e6291c3c993550f621e4407a925d0fe6007400f81e90052008432e80ec8043009c0104029800a1e4c9aa87df15b22a943f740278bea17e456f40218fae2f9c5ee818517c5007e00280f3148e1ec43c785cb002249743f6866129de037c730401d800a005c00a89250dfe03cc0088a470f6252f43c985cb24ba1fcc001902f02060d24176811329de1fbc1b392950caa59dc0d04017800a004400a83f7148e1e4c49286ff21f2014c3f980170fde02847bb82f526aa49740f4817b0b9600341d78dab01e61ec4914805f297a191424d84a70a4621cc32e80030036007c010801d1ca1008601e8071102e220c4698021202e3b6c17c9008804300f40138213004213fc6089048804f3d8c8e28f5e8043070413f8eca803f393481e8f5d1da633e4820401b80065b1c00d8f951c99006e00d8299003b394c09d8e4e8037404409d9016802f0014008801507ee43e40968dab2c9a291c3c99355124a172c0d08021096602e200ac38b0009004e09d9032802341d4002400f978a187c5ea400dadaa05a40b3935f05d1002e78086db2d55002607a8004800f069c5834005800a01fc0034005804e0014009801d00ea001401f800900c6053c0b58027011a1c94003805700ee1e7c00580150036045c03e896721ae5d240d1800d001e170c2b3400f802e009c046816b0e4a001401f801d00ea053c00480630f3e002c00a801b022e01f4003805700ee259c86b9749001a112422b846901e24574084895112560404963800e80170014004801d01e200fc013808d000e0b2c04880110fae002c50582791b7e37140be81e280230b2c0028009007e018c0a7816b004e0234392879f12da23c4008820a803b14bc00280270027004c00e8014802700141658012800b001401380070202007a009c013004f0ddc003401f8b86051a00ec0170012006c004812f023e053c003801d1bea042200ec009022e05ac3cf810d211d005e0048094802700240b5879f007e00cc0464011807e00540468091001202540b5879f089214bc078800b1cd20c94059400b800e1f5c0d1800d015e09e42b340098ac6001e004800b00da02cc00380130dbe052c00486e502d6542c046800b002a0c9c3ac801100fa0074962803f01220e9c2158eca802302cc00380130dbe052c00486e502d61d6403287a100160054193801700920ebc3ec83cf127225143b0802f0021004e00980650f4202cc0058015002e001c01385710052007c0154027802601943d080b30016005400b80070eb2002403b8f810a7601d4522859b128a23d42ae812111ce00b2009c013016601943d080070016005419381010012009c01b950b0de631b404683a72bce01b46f5803f00ea0f5c0ed4037802601bc059805b0011009e009806f0166002c00a800702d6009c0c1814a804f002c00a8037003a00fc1eb816b0e7a02cc00383270cee00e49ba8027011a1e0c3af40399662002201bc00b00ca1e840598007002a0c9c00b8049022e01f41e7867719b2009e0b5873d002e01249ba8135216d004e03287a10016005400480492f125ef409080270e7a00bc0b594a104ee4d5c132811700fa0f3c9ba8013011900be39e800907365e2400580070eb2) (ReplayFast.packedGroup 5 0x2b401080070d360a54001800b001a007cbe0800f027e144c3209671206e40bc91182011f920c1c34f84fd2056000481a84a31c95003e002869b0042008c00f97c1015a001c005800f26be523c7d2902f206617440e981d70f2244a2007c0210046007c003869b052a000c00580290d3e003c8188f5b0aea40ca007c005000e0a5400183072f8202b40068dab07fa123c91182010442086c21f81d30776003c82a904b1fa6128c27e800114a1003e007801680533da482b857520a5007e00280ad000e1a6c14a800300160034ba6948f027e007a010c0050d3600842e68005000e55845ec4021800a00842e68005000e1a6c14a800300160034056813f206e5d3434f849b20690086003869b052a000c0068021004635d4014802b0d3e00b424d9054805b191c24d90508057414c3239056805300140568007001600ac81b80291fad00ae00280ad000e1a6c14a80030d3e126c003800b206a3f54014c21b07f9008e2e6800480430014003869b052a000c005800d283635d4ba685cd000a000c05680610c8e0ff410d8fcd0d463f5a00fc00300c2506c2ba93aa800f001400f834b001a0fdc8828db10b9a03740698007062a0d4499e802129de5b5409e81b5063a008c25987d480471fa49274021800a0d2c1fb96d5027a06d41a887b3033a0e3200fc0050016003400e801f1b623f2401092db2daa098415b85cd1cee436c818932700450086002800b003a003400f8db11f92001c06e80d301e6173473b903100461ecc4d4819d00421fac864819920be07547bf81bd1585008e00380dd0016003400c90330c8e35d42ba85731eb640b49af97cd2f82074a010c0050966585a00fc005000e034c005800d02724d540d287990f261e5c1aa801f20660064b0b85bd0042128c25691970046111c0b7943103f10086002800d003226a43f8800b0b7a40c4b0b81391e2e07240ca8587205a129c7bf902b099e22e40749760803f00149aa87970f261e6400381a500161874076807b00e640ac73b800b02723c5c02181c9003e4d7cbe08f5b020e048c899902d108e518a00fc005001604e478b81c90ae216f4818855911720bdc07e4007800a038406e80d3001600340ee8021004e007c819802b005a003c3d989a90b7a1fac014802d01ba007c015800b01c200340ee9033004e00740108db103863f240038fa4805b009c0284007800a002c006800f0b7a40c432380068057038406e80cd295e5b540f581f0803f007400f40279cee0012007c00f04f600c2010c005004243843d980dd01c200340ee80d3001626a42de87eb003e40cc0139105005304e49aa83130f2e0d542c681d91136))) (q (ReplayFast.packedGroup 4 0xe541c8822500060c748d5983f00b9000e0028001037e263400a924f1baa3c7c00192f4802f0044000400f800a0004b0b86f92df5001e0028001069e4d54002800f000200241398e272226007400b81bf17ce00541a7800b1b261fa44bf8163000e2f7438f8021003e2e82010cbfd2859007e7bc915c801f00140008c21000a009c0008015037e0d0c00b8be700120d3c3da800d2bb2436c1fa85cd2df6097c003839502ce3f447e2800f06522bb200ec0170002003401285ff0bfa5e741bb8adc802f00345ea400f99c233b42cd8b96800f2e841178aea80030004003801d157a0ff41fb82212daa0d446fc8263025a000e002983f13fa0622000c00501e600140138001000635f400780070016005c00e80f50b9a40c4a7d859b201a33841958d5c802f00140138001001e001c1a5800d1b32002c679832b29f64032001c00f000e009c14a8003000a434cb0b90e1001653ec2598102801f009c5f18001800a001c34d82950006002c00090e12c2e434c00790fb266e005a007c005000216e487087b3000e0554007948f157a0ff41fb92ed21560884131805314e9003e002869b0002003cb0b8007052a000c005801789365d32007c00521a6001c5ec4001800a1a6c003800b0042008c056956100021d5c6d585170a2a2fe2000c0050046) (q (ReplayFast.packedGroup 3 0x6fc1a787b5001600346c987e90b9a5764029812d000609b44bf9347150e001c4a493bd206240b481580190025001e00280010f6a0d3c001826d1b26003caec812d0fd206fc00a897f150e014c9a385cd0012001c0068395072208940b496950ce6006a001c0050002005caec8053001200340038015001647dc0018d9719ee0acc61d4009800a007400780090016000c0138d7d12921734818859b1ac1000e0028001069e1ed41ca8003068e587a001c00500020d3c3da8391072a0894008801501f6364c8d5835b0fd257640298002803b00140008015037e0d3c3da869b002e364c3f495d9131a014c09683730512) (ReplayFast.packedGroup 0 0xa0eac0028e77000a00240078001002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39973 : (runProg 6 (evenMask 217) (s39973,get4 s39973 0) p39973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6523 := (m.poolC false [23, 46] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h82 h84 h90 h94 h100 h104 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39973 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3318,Z7603,(R u1 Z4 1)⟩,⟨Z705,Z4343,Z705,Z705⟩,⟨Z1606,Z5237,Z1606,Z1606⟩,⟨(R u62 Z2365 62),Z6735,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3515,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z938,Z4594,Z938,Z938⟩,⟨(R u100 Z1793 100),(R (R Z5498 u63 63) u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2560,Z6900,Z2560,Z2560⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z3727,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1143 7),Z4952,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R (R Z5646 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u100 Z2709 100),Z7064,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u76 Z586 76),Z4066,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1378,(R Z5104 u84 84),Z1378,Z1378⟩,⟨Z2226,(R (R Z5815 u63 63) u127 127),Z2226,Z2226⟩,⟨(R u57 Z2940 57),Z7274,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3359,Z7704,(R u65 Z24 65)⟩,⟨(R u71 Z745 71),Z4388,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1652,Z5270,Z1652,Z1652⟩,⟨Z2403,(R Z6769 u28 28),Z2403,Z2403⟩⟩,⟨⟨Z291,Z3572,Z291,Z291⟩,⟨(R (R Z991 u18 18) u28 28),Z4651,(R (R Z991 u18 18) u28 28),(R (R Z991 u18 18) u28 28)⟩,⟨(R u100 Z1853 100),Z5544,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2623,Z6929,Z2623,Z2623⟩⟩,⟨⟨Z440,Z3762,Z440,Z440⟩,⟨Z1184,Z4985,Z1184,Z1184⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5726,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u62 Z2786 62),Z7185,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z615,(R (R Z4118 u63 63) u127 127),Z615,Z615⟩,⟨(R u76 Z1426 76),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2254,(R (R Z5851 u63 63) u127 127),Z2254,Z2254⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7341,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3417,(R Z7747 u28 28),(R u1 Z42 1)⟩,⟨Z788,Z4459,Z788,Z788⟩,⟨(R u65 Z1701 65),(R (R Z5302 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2452 u127 127),Z6823,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),Z3616,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1060,Z4704,Z1060,Z1060⟩,⟨(R u117 Z1900 117),(R (R Z5580 u63 63) u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2656,Z6975,Z2656,Z2656⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z3824,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R Z1229 u84 84),Z5016,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2112 121),Z5758,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2848 u53 53),Z7229,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z647,(R Z4167 u84 84),Z647,Z647⟩,⟨Z1490,(R Z5159 u84 84),Z1490,Z1490⟩,⟨(R u76 Z2281 76),Z6055,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z3092 u64 64),Z7420,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3456,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u82 (R u65 Z843 65) 82),Z4546,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u100 Z1749 100),Z5464,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u104 Z2495 104),Z6868,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R u71 Z332 71),Z3663,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1102 u18 18),(R Z4912 u84 84),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u104 Z1951 104),(R (R Z5616 u63 63) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2675,Z7016,Z2675,Z2675⟩⟩,⟨⟨(R u76 Z529 76),Z3864,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5044,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2162,(R (R Z5782 u63 63) u127 127),Z2162,Z2162⟩,⟨(R (R Z2902 u40 40) u64 64),(R Z7251 u28 28),(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨Z675,Z4223,Z675,Z675⟩,⟨(R Z1577 u63 63),(R Z5185 u84 84),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2334,(R Z6495 u28 28),Z2334,Z2334⟩,⟨(R u62 Z3191 62),(R Z7568 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3326,(R Z7649 u28 28),(R u1 Z12 1)⟩,⟨(R u7 Z714 7),Z4359,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5241,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2380 126),Z6746,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3522,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z954,Z4614,Z954,Z954⟩,⟨(R u100 Z1799 100),Z5510,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2582 u18 18),Z6908,(R Z2582 u18 18),(R Z2582 u18 18)⟩⟩,⟨⟨(R u1 Z392 1),Z3735,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),Z4964,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5708,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u117 Z2755 117),Z7075,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u76 Z590 76),Z4084,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1385,(R Z5109 u84 84),Z1385,Z1385⟩,⟨Z2234,(R (R Z5827 u63 63) u127 127),Z2234,Z2234⟩,⟨(R u57 Z2946 57),Z7288,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3376,Z7728,(R u65 Z28 65)⟩,⟨(R u71 Z751 71),Z4404,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1656 u94 94),Z5275,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2427 u63 63),Z6780,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z295,Z3589,Z295,Z295⟩,⟨Z1023,(R (R Z4670 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5549,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2640,Z6939,Z2640,Z2640⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z3778,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1197,Z5002,Z1197,Z1197⟩,⟨(R u104 Z2070 104),Z5736,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u62 Z2792 62),Z7190,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z625,(R Z4132 u84 84),Z625,Z625⟩,⟨(R u90 Z1433 90),(R Z5142 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2268 u12 12) u36 36),(R (R Z5856 u63 63) u127 127),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u57 Z3022 57),(R Z7355 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3425,(R Z7753 u28 28),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u76 Z796 76),(R (R Z4467 u63 63) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1712,(R (R Z5311 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2467,Z6832,Z2467,Z2467⟩⟩,⟨⟨(R u71 Z319 71),Z3620,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1070,Z4722,Z1070,Z1070⟩,⟨(R u117 Z1911 117),Z5599,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2660,Z6981,Z2660,Z2660⟩⟩,⟨⟨(R u90 Z486 90),Z3829,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1233 u84 84),Z5022,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2121 121),Z5762,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2852 117),(R Z7238 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z652,(R Z4178 u84 84),Z652,Z652⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5167 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6077,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3114,(R Z7444 u28 28),Z3114,Z3114⟩⟩⟩,⟨⟨⟨Z141,Z3471,Z141,Z141⟩,⟨(R u65 Z851 65),Z4554,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1753 100),Z5470,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2507,Z6886,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z336 7),Z3670,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u82 Z1109 82),(R Z4919 u84 84),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1955,Z5622,Z1955,Z1955⟩,⟨Z2684,Z7025,Z2684,Z2684⟩⟩,⟨⟨(R u76 Z574 76),Z3874,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1341,(R (R Z5055 u63 63) u127 127),Z1341,Z1341⟩,⟨(R Z2185 u122 122),Z5791,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u104 Z2910 104),(R Z7256 u28 28),(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨Z679,Z4244,Z679,Z679⟩,⟨Z1581,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1581,Z1581⟩,⟨(R Z2344 u125 125),Z6527,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3201 126),Z7584,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3337,(R Z7690 u28 28),(R u1 Z16 1)⟩,⟨(R u7 Z722 7),(R (R Z4366 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1638,Z5258,Z1638,Z1638⟩,⟨(R u126 Z2388 126),(R Z6754 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z267,Z3531,Z267,Z267⟩,⟨(R Z966 u84 84),Z4624,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5519,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u82 Z2596 82),Z6914,(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨(R u65 Z421 65),Z3741,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),Z4973,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),Z5712,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2764 117),Z7105,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u76 Z594 76),Z4098,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1389,(R Z5116 u84 84),Z1389,Z1389⟩,⟨Z2238,Z5838,Z2238,Z2238⟩,⟨(R u121 Z2956 121),(R Z7297 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3384,(R Z7737 u28 28),(R u65 Z32 65)⟩,⟨Z778,(R (R Z4418 u63 63) u127 127),Z778,Z778⟩,⟨(R u1 Z1666 1),Z5283,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2432,Z6789,Z2432,Z2432⟩⟩,⟨⟨(R u7 Z302 7),Z3596,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1046 u53 53),Z4682,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5557,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2645,Z6959,Z2645,Z2645⟩⟩,⟨⟨(R u90 Z472 90),Z3789,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1206,Z5007,Z1206,Z1206⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z5742 u63 63) u127 127),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7194,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z631,(R Z4146 u84 84),Z631,Z631⟩,⟨Z1461,(R Z5148 u84 84),Z1461,Z1461⟩,⟨(R u76 Z2272 76),Z5866,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u121 Z3046 121),(R Z7360 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3441,(R Z7764 u28 28),(R u65 Z68 65)⟩,⟨Z800,Z4522,Z800,Z800⟩,⟨(R Z1736 u36 36),(R (R Z5430 u63 63) u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6844 u28 28),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z3641,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1080,(R (R Z4728 u63 63) u127 127),Z1080,Z1080⟩,⟨Z1931,Z5605,Z1931,Z1931⟩,⟨Z2664,(R Z6992 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R Z517 u12 12),Z3840,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5029,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2128 121),Z5772,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2858,Z7242,Z2858,Z2858⟩⟩,⟨⟨Z656,(R (R (R Z4186 u63 63) u84 84) u127 127),Z656,Z656⟩,⟨(R u62 Z1510 62),(R Z5175 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2310,Z6127,Z2310,Z2310⟩,⟨(R Z3120 u122 122),(R Z7449 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3501,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u90 (R u82 Z907 82) 90),Z4568,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1763,Z5478,Z1763,Z1763⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6891 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3677,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u82 Z1121 82),Z4926,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u104 Z1965 104),(R (R Z5631 u63 63) u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2694,Z7042,Z2694,Z2694⟩⟩,⟨⟨(R u76 Z578 76),Z3878,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1369,(R Z5064 u84 84),Z1369,Z1369⟩,⟨Z2189,Z5799,Z2189,Z2189⟩,⟨(R u104 Z2916 104),Z7262,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨Z689,Z4316,Z689,Z689⟩,⟨Z1590,Z5222,Z1590,Z1590⟩,⟨Z2348,Z6715,Z2348,Z2348⟩,⟨(R u126 Z3301 126),(R Z7589 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3352,(R Z7695 u28 28),(R u65 Z20 65)⟩,⟨(R u71 Z736 71),Z4380,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1642,Z5265,Z1642,Z1642⟩,⟨(R u126 Z2394 126),Z6761,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z287,Z3546,Z287,Z287⟩,⟨Z976,Z4639,Z976,Z976⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5536,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R Z2607 u122 122),Z6923,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u65 Z428 65),Z3756,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),Z4981,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z5718,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7133 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u76 Z598 76),Z4110,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1393,(R Z5121 u84 84),Z1393,Z1393⟩,⟨Z2242,Z5844,Z2242,Z2242⟩,⟨(R u121 Z2963 121),Z7305,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3390,(R Z7742 u28 28),(R u1 Z36 1)⟩,⟨(R Z783 u12 12),Z4432,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1694 65),Z5296,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2448 u127 127),(R Z6808 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u7 Z308 7),Z3611,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u117 Z1053 117),(R (R Z4691 u63 63) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1873,Z5574,Z1873,Z1873⟩,⟨Z2649,Z6968,Z2649,Z2649⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z3818,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1217,Z5012,Z1217,Z1217⟩,⟨Z2083,Z5750,Z2083,Z2083⟩,⟨(R u126 Z2815 126),Z7201,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z638,(R Z4155 u84 84),Z638,Z638⟩,⟨Z1472,(R Z5154 u84 84),Z1472,Z1472⟩,⟨(R u100 Z2276 100),Z5987,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u121 Z3059 121),Z7414,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3447,(R Z7768 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z808,Z4530,Z808,Z808⟩,⟨(R u100 Z1741 100),Z5457,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2487,Z6850,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z328 71),Z3647,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1098 u18 18),(R Z4904 u84 84),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R Z1945 u40 40),Z5610,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2668,(R Z6997 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u76 Z522 76),Z3860,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1276 121),Z5037,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,Z5777,Z2151,Z2151⟩,⟨Z2878,Z7247,Z2878,Z2878⟩⟩,⟨⟨Z663,Z4211,Z663,Z663⟩,⟨Z1553,(R Z5180 u84 84),Z1553,Z1553⟩,⟨Z2323,(R Z6409 u28 28),Z2323,Z2323⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7454,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨Z194,Z3508,Z194,Z194⟩,⟨Z917,(R (R Z4586 u63 63) u127 127),Z917,Z917⟩,⟨(R Z1789 u36 36),Z5488,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2547 121),Z6895,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z3712,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1135 7),Z4931,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z5638,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u100 Z2700 100),Z7052,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u76 Z582 76),Z4055,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1374,(R Z5071 u84 84),Z1374,Z1374⟩,⟨Z2207,(R (R Z5806 u63 63) u127 127),Z2207,Z2207⟩,⟨(R u104 Z2924 104),Z7268,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R Z701 u94 94),Z4330,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1602 u127 127),Z5229,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u62 Z2358 62),Z6720,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3305 126),(R Z7594 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3319,Z7610,(R u1 Z5 1)⟩,⟨(R u7 Z707 7),Z4344,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,Z5238,Z1614,Z1614⟩,⟨(R u62 Z2367 62),Z6737,(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3517,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z940,Z4598,Z940,Z940⟩,⟨(R u100 Z1794 100),(R (R Z5502 u63 63) u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2566,Z6902,Z2566,Z2566⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z3729,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1145 7),Z4953,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z5650,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2714 u84 84),Z7069,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u76 Z587 76),Z4068,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1379,(R Z5105 u84 84),Z1379,Z1379⟩,⟨Z2228,(R (R Z5816 u63 63) u127 127),Z2228,Z2228⟩,⟨(R u57 Z2942 57),Z7275,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3372,Z7710,(R u65 Z25 65)⟩,⟨(R u71 Z746 71),Z4392,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1653 u94 94),Z5271,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2423,Z6770,Z2423,Z2423⟩⟩,⟨⟨Z292,Z3574,Z292,Z292⟩,⟨(R (R Z992 u18 18) u28 28),Z4656,(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R u100 Z1854 100),Z5545,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2632,Z6933,Z2632,Z2632⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z3763,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1187,Z4988,Z1187,Z1187⟩,⟨(R u104 (R u100 Z2067 100) 104),(R (R Z5731 u63 63) u127 127),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u62 Z2787 62),Z7186,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z620,(R (R Z4119 u63 63) u127 127),Z620,Z620⟩,⟨Z1427,(R Z5138 u84 84),Z1427,Z1427⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R Z5852 u63 63) u127 127),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3018,(R Z7343 u28 28),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3420,(R Z7750 u28 28),(R u1 Z44 1)⟩,⟨(R u76 Z790 76),Z4462,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1703 65),Z5304,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2453 u127 127),Z6826,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u7 Z316 7),Z3617,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u117 Z1062 117),(R (R Z4706 u63 63) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1902,(R (R Z5585 u63 63) u127 127),Z1902,Z1902⟩,⟨Z2657,Z6976,Z2657,Z2657⟩⟩,⟨⟨(R u90 Z483 90),Z3825,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1230 u84 84),Z5018,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2115 121),Z5759,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2849 u53 53) u63 63),Z7231,(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨Z649,(R Z4168 u84 84),Z649,Z649⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5163 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6059,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7421,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3458,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 (R u65 Z845 65) 82),(R (R Z4550 u63 63) u127 127),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u100 Z1750 100),Z5466,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u104 Z2498 104),Z6871,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R u71 Z333 71),Z3665,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u82 Z1103 82),(R Z4913 u84 84),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u104 Z1952 104),Z5618,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2677,Z7019,Z2677,Z2677⟩⟩,⟨⟨Z535,Z3866,Z535,Z535⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5045,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2171,Z5786,Z2171,Z2171⟩,⟨(R (R Z2904 u40 40) u64 64),(R Z7253 u28 28),(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨Z676,Z4227,Z676,Z676⟩,⟨(R Z1578 u63 63),(R (R (R Z5186 u63 63) u84 84) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2336,Z6497,Z2336,Z2336⟩,⟨(R u62 Z3192 62),(R Z7578 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3328,(R Z7650 u28 28),(R u1 Z13 1)⟩,⟨(R u7 Z716 7),Z4360,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1630 u64 64),Z5244,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u126 Z2382 126),Z6748,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z247,Z3524,Z247,Z247⟩,⟨Z958,(R (R Z4618 u63 63) u127 127),Z958,Z958⟩,⟨Z1805,Z5511,Z1805,Z1805⟩,⟨(R Z2584 u18 18),Z6909,(R Z2584 u18 18),(R Z2584 u18 18)⟩⟩,⟨⟨(R u1 Z398 1),Z3737,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),(R (R Z4965 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5709,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u117 Z2757 117),Z7078,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u76 Z591 76),Z4086,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1386,(R Z5112 u84 84),Z1386,Z1386⟩,⟨Z2235,(R (R Z5831 u63 63) u127 127),Z2235,Z2235⟩,⟨(R u57 Z2947 57),Z7289,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3378,(R Z7733 u28 28),(R u65 Z29 65)⟩,⟨Z758,Z4411,Z758,Z758⟩,⟨(R Z1658 u94 94),(R (R Z5276 u63 63) u127 127),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2428,Z6782,Z2428,Z2428⟩⟩,⟨⟨Z296,Z3591,Z296,Z296⟩,⟨Z1025,(R (R Z4671 u63 63) u127 127),Z1025,Z1025⟩,⟨(R u100 Z1859 100),(R (R Z5550 u63 63) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2642,Z6940,Z2642,Z2642⟩⟩,⟨⟨(R u76 Z467 76),Z3780,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1200,Z5003,Z1200,Z1200⟩,⟨(R u104 Z2071 104),(R (R Z5737 u63 63) u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7191,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z626,(R Z4134 u84 84),Z626,Z626⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5145 u84 84),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2269,Z5860,Z2269,Z2269⟩,⟨(R u57 Z3032 57),(R Z7356 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3427,(R Z7756 u28 28),(R u65 Z65 65)⟩,⟨(R u76 Z797 76),(R (R Z4468 u63 63) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1729,(R (R Z5312 u63 63) u127 127),Z1729,Z1729⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6839 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z3632,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,Z4724,Z1076,Z1076⟩,⟨(R u117 Z1914 117),Z5601,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2661,(R Z6982 u28 28),Z2661,Z2661⟩⟩,⟨⟨Z493,Z3830,Z493,Z493⟩,⟨(R Z1234 u84 84),Z5024,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 Z2123 121),(R (R Z5767 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2854 117),Z7239,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z653,(R Z4180 u84 84),Z653,Z653⟩,⟨(R Z1499 u125 125),(R (R (R Z5171 u63 63) u84 84) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u76 Z2287 76),Z6079,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3115,(R Z7445 u28 28),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3472,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u65 Z853 65),Z4562,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1754 100),(R (R Z5472 u63 63) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2509 57),Z6888,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z337 7),Z3671,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u82 Z1114 82),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1957,Z5623,Z1957,Z1957⟩,⟨(R Z2689 u36 36),Z7026,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u76 Z575 76),Z3875,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1358,(R (R Z5056 u63 63) u127 127),Z1358,Z1358⟩,⟨(R Z2186 u122 122),(R (R Z5795 u63 63) u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2911,Z7257,Z2911,Z2911⟩⟩,⟨⟨Z680,(R (R Z4249 u63 63) u127 127),Z680,Z680⟩,⟨Z1582,Z5211,Z1582,Z1582⟩,⟨(R Z2345 u125 125),(R Z6563 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3202 126),Z7585,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3339,(R Z7691 u28 28),(R u1 Z17 1)⟩,⟨(R u7 Z723 7),(R (R Z4367 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1639,Z5261,Z1639,Z1639⟩,⟨(R u126 Z2390 126),Z6755,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z268,Z3533,Z268,Z268⟩,⟨(R Z967 u84 84),Z4626,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1846 100),(R (R Z5520 u63 63) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u82 Z2599 82),Z6916,(R u82 Z2599 82),(R u82 Z2599 82)⟩⟩,⟨⟨(R u65 Z422 65),Z3750,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),Z4977,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),Z5714,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7114,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u76 Z595 76),Z4099,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1390,(R Z5117 u84 84),Z1390,Z1390⟩,⟨Z2239,Z5840,Z2239,Z2239⟩,⟨(R u121 Z2957 121),Z7298,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3385,(R Z7738 u28 28),(R u65 Z33 65)⟩,⟨(R Z779 u12 12),(R (R Z4419 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1672 1),(R (R Z5284 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2434,Z6791,Z2434,Z2434⟩⟩,⟨⟨(R u7 Z304 7),Z3606,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1047 u53 53),Z4684,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5558 u63 63) u127 127),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2646,Z6960,Z2646,Z2646⟩⟩,⟨⟨Z473,Z3792,Z473,Z473⟩,⟨Z1207,Z5009,Z1207,Z1207⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5744,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u126 Z2809 126),Z7195,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z632,(R Z4150 u84 84),Z632,Z632⟩,⟨Z1469,(R Z5150 u84 84),Z1469,Z1469⟩,⟨(R u100 Z2273 100),(R (R Z5867 u63 63) u127 127),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u121 Z3047 121),Z7367,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3443,(R Z7765 u28 28),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u76 Z801 76),Z4523,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1738 u36 36),Z5432,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u104 Z2482 104),(R Z6845 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩⟩,⟨⟨(R u71 Z325 71),Z3642,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1090,(R (R Z4730 u63 63) u127 127),Z1090,Z1090⟩,⟨Z1934,Z5606,Z1934,Z1934⟩,⟨Z2665,(R Z6993 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R Z518 u12 12),Z3854,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5030,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2131,(R (R Z5773 u63 63) u127 127),Z2131,Z2131⟩,⟨(R u117 Z2863 117),Z7244,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z657,(R (R (R Z4187 u63 63) u84 84) u127 127),Z657,Z657⟩,⟨(R u62 Z1515 62),(R Z5176 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2316,Z6191,Z2316,Z2316⟩,⟨(R Z3121 u122 122),(R Z7450 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3503,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u90 (R u82 Z908 82) 90),Z4570,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1765,Z5479,Z1765,Z1765⟩,⟨(R u121 Z2541 121),Z6892,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3707,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1126 u94 94),Z4927,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z1966 104),Z5633,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u100 Z2695 100),Z7044,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u76 Z579 76),Z3879,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1370,(R Z5067 u84 84),Z1370,Z1370⟩,⟨Z2194,Z5800,Z2194,Z2194⟩,⟨(R u104 Z2920 104),Z7263,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z691,Z4320,Z691,Z691⟩,⟨Z1591,Z5224,Z1591,Z1591⟩,⟨(R u62 Z2351 62),Z6716,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3302 126),(R Z7590 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,(R Z7696 u28 28),(R u65 Z21 65)⟩,⟨(R u71 Z739 71),Z4382,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1649,Z5266,Z1649,Z1649⟩,⟨Z2396,Z6766,Z2396,Z2396⟩⟩,⟨⟨Z288,Z3547,Z288,Z288⟩,⟨Z977,(R (R Z4646 u63 63) u127 127),Z977,Z977⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5540,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2613,Z6925,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z430 65),Z3758,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),Z4982,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z2058 104),Z5719,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7173,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z599,Z4111,Z599,Z599⟩,⟨(R u90 Z1421 90),(R Z5122 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2243,Z5845,Z2243,Z2243⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7322 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,(R Z7744 u28 28),(R u1 Z37 1)⟩,⟨(R Z784 u12 12),Z4434,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1695 65),(R (R Z5297 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2449,Z6809,Z2449,Z2449⟩⟩,⟨⟨(R u7 Z309 7),Z3613,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1054,(R (R Z4692 u63 63) u127 127),Z1054,Z1054⟩,⟨Z1893,(R (R Z5576 u63 63) u127 127),Z1893,Z1893⟩,⟨Z2651,Z6969,Z2651,Z2651⟩⟩,⟨⟨(R u76 Z479 76),Z3821,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1222,Z5013,Z1222,Z1222⟩,⟨(R u57 Z2086 57),(R (R Z5751 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2818 126),Z7216,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z641,(R Z4158 u84 84),Z641,Z641⟩,⟨Z1473,(R Z5155 u84 84),Z1473,Z1473⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6029,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u121 Z3060 121),Z7416,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3451,Z7791,(R u7 (R u1 Z99 1) 7)⟩,⟨Z811,Z4534,Z811,Z811⟩,⟨Z1743,Z5458,Z1743,Z1743⟩,⟨(R u104 Z2488 104),Z6853,(R u104 Z2488 104),(R u104 Z2488 104)⟩⟩,⟨⟨(R u71 Z329 71),Z3649,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1099 u18 18),(R Z4908 u84 84),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R Z1948 u40 40),Z5612,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2670,(R Z6998 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u76 Z523 76),Z3861,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u121 Z1277 121),Z5039,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2157,(R (R Z5778 u63 63) u127 127),Z2157,Z2157⟩,⟨Z2885,(R Z7248 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z666,Z4214,Z666,Z666⟩,⟨Z1554,(R Z5181 u84 84),Z1554,Z1554⟩,⟨Z2325,(R Z6411 u28 28),Z2325,Z2325⟩,⟨(R u62 Z3181 62),Z7460,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3509,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z926,(R (R Z4587 u63 63) u127 127),Z926,Z926⟩,⟨(R Z1790 u36 36),Z5489,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2548 121),Z6897,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3713,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),Z4934,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z5640,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2703,(R Z7058 u28 28),Z2703,Z2703⟩⟩,⟨⟨(R u76 Z583 76),Z4056,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1375,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1375,Z1375⟩,⟨Z2220,Z5809,Z2220,Z2220⟩,⟨Z2926,Z7270,Z2926,Z2926⟩⟩,⟨⟨(R Z702 u94 94),Z4332,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1603 u127 127),Z5233,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u62 Z2360 62),Z6725,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3306 126),(R Z7595 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3322,Z7641,(R u1 Z6 1)⟩,⟨(R u7 Z710 7),Z4348,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1620,Z5239,Z1620,Z1620⟩,⟨(R u62 Z2368 62),Z6742,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3519,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z942,Z4602,Z942,Z942⟩,⟨(R u100 Z1796 100),(R (R Z5507 u63 63) u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2572,Z6905,Z2572,Z2572⟩⟩,⟨⟨Z387,Z3732,Z387,Z387⟩,⟨(R u7 Z1146 7),Z4955,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5651 u63 63) u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u117 Z2746 117),(R Z7072 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u76 Z588 76),Z4072,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1381,(R Z5106 u84 84),Z1381,Z1381⟩,⟨Z2232,Z5817,Z2232,Z2232⟩,⟨(R u57 Z2943 57),Z7276,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3373,Z7716,(R u65 Z26 65)⟩,⟨(R u71 Z748 71),Z4396,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1654 u94 94),Z5272,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2425 u63 63),Z6773,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z293,Z3575,Z293,Z293⟩,⟨(R (R Z994 u18 18) u28 28),Z4663,(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5546,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2635,(R Z6936 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R Z462 u12 12),Z3775,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1193,Z4989,Z1193,Z1193⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5732,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u62 Z2789 62),Z7187,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z621,(R (R Z4120 u63 63) u127 127),Z621,Z621⟩,⟨(R u76 Z1430 76),(R Z5139 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2266 u12 12) u36 36),Z5854,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u57 Z3020 57),(R Z7353 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3422,(R Z7751 u28 28),(R u65 Z62 65)⟩,⟨(R u76 Z791 76),Z4464,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1704 65),(R (R Z5306 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,(R Z6829 u28 28),Z2454,Z2454⟩⟩,⟨⟨(R u7 Z317 7),Z3618,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u117 Z1064 117),(R (R Z4707 u63 63) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),(R (R Z5586 u63 63) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2658,Z6978,Z2658,Z2658⟩⟩,⟨⟨Z484,Z3827,Z484,Z484⟩,⟨(R Z1231 u84 84),Z5019,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2117 121),(R (R Z5760 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2850 u63 63),Z7236,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z650,(R Z4170 u84 84),Z650,Z650⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5164 u63 63) u84 84) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u76 Z2284 76),(R Z6063 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7434 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3469,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 (R u65 Z847 65) 82),(R (R Z4551 u63 63) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u100 Z1751 100),Z5467,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u104 Z2500 104),Z6884,(R u104 Z2500 104),(R u104 Z2500 104)⟩⟩,⟨⟨Z334,Z3666,Z334,Z334⟩,⟨Z1105,(R Z4914 u84 84),Z1105,Z1105⟩,⟨(R u104 Z1953 104),Z5619,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2679,Z7023,Z2679,Z2679⟩⟩,⟨⟨Z545,Z3868,Z545,Z545⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5046 u63 63) u127 127),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2180,(R (R Z5787 u63 63) u127 127),Z2180,Z2180⟩,⟨Z2905,(R Z7254 u28 28),Z2905,Z2905⟩⟩,⟨⟨Z677,Z4242,Z677,Z677⟩,⟨(R Z1579 u63 63),(R Z5190 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2339,Z6499,Z2339,Z2339⟩,⟨(R u62 Z3193 62),Z7579,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3333,(R Z7688 u28 28),(R u1 Z14 1)⟩,⟨(R u7 Z719 7),Z4362,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5245,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2384 126),Z6752,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z261,Z3528,Z261,Z261⟩,⟨Z961,(R (R Z4619 u63 63) u127 127),Z961,Z961⟩,⟨Z1808,Z5514,Z1808,Z1808⟩,⟨(R Z2585 u18 18),Z6910,(R Z2585 u18 18),(R Z2585 u18 18)⟩⟩,⟨⟨(R u65 Z415 65),Z3738,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),Z4966,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),Z5710,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2758 117),Z7096,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u76 Z592 76),Z4092,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1387,(R Z5113 u84 84),Z1387,Z1387⟩,⟨Z2236,(R (R Z5836 u63 63) u127 127),Z2236,Z2236⟩,⟨(R u57 Z2948 57),Z7292,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3380,(R Z7734 u28 28),(R u65 Z30 65)⟩,⟨Z773,Z4412,Z773,Z773⟩,⟨Z1659,Z5278,Z1659,Z1659⟩,⟨Z2429,(R Z6783 u28 28),Z2429,Z2429⟩⟩,⟨⟨Z297,Z3593,Z297,Z297⟩,⟨Z1028,(R (R Z4672 u63 63) u127 127),Z1028,Z1028⟩,⟨(R u100 Z1860 100),Z5552,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2643,Z6942,Z2643,Z2643⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z3782,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1203,Z5005,Z1203,Z1203⟩,⟨(R u104 Z2072 104),Z5740,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7192 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z628,(R Z4135 u84 84),Z628,Z628⟩,⟨(R u76 Z1439 76),(R Z5146 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u100 Z2270 100),(R (R Z5861 u63 63) u127 127),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u57 Z3033 57),(R Z7358 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3428,(R Z7757 u28 28),(R u65 Z66 65)⟩,⟨Z798,Z4514,Z798,Z798⟩,⟨(R Z1734 u36 36),Z5418,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2477 u64 64),(R Z6840 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z3633,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1078,(R (R Z4726 u63 63) u127 127),Z1078,Z1078⟩,⟨Z1919,Z5602,Z1919,Z1919⟩,⟨Z2662,Z6986,Z2662,Z2662⟩⟩,⟨⟨(R Z514 u12 12),Z3833,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1248 57),Z5027,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),Z5768,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2855 117),Z7240,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z654,(R Z4182 u84 84),Z654,Z654⟩,⟨(R u62 Z1504 62),(R Z5172 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6087,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R Z3118 u122 122),(R Z7446 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3498,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u90 (R u82 Z895 82) 90),Z4566,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1756,Z5474,Z1756,Z1756⟩,⟨(R u57 Z2516 57),Z6889,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z339 7),Z3672,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u82 Z1115 82),Z4923,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1959,(R (R Z5624 u63 63) u127 127),Z1959,Z1959⟩,⟨(R Z2692 u36 36),Z7035,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u76 Z576 76),Z3876,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1363 u28 28),(R Z5060 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2187 u122 122),Z5796,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u104 Z2912 104),Z7258,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z683,(R (R Z4251 u63 63) u127 127),Z683,Z683⟩,⟨Z1584,Z5220,Z1584,Z1584⟩,⟨(R Z2346 u125 125),Z6713,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 Z3207 126),Z7586,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3341,(R Z7693 u28 28),(R u1 Z18 1)⟩,⟨(R u7 Z725 7),(R (R Z4368 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,Z5262,Z1640,Z1640⟩,⟨(R u126 Z2391 126),Z6757,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z269,Z3534,Z269,Z269⟩,⟨(R Z968 u84 84),Z4627,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u100 Z1847 100),Z5532,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u82 Z2602 82),Z6920,(R u82 Z2602 82),(R u82 Z2602 82)⟩⟩,⟨⟨(R u65 Z424 65),Z3752,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),(R (R Z4978 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),Z5715,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7126,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u76 Z596 76),Z4100,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1391,(R Z5118 u84 84),Z1391,Z1391⟩,⟨Z2240,Z5841,Z2240,Z2240⟩,⟨(R u121 Z2961 121),Z7300,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3386,(R Z7739 u28 28),(R u65 Z34 65)⟩,⟨(R Z780 u12 12),(R (R Z4420 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1689 65),(R (R Z5291 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2438,Z6806,Z2438,Z2438⟩⟩,⟨⟨(R u7 Z305 7),Z3609,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1049 u53 53),Z4688,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u100 Z1868 100),(R (R Z5565 u63 63) u127 127),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2647,(R Z6961 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u90 Z476 90),Z3799,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1210,Z5010,Z1210,Z1210⟩,⟨(R u104 Z2076 104),Z5745,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 Z2812 126),Z7198,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z635,(R Z4151 u84 84),Z635,Z635⟩,⟨Z1470,(R Z5151 u84 84),Z1470,Z1470⟩,⟨Z2274,(R (R Z5868 u63 63) u127 127),Z2274,Z2274⟩,⟨(R u121 Z3048 121),Z7412,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3445,(R Z7766 u28 28),(R u65 Z70 65)⟩,⟨(R u76 Z802 76),Z4524,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u100 Z1739 100),(R (R Z5442 u63 63) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2484,(R Z6846 u28 28),Z2484,Z2484⟩⟩,⟨⟨(R u71 Z326 71),Z3644,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1092,(R (R Z4731 u63 63) u127 127),Z1092,Z1092⟩,⟨Z1942,(R (R Z5607 u63 63) u127 127),Z1942,Z1942⟩,⟨Z2666,(R Z6994 u28 28),Z2666,Z2666⟩⟩,⟨⟨Z519,Z3858,Z519,Z519⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5035 u63 63) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2136,Z5774,Z2136,Z2136⟩,⟨(R u117 Z2864 117),Z7245,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z658,(R (R (R Z4188 u63 63) u84 84) u127 127),Z658,Z658⟩,⟨(R u62 Z1516 62),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2318,Z6299,Z2318,Z2318⟩,⟨(R Z3123 u122 122),(R Z7451 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3505,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u90 (R u82 Z910 82) 90),Z4578,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R Z1787 u36 36),(R (R Z5480 u63 63) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2542 121),Z6893,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3708,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,Z4928,Z1129,Z1129⟩,⟨Z1975,Z5635,Z1975,Z1975⟩,⟨Z2697,Z7045,Z2697,Z2697⟩⟩,⟨⟨(R u76 Z580 76),Z3881,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1372,(R Z5068 u84 84),Z1372,Z1372⟩,⟨Z2196,(R (R Z5801 u63 63) u127 127),Z2196,Z2196⟩,⟨Z2922,Z7264,Z2922,Z2922⟩⟩,⟨⟨Z693,Z4327,Z693,Z693⟩,⟨Z1600,Z5225,Z1600,Z1600⟩,⟨(R u62 Z2354 62),Z6718,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3303 126),(R Z7591 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3355,Z7701,(R u65 Z22 65)⟩,⟨(R u71 Z740 71),Z4384,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1650,(R (R Z5267 u63 63) u127 127),Z1650,Z1650⟩,⟨Z2401,Z6767,Z2401,Z2401⟩⟩,⟨⟨Z289,Z3548,Z289,Z289⟩,⟨Z980,(R (R Z4647 u63 63) u127 127),Z980,Z980⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5541 u63 63) u127 127),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2619,Z6926,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z431 65),Z3759,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),Z4983,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z2059 104),(R (R Z5724 u63 63) u127 127),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2772,(R Z7178 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z605,Z4114,Z605,Z605⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5124 u84 84),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2245,(R (R Z5846 u63 63) u127 127),Z2245,Z2245⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7330,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3413,(R Z7745 u28 28),(R u1 Z39 1)⟩,⟨(R u76 Z785 76),Z4440,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1698 65),Z5300,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2450 u127 127),Z6811,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u7 Z310 7),Z3614,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u117 Z1056 117),Z4700,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1894 u53 53),Z5578,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2652,(R Z6972 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z3822,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1223,Z5014,Z1223,Z1223⟩,⟨(R u57 Z2089 57),(R (R Z5752 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2825,(R Z7217 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z644,(R Z4164 u84 84),Z644,Z644⟩,⟨Z1485,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1485,Z1485⟩,⟨(R u76 Z2278 76),Z6031,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3069 u127 127),Z7417,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3452,Z7792,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z823 1),Z4542,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,Z5462,Z1744,Z1744⟩,⟨(R u104 Z2489 104),Z6854,(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨(R u71 Z330 71),Z3651,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1100,(R Z4910 u84 84),Z1100,Z1100⟩,⟨Z1949,Z5614,Z1949,Z1949⟩,⟨Z2671,(R Z6999 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u76 Z525 76),Z3862,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1279 121),Z5040,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2159,Z5780,Z2159,Z2159⟩,⟨(R (R Z2899 u40 40) u64 64),(R Z7249 u28 28),(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨Z667,Z4215,Z667,Z667⟩,⟨Z1555,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1555,Z1555⟩,⟨Z2330,Z6443,Z2330,Z2330⟩,⟨(R u62 Z3183 62),Z7472,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3510,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z932,(R (R Z4588 u63 63) u127 127),Z932,Z932⟩,⟨Z1791,(R (R Z5493 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6898,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z3715,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1139 7),Z4935,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R (R Z5642 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u100 Z2704 100),Z7059,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u76 Z584 76),Z4062,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1376,(R Z5100 u84 84),Z1376,Z1376⟩,⟨Z2222,(R (R Z5810 u63 63) u127 127),Z2222,Z2222⟩,⟨(R u57 Z2938 57),Z7271,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4334,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1604 u127 127),(R (R Z5234 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2362 62),Z6728,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R Z3315 u127 127),(R Z7596 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3324,(R Z7648 u28 28),(R u1 Z7 1)⟩,⟨(R u7 Z713 7),Z4352,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5240,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2377 126),Z6745,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3521,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z943,Z4610,Z943,Z943⟩,⟨(R u100 Z1797 100),(R (R Z5508 u63 63) u127 127),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2581,Z6906,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z389 1),Z3733,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),Z4959,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5652 u63 63) u127 127),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u117 Z2748 117),Z7073,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u76 Z589 76),Z4082,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1384,(R Z5108 u84 84),Z1384,Z1384⟩,⟨Z2233,(R (R Z5822 u63 63) u127 127),Z2233,Z2233⟩,⟨(R u57 Z2945 57),Z7280,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3375,Z7721,(R u65 Z27 65)⟩,⟨(R u71 Z749 71),Z4400,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1655 u94 94),Z5274,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2426 u63 63),Z6776,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z294,Z3579,Z294,Z294⟩,⟨(R (R Z996 u18 18) u28 28),Z4666,(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5548,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2637,Z6937,Z2637,Z2637⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z3776,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1195,(R (R Z4990 u63 63) u127 127),Z1195,Z1195⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5735,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u62 Z2790 62),Z7189,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z623,(R Z4122 u84 84),Z623,Z623⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5141 u84 84),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R (R Z2267 u12 12) u36 36),Z5855,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u57 Z3021 57),(R Z7354 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3424,(R Z7752 u28 28),(R u65 Z63 65)⟩,⟨(R u76 Z795 76),(R (R Z4466 u63 63) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1706,Z5310,Z1706,Z1706⟩,⟨Z2461,Z6830,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z318 71),Z3619,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u117 Z1067 117),(R (R Z4708 u63 63) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1905 117),Z5598,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2659,Z6979,Z2659,Z2659⟩⟩,⟨⟨(R u90 Z485 90),Z3828,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1232,(R (R Z5020 u63 63) u127 127),Z1232,Z1232⟩,⟨(R u121 Z2119 121),Z5761,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2851 u53 53) u63 63),Z7237,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨Z651,(R Z4172 u84 84),Z651,Z651⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5165 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u100 Z2285 100),Z6071,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7442,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3470,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z849 65),(R (R Z4552 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1752 100),Z5468,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2503,Z6885,Z2503,Z2503⟩⟩,⟨⟨(R u7 Z335 7),Z3668,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u82 Z1108 82),(R Z4915 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u104 Z1954 104),Z5620,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2681,Z7024,Z2681,Z2681⟩⟩,⟨⟨(R u76 Z573 76),Z3873,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5050 u63 63) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2183 u122 122),(R (R Z5788 u63 63) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2909,(R Z7255 u28 28),Z2909,Z2909⟩⟩,⟨⟨Z678,Z4243,Z678,Z678⟩,⟨Z1580,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1580,Z1580⟩,⟨(R Z2342 u125 125),Z6523,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7581,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3335,(R Z7689 u28 28),(R u1 Z15 1)⟩,⟨(R u7 Z720 7),Z4364,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,(R (R Z5246 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u126 Z2386 126),Z6753,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z263,Z3530,Z263,Z263⟩,⟨(R Z964 u84 84),(R (R Z4620 u63 63) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1817,Z5515,Z1817,Z1817⟩,⟨(R Z2586 u18 18),Z6911,(R Z2586 u18 18),(R Z2586 u18 18)⟩⟩,⟨⟨(R u65 Z418 65),Z3739,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),Z4969,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),Z5711,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2761 117),(R Z7097 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u76 Z593 76),Z4096,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1388,(R (R (R Z5114 u63 63) u84 84) u127 127),Z1388,Z1388⟩,⟨Z2237,(R (R Z5837 u63 63) u127 127),Z2237,Z2237⟩,⟨(R u121 Z2955 121),Z7294,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3382,(R Z7735 u28 28),(R u65 Z31 65)⟩,⟨Z774,Z4416,Z774,Z774⟩,⟨(R u1 Z1663 1),Z5282,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2431,Z6784,Z2431,Z2431⟩⟩,⟨⟨Z298,Z3595,Z298,Z298⟩,⟨Z1044,Z4676,Z1044,Z1044⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5553,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2644,Z6944,Z2644,Z2644⟩⟩,⟨⟨(R u76 Z470 76),Z3783,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1205,Z5006,Z1205,Z1205⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5741,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7193,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z629,(R Z4136 u84 84),Z629,Z629⟩,⟨Z1447,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1447,Z1447⟩,⟨Z2271,(R (R Z5862 u63 63) u127 127),Z2271,Z2271⟩,⟨(R u57 Z3034 57),(R Z7359 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3430,(R Z7763 u28 28),(R u82 (R u65 Z67 65) 82)⟩,⟨Z799,Z4518,Z799,Z799⟩,⟨(R Z1735 u36 36),Z5421,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z6841 u28 28),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z3635,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1079,(R (R Z4727 u63 63) u127 127),Z1079,Z1079⟩,⟨Z1924,Z5603,Z1924,Z1924⟩,⟨Z2663,Z6990,Z2663,Z2663⟩⟩,⟨⟨(R Z515 u12 12),Z3835,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5028 u63 63) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2126 121),Z5771,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2857,Z7241,Z2857,Z2857⟩⟩,⟨⟨Z655,(R Z4184 u84 84),Z655,Z655⟩,⟨(R u62 Z1509 62),(R Z5173 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2295,Z6095,Z2295,Z2295⟩,⟨(R Z3119 u122 122),(R Z7447 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3500,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u90 (R u82 Z899 82) 90),Z4567,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1757,Z5475,Z1757,Z1757⟩,⟨(R u121 Z2535 121),Z6890,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3675,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1118,Z4924,Z1118,Z1118⟩,⟨(R u104 Z1963 104),Z5625,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2693,Z7038,Z2693,Z2693⟩⟩,⟨⟨(R u76 Z577 76),Z3877,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1364 u28 28),(R Z5063 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2188 u122 122),Z5797,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u104 Z2914 104),Z7261,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z687,(R (R Z4252 u63 63) u127 127),Z687,Z687⟩,⟨Z1585,(R (R Z5221 u63 63) u127 127),Z1585,Z1585⟩,⟨(R Z2347 u125 125),Z6714,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7588 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3351,(R Z7694 u28 28),(R u65 Z19 65)⟩,⟨(R u71 Z733 71),Z4378,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1641,Z5263,Z1641,Z1641⟩,⟨(R u126 Z2393 126),Z6758,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z270,Z3545,Z270,Z270⟩,⟨Z969,Z4628,Z969,Z969⟩,⟨(R u100 Z1848 100),Z5535,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u82 Z2605 82),(R Z6922 u28 28),(R u82 Z2605 82),(R u82 Z2605 82)⟩⟩,⟨⟨(R u65 Z427 65),Z3754,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),Z4980,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),(R (R Z5716 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7128 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u76 Z597 76),Z4102,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1392,(R Z5120 u84 84),Z1392,Z1392⟩,⟨Z2241,(R (R Z5842 u63 63) u127 127),Z2241,Z2241⟩,⟨(R u121 Z2962 121),Z7303,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨Z35,Z3388,(R Z7740 u28 28),Z35⟩,⟨(R Z781 u12 12),Z4430,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u65 Z1692 65),Z5292,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2440,Z6807,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z306 7),Z3610,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1051,(R (R Z4690 u63 63) u127 127),Z1051,Z1051⟩,⟨Z1871,(R (R Z5571 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2648,Z6965,Z2648,Z2648⟩⟩,⟨⟨(R u76 Z477 76),Z3800,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1212,(R (R Z5011 u63 63) u127 127),Z1212,Z1212⟩,⟨(R u104 Z2080 104),(R (R Z5746 u63 63) u127 127),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u126 Z2813 126),Z7200,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z637,(R Z4154 u84 84),Z637,Z637⟩,⟨Z1471,(R Z5152 u84 84),Z1471,Z1471⟩,⟨(R u76 Z2275 76),(R (R Z5872 u63 63) u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u121 Z3058 121),(R Z7413 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3446,(R Z7767 u28 28),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u76 Z803 76),Z4528,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u100 Z1740 100),Z5454,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u104 Z2485 104),Z6849,(R u104 Z2485 104),(R u104 Z2485 104)⟩⟩,⟨⟨(R u71 Z327 71),Z3645,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1097 u18 18),(R (R Z4732 u63 63) u127 127),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z1943,Z5608,Z1943,Z1943⟩,⟨Z2667,(R Z6995 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u76 Z520 76),Z3859,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1274 121),Z5036,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2147,Z5776,Z2147,Z2147⟩,⟨(R Z2876 u127 127),Z7246,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z660,Z4196,Z660,Z660⟩,⟨(R u62 Z1520 62),(R Z5178 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2320,Z6407,Z2320,Z2320⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7452 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3506,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R u82 Z913 82) u84 84),Z4582,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R Z1788 u36 36),(R (R Z5487 u63 63) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6894,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3710,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),Z4930,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,(R (R Z5637 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u100 Z2698 100),Z7046,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u76 Z581 76),Z3898,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1373,(R Z5070 u84 84),Z1373,Z1373⟩,⟨Z2198,Z5805,Z2198,Z2198⟩,⟨(R u104 Z2923 104),Z7265,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R Z699 u94 94),Z4328,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1601 u127 127),Z5228,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u62 Z2356 62),Z6719,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3304 126),(R Z7593 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3357,Z7703,(R u65 Z23 65)⟩,⟨(R u71 Z742 71),Z4386,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1651,Z5268,Z1651,Z1651⟩,⟨Z2402,Z6768,Z2402,Z2402⟩⟩,⟨⟨Z290,Z3550,Z290,Z290⟩,⟨Z989,(R (R Z4648 u63 63) u127 127),Z989,Z989⟩,⟨(R u100 Z1852 100),Z5542,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2620,Z6928,Z2620,Z2620⟩⟩,⟨⟨Z436,Z3760,Z436,Z436⟩,⟨Z1182,Z4984,Z1182,Z1182⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5725,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u62 Z2783 62),Z7179,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z609,Z4116,Z609,Z609⟩,⟨(R u90 Z1424 90),(R Z5125 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2248,Z5850,Z2248,Z2248⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7333 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3415,(R Z7746 u28 28),(R u1 Z40 1)⟩,⟨Z787,Z4444,Z787,Z787⟩,⟨(R u65 Z1700 65),Z5301,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2451 u127 127),Z6817,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u7 Z314 7),Z3615,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u117 Z1058 117),Z4702,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1897 u53 53),Z5579,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2655,Z6974,Z2655,Z2655⟩⟩,⟨⟨(R u76 Z481 76),Z3823,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1228,Z5015,Z1228,Z1228⟩,⟨(R u57 Z2095 57),Z5755,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2847 u53 53) u63 63),Z7218,(R (R Z2847 u53 53) u63 63),(R (R Z2847 u53 53) u63 63)⟩⟩,⟨⟨Z646,(R Z4166 u84 84),Z646,Z646⟩,⟨Z1487,(R Z5158 u84 84),Z1487,Z1487⟩,⟨(R u100 Z2279 100),Z6043,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3071,Z7419,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3454,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 (R u65 Z840 65) 82),Z4543,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1746,(R (R Z5463 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2490,Z6855,Z2490,Z2490⟩⟩,⟨⟨(R u71 Z331 71),Z3661,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1101 u18 18),(R Z4911 u84 84),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R Z1950 u40 40),Z5615,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2673,Z7003,Z2673,Z2673⟩⟩,⟨⟨(R u76 Z526 76),Z3863,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u121 Z1280 121),(R (R Z5041 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2161,Z5781,Z2161,Z2161⟩,⟨(R Z2900 u64 64),(R Z7250 u28 28),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z669,Z4218,Z669,Z669⟩,⟨Z1574,(R Z5184 u84 84),Z1574,Z1574⟩,⟨Z2332,(R Z6493 u28 28),Z2332,Z2332⟩,⟨(R u62 Z3190 62),Z7484,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3512,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z935,Z4590,Z935,Z935⟩,⟨(R u100 Z1792 100),Z5496,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6899,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z368 71),Z3725,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),(R (R Z4936 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z5644,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u100 Z2706 100),Z7061,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u76 Z585 76),Z4064,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1377,(R (R (R Z5101 u63 63) u84 84) u127 127),Z1377,Z1377⟩,⟨Z2224,Z5814,Z2224,Z2224⟩,⟨(R u57 Z2939 57),Z7272,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z704 u94 94),Z4340,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1605 u127 127),Z5236,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2364 62),Z6729,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3317,Z7601,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39973 ok39973)
