import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s35077 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457325) (lf 90117) (lf 90117)) (node (lf 6375596059) (lf 8264979100320919928860) (lf 6375596059) (lf 6375596059)) (node (lf 140200551866543) (lf 131955757547606) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699579599) (lf 1071984267951456326) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1400971) (lf 3441003) (lf 1400971) (lf 1400971)) (node (lf 127005875314855) (lf 1144030864859627560) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120453641) (lf 1144037464345411660) (lf 44535120453641) (lf 44535120453641)) (lf 131407143297191)) (node (node (lf 82814444134824463330082835) (lf 98965106786356) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449485359) (lf 1008905279020531764) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 1144040764490956900) (lf 16040845519) (lf 16040845519)) (lf 140203773485231)) (node (node (lf 1677910025) (lf 139653412872294) (lf 1677910025) (lf 1677910025)) (node (lf 4228309015) (lf 1080963974181027894) (lf 4228309015) (lf 4228309015)) (node (lf 9076798001593970114710) (lf 7453151215494289850380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114718431))) (node (node (node (lf 1204359) (lf 3277119) (lf 1204359) (lf 1204359)) (node (lf 18143888220177) (lf 1053928081825792028) (lf 18143888220177) (lf 18143888220177)) (node (lf 15235326147) (lf 131956697071716) (lf 15235326147) (lf 15235326147)) (lf 15101206689)) (node (node (lf 139275) (lf 3473779) (lf 139275) (lf 139275)) (node (lf 26940786647049) (lf 94566053642284) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206375243971) (lf 981901275053113428) (lf 129206375243971) (lf 129206375243971)) (lf 131957033582760)) (node (node (lf 86321931657363) (lf 13691347020) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040583343) (lf 8412679166894570913844) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556881) (lf 76974068629516) (lf 123709085556881) (lf 123709085556881)) (lf 132507192074449)) (node (node (lf 84122707067016) (lf 1144014371111223320) (lf 84122707067016) (lf 84122707067016)) (node (lf 1107989974220062870) (lf 8634031091878768312378) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120868889) (lf 7453376395475658784780) (lf 8120868889) (lf 8120868889)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 3440973) (lf 13221568645) (lf 13221568645)) (node (lf 1335331) (lf 1144042958682406940) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 1026937269984591944) (lf 125908377247941) (lf 125908377247941)) (lf 1876069)) (node (node (lf 1302667) (lf 756688302966505483) (lf 1302667) (lf 1302667)) (node (lf 90068884532267569981440010) (lf 8855491092258906521644) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344827939109294114947084) (lf 139652204789844) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 130857656139946)) (node (node (lf 6641530511650192507012) (lf 983051) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 797232803100295312) (lf 1144039661758087220) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698602707) (lf 5903624711100845686792) (lf 14698602707) (lf 14698602707)) (lf 111830139851395718072385586)) (node (node (lf 120409073885339) (lf 83570937364504) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576115755) (lf 1144046259230605370) (lf 34638576115755) (lf 34638576115755)) (node (lf 122060489244826) (lf 7453367393773962166294) (lf 122060489244826) (lf 122060489244826)) (lf 3162391))) (node (node (node (lf 79791760605864921497911300) (lf 3277151) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88253503491431971867082756) (lf 112161460944936) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 1080989262411497544) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13208400242012121219110)) (node (node (lf 5436088337) (lf 1008892087498440732) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131685) (lf 8855274923874838855732) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 8486529214475047567450) (lf 7449747535) (lf 7449747535)) (lf 62129856929839)) (node (node (lf 100615985504407) (lf 139652204912724) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388627) (lf 125356540198966) (lf 12282388627) (lf 12282388627)) (node (lf 5839052823) (lf 7305766411889671651336) (lf 5839052823) (lf 5839052823)) (lf 7986798647)) (node (node (lf 85837127663780156267462668) (lf 1080947481506611224) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094124085) (lf 128656551526476) (lf 4094124085) (lf 4094124085)) (node (lf 53332690034719) (lf 127557308121124) (lf 53332690034719) (lf 53332690034719)) (lf 3244321)))) (node (node (node (node (lf 155659) (lf 3244337) (lf 155659) (lf 155659)) (node (lf 10805829787) (lf 10469572636) (lf 10805829787) (lf 10805829787)) (node (lf 860289795624386718) (lf 125358956118106) (lf 860289795624386718) (lf 860289795624386718)) (lf 9371954918371161194654)) (node (node (lf 112709673787525) (lf 3244399) (lf 112709673787525) (lf 112709673787525)) (node (lf 8486285992611741450374) (lf 810742498980167724) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899512329) (lf 1035940072535146572) (lf 4899512329) (lf 4899512329)) (lf 8781695141208057757862)) (node (node (lf 14161191059) (lf 1053941277911760948) (lf 14161191059) (lf 14161191059)) (node (lf 4228243495) (lf 139650056912948) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192783) (lf 1144046262049177700) (lf 62128917192783) (lf 62128917192783)) (lf 9372026984762366017710)) (node (node (lf 204821) (lf 139653681307754) (lf 204821) (lf 204821)) (node (lf 65425170161703) (lf 119859250413626) (lf 65425170161703) (lf 65425170161703)) (node (lf 5839167513) (lf 8781316788803793485836) (lf 5839167513) (lf 5839167513)) (lf 140204310388927))) (node (node (node (lf 1335435) (lf 3227973) (lf 1335435) (lf 1335435)) (node (lf 88521357631641) (lf 1144030864054321180) (lf 88521357631641) (lf 88521357631641)) (node (lf 14161633475) (lf 15436021862) (lf 14161633475) (lf 14161633475)) (lf 7181475939)) (node (node (lf 253963) (lf 3187075) (lf 253963) (lf 253963)) (node (lf 128104984289447) (lf 8633995055385167888428) (lf 128104984289447) (lf 128104984289447)) (node (lf 129207314768067) (lf 8855446078252865290324) (lf 129207314768067) (lf 129207314768067)) (lf 61030076604459)) (node (node (lf 117108525670547) (lf 14362435670) (lf 117108525670547) (lf 117108525670547)) (node (lf 62125695672337) (lf 8634058110177997701172) (lf 62125695672337) (lf 62125695672337)) (node (lf 1008921229322190992) (lf 114357464334372) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 132507191877809)) (node (node (lf 32437673631771) (lf 117657945423896) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120623157) (lf 8412724206189379584058) (lf 8120623157) (lf 8120623157)) (node (lf 8120770585) (lf 7231844334202947633172) (lf 8120770585) (lf 8120770585)) (lf 3211529))) (node (node (node (lf 882786900221427845) (lf 3211601) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 11476983971) (lf 774711499716657192) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839618) (lf 1008923970718318664) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 107598678076771388835266596)) (node (node (lf 1433735) (lf 10200743947) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 1144046258291081260) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082829) (lf 8634085150467459645526) (lf 114912724082829) (lf 114912724082829)) (lf 7584194667)) (node (node (lf 7822230220957885309060) (lf 112155286896647) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1080961229026295952) (lf 1144042960293019700) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14698569875) (lf 7305604282303086018568) (lf 14698569875) (lf 14698569875)) (lf 1859795)) (node (node (lf 6862900449933387776138) (lf 8265096191712208519192) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 94905178124558541550665754) (lf 14362001480) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321755) (lf 7231844337501482516506) (lf 6510321755) (lf 6510321755)) (lf 3293463))) (node (node (node (lf 92919001391241) (lf 3514795) (lf 92919001391241) (lf 92919001391241)) (node (lf 56628540153895) (lf 125355600674856) (lf 56628540153895) (lf 56628540153895)) (node (lf 127007486173379) (lf 1080992560946430024) (lf 127007486173379) (lf 127007486173379)) (lf 128108608643239)) (node (node (lf 11879456909) (lf 11275427880) (lf 11879456909) (lf 11879456909)) (node (lf 90673421238059478307651620) (lf 116560312827956) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6375989319) (lf 1035947769116541018) (lf 6375989319) (lf 6375989319)) (lf 110620845065368920025317422)) (node (node (lf 118209782210711) (lf 139652338728971) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482805) (lf 12214796342) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 1044949471886704648) (lf 122609976631495) (lf 122609976631495)) (lf 17114783927)) (node (node (lf 720662262378037388) (lf 98966515908636) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4094074909) (lf 117661971955796) (lf 4094074909) (lf 4094074909)) (node (lf 12913153249393488019486) (lf 1044942876830105638) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3309861)))) (node (node (node (node (lf 548883) (lf 3227961) (lf 548883) (lf 548883)) (node (lf 10671579287) (lf 123155772080156) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 17047437402) (lf 1597507) (lf 1597507)) (lf 1843297)) (node (node (lf 95118293049477) (lf 3342703) (lf 95118293049477) (lf 95118293049477)) (node (lf 1384489) (lf 8043618180232095678508) (lf 1384489) (lf 1384489)) (node (lf 99739700883462732043010058) (lf 1080976068808933452) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 132506789404901)) (node (node (lf 12013756563) (lf 12214951990) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 8265096207105371308084) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192777) (lf 1144046262183395430) (lf 62128917192777) (lf 62128917192777)) (lf 9372022478413690945710)) (node (node (lf 204809) (lf 85772107743256) (lf 204809) (lf 204809)) (node (lf 105015642742935) (lf 128655343566906) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120885321) (lf 6272586616372495335436) (lf 8120885321) (lf 8120885321)) (lf 2089201))) (node (node (node (lf 1597603) (lf 3260743) (lf 1597603) (lf 1597603)) (node (lf 123705863938201) (lf 8634085118581622439964) (lf 123705863938201) (lf 123705863938201)) (node (lf 46734412161093) (lf 17047568490) (lf 46734412161093) (lf 46734412161093)) (lf 15369789635)) (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (node (lf 127555161366694) (lf 954857687056285740) (lf 127555161366694) (lf 127555161366694)) (node (lf 8634058123378647646346) (lf 1026937271326900308) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 109412288176133265261412394)) (node (node (lf 117108525703317) (lf 15033491552) (lf 117108525703317) (lf 117108525703317)) (node (lf 11216124826914795094032) (lf 8412724202890844700724) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728595) (lf 936845487771353136) (lf 1728595) (lf 1728595)) (lf 16174948529)) (node (node (lf 85231410240267290920763402) (lf 131951596797976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3557105689) (lf 8486529196882861523002) (lf 3557105689) (lf 3557105689)) (node (lf 50033349713947) (lf 8781397857995132813332) (lf 50033349713947) (lf 50033349713947)) (lf 3326217))) (node (node (node (lf 581639) (lf 3424597) (lf 581639) (lf 581639)) (node (lf 15235113123) (lf 98967321215016) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276964839556) (lf 1053962166686400584) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15571132642)) (node (node (lf 1695919) (lf 963853892201398296) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 8855256909476329340980) (lf 129205167055019) (lf 129205167055019)) (node (lf 936861435992506508) (lf 1144040763551432790) (lf 936861435992506508) (lf 936861435992506508)) (lf 7584194661)) (node (node (lf 84022336846697872777953286) (lf 128652189450312) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959857203) (lf 837769594302578742) (lf 3959857203) (lf 3959857203)) (node (lf 14295908548) (lf 127552475922440) (lf 14295908548) (lf 14295908548)) (lf 991349)) (node (node (lf 8043618172539877081226) (lf 963853891194765336) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276699) (lf 15435874376) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321749) (lf 7674737332057157451802) (lf 6510321749) (lf 6510321749)) (lf 3244315))) (node (node (node (lf 756688309476966532) (lf 3457381) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 88859811120682653817520134) (lf 17047027752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035941177349128326) (lf 139654083772488) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 135805324288199)) (node (node (lf 14026940553) (lf 837764098019508268) (lf 14026940553) (lf 14026940553)) (node (lf 11812577450) (lf 125356405981236) (lf 11812577450) (lf 11812577450)) (node (lf 14027448519) (lf 139652607443034) (lf 14027448519) (lf 14027448519)) (lf 132507192090855)) (node (node (lf 7896026205551489900678) (lf 1053965467167572064) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 33538661720085) (lf 100063611781174) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 5903624713299868942348) (lf 122609976533143) (lf 122609976533143)) (lf 1007723)) (node (node (lf 87971467526284) (lf 8412526031313100505116) (lf 87971467526284) (lf 87971467526284)) (node (lf 1432179320012849198) (lf 126458065109076) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 123710025162959) (lf 7674728336952530599984) (lf 123710025162959) (lf 123710025162959)) (lf 3260711)))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 1138821) (lf 1138821)) (node (lf 14966579351) (lf 131951865233436) (lf 14966579351) (lf 14966579351)) (node (lf 6644359235) (lf 131956428636256) (lf 6644359235) (lf 6644359235)) (lf 53332555735073)) (node (node (lf 6346382602072256233604) (lf 3457393) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288670247) (lf 125355869110316) (lf 3288670247) (lf 3288670247)) (node (lf 113813212455107) (lf 8486466160781729382484) (lf 113813212455107) (lf 113813212455107)) (lf 131957033582820)) (node (node (lf 29139004497941) (lf 1053944576715079738) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226795) (lf 8855392017465150701620) (lf 12819226795) (lf 12819226795)) (node (lf 101553901350691461298454544) (lf 139653681184874) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1657386792662171696)) (node (node (lf 88520954912905) (lf 810731500642664472) (lf 88520954912905) (lf 88520954912905)) (node (lf 855784546461073558) (lf 1053944574500208698) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120967253) (lf 7231844329804901122060) (lf 8120967253) (lf 8120967253)) (lf 3162371))) (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (node (lf 1008894837821505688) (lf 8855464061865049227292) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 97926681079912863791333380) (lf 981896874993221704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15504007331)) (node (node (lf 1187975) (lf 3539325) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 1008900882584829996) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 1053958869091172436) (lf 44535388921869) (lf 44535388921869)) (lf 131407411962027)) (node (node (lf 99516339626117) (lf 15704580202) (lf 99516339626117) (lf 99516339626117)) (node (lf 97318390276241) (lf 1144037462734798900) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430150867) (lf 5903588682303826657288) (lf 14430150867) (lf 14430150867)) (lf 1007735)) (node (node (lf 102815008792731) (lf 963853888912949272) (lf 102815008792731) (lf 102815008792731)) (node (lf 1405152774043533336) (lf 1035930176930496570) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 122610245066955) (lf 8191291198819703324692) (lf 122610245066955) (lf 122610245066955)) (lf 3260687))) (node (node (node (lf 1630343) (lf 3473755) (lf 1630343) (lf 1630343)) (node (lf 55528357437477) (lf 102265856147496) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687883331) (lf 1053965465221333064) (lf 56630687883331) (lf 56630687883331)) (lf 56631493189671)) (node (node (lf 2214731785) (lf 810733703893778460) (lf 2214731785) (lf 2214731785)) (node (lf 8633913991695816810634) (lf 8043618184630142189620) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1695823) (lf 139652339007574) (lf 1695823) (lf 1695823)) (lf 7315693613)) (node (node (lf 84023517546408279781031942) (lf 963886877818667092) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170915) (lf 116560447045686) (lf 12148170915) (lf 12148170915)) (node (lf 14295793812) (lf 1044926382142177288) (lf 14295793812) (lf 14295793812)) (lf 2023543)) (node (node (lf 15944730714125) (lf 1008889887468552216) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155454618) (lf 2080840) (lf 104466155454618) (lf 104466155454618)) (node (lf 6241820701) (lf 999890383049900068) (lf 6241820701) (lf 6241820701)) (lf 3375389))) (node (node (node (lf 352267) (lf 3424615) (lf 352267) (lf 352267)) (node (lf 100616656707747) (lf 92367030386728) (lf 100616656707747) (lf 100616656707747)) (node (lf 44535120453701) (lf 981896877006602316) (lf 44535120453701) (lf 44535120453701)) (lf 131407143526567)) (node (node (lf 7674638256168252833928) (lf 819754097288069172) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1433647) (lf 12080578612) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 1053965466160939104) (lf 14966972619) (lf 14966972619)) (lf 140203773485287)) (node (node (lf 18143619768329) (lf 1035953267681312868) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148162708) (lf 963870383869182006) (lf 12148162708) (lf 12148162708)) (node (lf 999917328870719638) (lf 6493920523659648335884) (lf 999917328870719638) (lf 999917328870719638)) (lf 14020074998952721350716)) (node (node (lf 4228128799) (lf 810733702887145500) (lf 4228128799) (lf 4228128799)) (node (lf 11732412989545260630046) (lf 17047388244) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 140202699612375) (lf 8191291225207982391364) (lf 140202699612375) (lf 140202699612375)) (lf 3195179))))) (node (node (node (node (node (lf 155653) (lf 3522861) (lf 155653) (lf 155653)) (node (lf 4228112407) (lf 8412553052910864777244) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866527) (lf 14362280022) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202699579551) (lf 8191291228506517274698) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1663115) (lf 3457387) (lf 1663115) (lf 1663115)) (node (lf 127005875298467) (lf 981877085797302312) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899528713) (lf 8634103159368411021388) (lf 4899528713) (lf 4899528713)) (lf 135805189808295)) (node (node (lf 10134659219) (lf 954862086109429812) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 1026919677798449204) (lf 3154468903) (lf 3154468903)) (node (lf 8781650092566125297862) (lf 8855491123045232099428) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140203773452495)) (node (node (lf 204823) (lf 1080992562489983082) (lf 204823) (lf 204823)) (node (lf 3691307031) (lf 139650191523894) (lf 3691307031) (lf 3691307031)) (node (lf 6510272597) (lf 7674512144379207122956) (lf 6510272597) (lf 6510272597)) (lf 17114718399))) (node (node (node (lf 1335431) (lf 3309887) (lf 1335431) (lf 1335431)) (node (lf 53328528777241) (lf 139648446300188) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624729795) (lf 15301804132) (lf 13624729795) (lf 13624729795)) (lf 123709957996704)) (node (node (lf 253969) (lf 3539315) (lf 253969) (lf 253969)) (node (lf 2751766537) (lf 139649520042028) (lf 2751766537) (lf 2751766537)) (node (lf 129207314784459) (lf 1144034166347350100) (lf 129207314784459) (lf 129207314784459)) (lf 131957033566376)) (node (node (lf 99516071190675) (lf 14228185172) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959783715651750) (lf 963869284357554228) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579089) (lf 720657312494387220) (lf 132505178579089) (lf 132505178579089)) (lf 132507192074417)) (node (node (lf 87971199107208) (lf 10201137176) (lf 87971199107208) (lf 87971199107208)) (node (lf 9076653868811560468630) (lf 954865383637680186) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967241) (lf 5903633724897170210836) (lf 8120967241) (lf 8120967241)) (lf 3318163))) (node (node (node (lf 10000375941) (lf 3457357) (lf 10000375941) (lf 10000375941)) (node (lf 2617548835) (lf 1080949680529866780) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 1053958868151468104) (lf 117111747289221) (lf 117111747289221)) (lf 55531981545509)) (node (node (lf 1433739) (lf 810731504870522904) (lf 1433739) (lf 1433739)) (node (lf 96218878664867) (lf 1053936878858616876) (lf 96218878664867) (lf 96218878664867)) (node (lf 100344827939107644646129676) (lf 8634058128869695373398) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 130857655943338)) (node (node (lf 7822122132367603810436) (lf 1138808) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1080961229026328744) (lf 1035926878395613236) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430134467) (lf 1044916486537379848) (lf 14430134467) (lf 14430134467)) (lf 2023651)) (node (node (lf 120407194820755) (lf 139648177864728) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576050203) (lf 139650459959354) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489179290) (lf 7674728322658879438870) (lf 122060489179290) (lf 122060489179290)) (lf 3211543))) (node (node (node (lf 79791760605869319544422404) (lf 3318163) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88255274378863047984037892) (lf 116559507521576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768226848774) (lf 125352379449416) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 13208400238163494748198)) (node (node (lf 5436219409) (lf 85771236081692) (lf 5436219409) (lf 5436219409)) (node (lf 33538393350187) (lf 837768494790950964) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302214727) (lf 8855464095949909688410) (lf 5302214727) (lf 5302214727)) (lf 62129856897103)) (node (node (lf 118208171548823) (lf 1008923973335646294) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824099) (lf 126456051843126) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470535) (lf 7674701293364533772296) (lf 52232641470535) (lf 52232641470535)) (lf 7986667575)) (node (node (lf 88521223397525) (lf 92369446043676) (lf 88521223397525) (lf 88521223397525)) (node (lf 4094124077) (lf 131955086458956) (lf 4094124077) (lf 4094124077)) (node (lf 53332690001951) (lf 127558247759908) (lf 53332690001951) (lf 53332690001951)) (lf 3277089)))) (node (node (node (node (lf 286731) (lf 3260721) (lf 286731) (lf 286731)) (node (lf 10805829783) (lf 112160655638556) (lf 10805829783) (lf 10805829783)) (node (lf 1144019321196232862) (lf 128657491050586) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 9371954918371161129118)) (node (node (lf 95118293082253) (lf 3260783) (lf 95118293082253) (lf 95118293082253)) (node (lf 8486322021408760414342) (lf 100067101294636) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436416009) (lf 8855491109851092566092) (lf 5436416009) (lf 5436416009)) (lf 9076843046387410583718)) (node (node (lf 10403111059) (lf 98965107179572) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 918833288083767348) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 139653278531684) (lf 53331750395977) (lf 53331750395977)) (lf 8855513644349823500462)) (node (node (lf 2214797321) (lf 131950724448368) (lf 2214797321) (lf 2214797321)) (node (lf 105015642841255) (lf 123157785346106) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510272585) (lf 7231799293808627335180) (lf 6510272585) (lf 6510272585)) (lf 140204310257855))) (node (node (node (lf 1597579) (lf 3162439) (lf 1597579) (lf 1597579)) (node (lf 123705863954589) (lf 8486484144393913319452) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235375299) (lf 17047535718) (lf 15235375299) (lf 15235375299)) (lf 7181492323)) (node (node (lf 385035) (lf 3219847) (lf 385035) (lf 385035)) (node (lf 128104447402121) (lf 8855355984270085161004) (lf 128104447402121) (lf 128104447402121)) (node (lf 8043708269824413548682) (lf 1008922872817385556) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 58830516477995)) (node (node (lf 117110136283283) (lf 14630838362) (lf 117110136283283) (lf 117110136283283)) (node (lf 11215841098488869093392) (lf 8855419039062914973748) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1080978823360118928) (lf 15570264100) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 16175145169)) (node (node (lf 32437539397651) (lf 123155503644696) (lf 32437539397651) (lf 32437539397651)) (node (lf 3691323417) (lf 8634085135074296856634) (lf 3691323417) (lf 3691323417)) (node (lf 1794139) (lf 7305631310497920057364) (lf 1794139) (lf 1794139)) (lf 3227913))) (node (node (node (lf 73735) (lf 3244369) (lf 73735) (lf 73735)) (node (lf 12013854883) (lf 7822194198753371848744) (lf 12013854883) (lf 12013854883)) (node (lf 954875284410613892) (lf 1053959967663112264) (lf 954875284410613892) (lf 954875284410613892)) (lf 13134604257418382180388)) (node (node (lf 1695879) (lf 10201686040) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 139649520435244) (lf 129204227498147) (lf 129204227498147)) (node (lf 112713566560397) (lf 1008923972329013334) (lf 112713566560397) (lf 112713566560397)) (lf 7315742821)) (node (node (lf 1237015) (lf 116557292929096) (lf 1237015) (lf 1237015)) (node (lf 1080961228892078224) (lf 1080962874669400116) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5704818709) (lf 7674539163777948139528) (lf 5704818709) (lf 5704818709)) (lf 1859763)) (node (node (lf 8043492070650799079562) (lf 954846691940007960) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 94905178124558541550600218) (lf 14630469704) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869909) (lf 7305631313796454940698) (lf 6241869909) (lf 6241869909)) (lf 3326231))) (node (node (node (lf 6198790635083801870468) (lf 3375461) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628540203047) (lf 128654135607336) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044291) (lf 128650914381896) (lf 127008023044291) (lf 127008023044291)) (lf 135805726957799)) (node (node (lf 14026940557) (lf 954855489039663144) (lf 14026940557) (lf 14026940557)) (node (lf 90673421238057828838834188) (lf 117659824472116) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449731143) (lf 1144040763819868250) (lf 7449731143) (lf 7449731143)) (lf 13503521126143666798638)) (node (node (lf 6715326495144419672198) (lf 119855828107354) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557187621) (lf 17047142454) (lf 3557187621) (lf 3557187621)) (node (lf 122609976631447) (lf 8781587002582412951560) (lf 122609976631447) (lf 122609976631447)) (lf 16577781975)) (node (node (lf 87971467575444) (lf 810733699665920028) (lf 87971467575444) (lf 87971467575444)) (node (lf 4094009373) (lf 119860995244116) (lf 4094009373) (lf 4094009373)) (node (lf 12913148743045081579550) (lf 7674737338654227218470) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3162407)))) (node (node (node (node (lf 548899) (lf 3277113) (lf 548899) (lf 548899)) (node (lf 12819095707) (lf 125354795368476) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 125359358771296) (lf 4765294659) (lf 4765294659)) (lf 6510338129)) (node (node (lf 112710479093893) (lf 3375473) (lf 112710479093893) (lf 112710479093893)) (node (lf 26940786663461) (lf 11543314476) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 139651667918924) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 128108608659625)) (node (node (lf 14161240211) (lf 954863185621057590) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 8412670159695316156468) (lf 12819243183) (lf 12819243183)) (node (lf 101553310987325458780586000) (lf 139653412749414) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1974385)) (node (node (lf 88520954929301) (lf 6862945483724127797272) (lf 88520954929301) (lf 88520954929301)) (node (lf 135802505322663) (lf 131953878499386) (lf 135802505322663) (lf 135802505322663)) (node (lf 5839069209) (lf 7231817308207136849932) (lf 5839069209) (lf 5839069209)) (lf 2089185))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123705863938193) (lf 1008892086491807772) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530505183301) (lf 16107110512) (lf 55530505183301) (lf 55530505183301)) (lf 15369789603)) (node (node (lf 647215) (lf 3441021) (lf 647215) (lf 647215)) (node (lf 1044931881915957384) (lf 963864886311043116) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8634058124478159274122) (lf 1144039663905570900) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 109412288167125515646877738)) (node (node (lf 99516071190661) (lf 15033524320) (lf 99516071190661) (lf 99516071190661)) (node (lf 11216124826914660876304) (lf 8634085131775761973300) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5839167571) (lf 127557308473424) (lf 5839167571) (lf 5839167571)) (lf 1085498367650955440)) (node (node (lf 85232590831888008332066826) (lf 10201530392) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120606761) (lf 8855464078357723643962) (lf 8120606761) (lf 8120606761)) (node (lf 104576584825608357357961290) (lf 7674728321559367811092) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162383))) (node (node (node (lf 1122439) (lf 3490133) (lf 1122439) (lf 1122439)) (node (lf 1017911383730471075) (lf 810740299956912168) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 1630279) (lf 119854821228616) (lf 1630279) (lf 1630279)) (lf 15369781444)) (node (node (lf 7600842271574581133446) (lf 1008889885857349639) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 129205167022243) (lf 102266661453876) (lf 129205167022243) (lf 129205167022243)) (node (lf 114362968260748) (lf 1053959968602800214) (lf 114362968260748) (lf 114362968260748)) (lf 7584194637)) (node (node (lf 84023517438318590189256710) (lf 9329115208) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959873587) (lf 1144016572147777590) (lf 3959873587) (lf 3959873587)) (node (lf 14295908500) (lf 6494001586253917896712) (lf 14295908500) (lf 14295908500)) (lf 958565)) (node (node (lf 1286173) (lf 8486484142194890063896) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 15704342600) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 7674728328156437577760) (lf 6510321741) (lf 6510321741)) (lf 3277083))) (node (node (node (lf 756688309946753158) (lf 3539301) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 88859811120685952419553286) (lf 918826688061177896) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035945575395639430) (lf 17046634568) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 135805324288167)) (node (node (lf 11879587985) (lf 11543863340) (lf 11879587985) (lf 11879587985)) (node (lf 96768634470540) (lf 126455917625396) (lf 96768634470540) (lf 96768634470540)) (node (lf 14966989007) (lf 1026943868396666976) (lf 14966989007) (lf 14966989007)) (lf 140203907735787)) (node (node (lf 7896026205551422750854) (lf 1080987064931844192) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93091568025196665124454420) (lf 918834387595395126) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653068439) (lf 666609713080860684) (lf 135804653068439) (lf 135804653068439)) (lf 1007707)) (node (node (lf 1302559) (lf 8486313007608072929308) (lf 1302559) (lf 1302559)) (node (lf 1432179320012849182) (lf 128657088397396) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 140202833862871) (lf 7674728344649111994430) (lf 140202833862871) (lf 140202833862871)) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1204357) (lf 1204357)) (node (lf 14966841503) (lf 10469965852) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 15033368672) (lf 13356277955) (lf 13356277955)) (lf 6510223393)) (node (node (lf 7526974222789667537028) (lf 3482023) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26940786663433) (lf 131952938975276) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416455883) (lf 8634040113371674230868) (lf 120410416455883) (lf 120410416455883)) (lf 1080992019110461608)) (node (node (lf 46731190542357) (lf 102263910498362) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452267) (lf 954862085102796852) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573325) (lf 139654083838064) (lf 123709085573325) (lf 123709085573325)) (lf 13577312605488510795824)) (node (node (lf 720660063086346376) (lf 100065759117336) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1107989974220161190) (lf 918836586618650682) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510256153) (lf 7305631306099873546252) (lf 6510256153) (lf 6510256153)) (lf 3187075))) (node (node (node (lf 2483200005) (lf 3244363) (lf 2483200005) (lf 2483200005)) (node (lf 1008894837821505680) (lf 1026906485001322524) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111747289283) (lf 112158239719496) (lf 117111747289283) (lf 117111747289283)) (lf 15772442819)) (node (node (lf 1302673) (lf 3383707) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 8634103141776224976940) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 1144042962440503380) (lf 42336231399437) (lf 42336231399437)) (lf 131407411765419)) (node (node (lf 117108525670533) (lf 15704612970) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030833321) (lf 8634103146174271488052) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698586323) (lf 7453115184498247565320) (lf 14698586323) (lf 14698586323)) (lf 1007715)) (node (node (lf 120407194837147) (lf 1008889885857742872) (lf 120407194837147) (lf 120407194837147)) (node (lf 1405189058061467672) (lf 1144040761672384570) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 122610245001371) (lf 999881586956861462) (lf 122610245001371) (lf 122610245001371)) (lf 3293455))) (node (node (node (lf 1122313) (lf 3490139) (lf 1122313) (lf 1122313)) (node (lf 55528894308389) (lf 8633913988392851816488) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687948871) (lf 123153356161096) (lf 56630687948871) (lf 56630687948871)) (lf 61029808136231)) (node (node (lf 3288473609) (lf 10470088732) (lf 3288473609) (lf 3288473609)) (node (lf 8633913990596238000266) (lf 8264979113515059462196) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465227) (lf 8634085152666482901082) (lf 5436465227) (lf 5436465227)) (lf 7315497005)) (node (node (lf 87421443301523) (lf 1008922873824018516) (lf 87421443301523) (lf 87421443301523)) (node (lf 12148170899) (lf 117659958689846) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 7305676339897124077576) (lf 1761367) (lf 1761367)) (lf 8121147495)) (node (node (lf 18143888187405) (lf 1026904285978066968) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466155389082) (lf 116561923440716) (lf 104466155389082) (lf 104466155389082)) (node (lf 6241755165) (lf 127554489204772) (lf 6241755165) (lf 6241755165)) (lf 3490077))) (node (node (node (lf 614411) (lf 3457383) (lf 614411) (lf 614411)) (node (lf 127004935774371) (lf 139649251606568) (lf 127004935774371) (lf 127004935774371)) (node (lf 4899528773) (lf 1144034165810479180) (lf 4899528773) (lf 4899528773)) (lf 127008828350631)) (node (node (lf 1204243) (lf 837768496066019380) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 17047126068) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 1080987063925211232) (lf 16040714443) (lf 16040714443)) (lf 131407411994831)) (node (node (lf 2214797335) (lf 1053967666190827620) (lf 2214797335) (lf 2214797335)) (node (lf 1482900) (lf 981884782378696758) (lf 1482900) (lf 1482900)) (node (lf 1108007568553951382) (lf 7010429357724455305228) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17114783983)) (node (node (lf 6375612447) (lf 100066027552796) (lf 6375612447) (lf 6375612447)) (node (lf 105015911309487) (lf 123159664394326) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245099679) (lf 1044949475913236548) (lf 122610245099679) (lf 122610245099679)) (lf 3244331))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 286725) (lf 286725)) (node (lf 6375596055) (lf 8633913981795782049820) (lf 6375596055) (lf 6375596055)) (node (lf 140200551833775) (lf 17047404630) (lf 140200551833775) (lf 140200551833775)) (node (lf 9371954918371161194702) (lf 1071984268622544976) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 1155085) (lf 3506539) (lf 1155085) (lf 1155085)) (node (lf 127005875364007) (lf 139649251999784) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416069) (lf 8855464088253328293964) (lf 5436416069) (lf 5436416069)) (lf 9076870068535266394310)) (node (node (lf 10403094675) (lf 1008905281637974068) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 1053941275965325364) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 1053967665184194660) (lf 1712209) (lf 1712209)) (lf 140203773452463)) (node (node (lf 2214797333) (lf 128651921129578) (lf 2214797333) (lf 2214797333)) (node (lf 34638307680295) (lf 12482838586) (lf 34638307680295) (lf 34638307680295)) (node (lf 5839167561) (lf 8191020978444014092300) (lf 5839167561) (lf 5839167561)) (lf 17114587327))) (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 10625473221738958618640) (lf 918820093944234012) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14161600707) (lf 17047519332) (lf 14161600707) (lf 14161600707)) (lf 1859683)) (node (node (lf 385041) (lf 3252619) (lf 385041) (lf 385041)) (node (lf 3288670217) (lf 8265060173910305767468) (lf 3288670217) (lf 3288670217)) (node (lf 120410416439491) (lf 8412724220483030745172) (lf 120410416439491) (lf 120410416439491)) (lf 1925227)) (node (node (lf 117108257235091) (lf 14228217940) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450033) (lf 8412697181293080428596) (lf 1450033) (lf 1450033)) (node (lf 132506252353681) (lf 936830094608564244) (lf 132506252353681) (lf 132506252353681)) (lf 16175194321)) (node (node (lf 87971199090824) (lf 112160387203096) (lf 87971199090824) (lf 87971199090824)) (node (lf 3691421737) (lf 1144030866067587130) (lf 3691421737) (lf 3691421737)) (node (lf 6510157849) (lf 7231817312605183361044) (lf 6510157849) (lf 6510157849)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 3490125) (lf 13221601413) (lf 13221601413)) (node (lf 2885984291) (lf 139648446693404) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 116556286296136) (lf 125907840311429) (lf 125907840311429)) (lf 13134604257418382426180)) (node (node (lf 1695883) (lf 10200743943) (lf 1695883) (lf 1695883)) (node (lf 102816082665643) (lf 1144042959756148780) (lf 102816082665643) (lf 102816082665643)) (node (lf 100344827939109294114897932) (lf 981902374564741206) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 129207784521898)) (node (node (lf 7822230218758660702340) (lf 2080903) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8855234388183685070992) (lf 8855491096656953032756) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430134419) (lf 5903633718300100444168) (lf 14430134419) (lf 14430134419)) (lf 2023635)) (node (node (lf 120409073901723) (lf 918817894920978456) (lf 120409073901723) (lf 120409073901723)) (node (lf 32439015923739) (lf 13690830920) (lf 32439015923739) (lf 32439015923739)) (node (lf 120410617757850) (lf 7674755344256643710998) (lf 120410617757850) (lf 120410617757850)) (lf 3227927))) (node (node (node (lf 79791760605869320014209030) (lf 3342687) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1368103) (lf 117659019165736) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 126451891093576) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131407277777123)) (node (node (lf 9731940489) (lf 11275395112) (lf 9731940489) (lf 9731940489)) (node (lf 33538124898341) (lf 12080185396) (lf 33538124898341) (lf 33538124898341)) (node (lf 6375989323) (lf 1026940569861783642) (lf 6375989323) (lf 6375989323)) (lf 62129856897071)) (node (node (lf 118209782161559) (lf 1008923973604081750) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550824083) (lf 128655075131446) (lf 12550824083) (lf 12550824083)) (node (lf 65427317907527) (lf 1044942874816839688) (lf 65427317907527) (lf 65427317907527)) (lf 17114783975)) (node (node (lf 88521223397517) (lf 94568469331996) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094124061) (lf 13691191372) (lf 4094124061) (lf 4094124061)) (node (lf 105784551419033653416149022) (lf 1044931881713664038) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293473)))) (node (node (node (node (lf 548875) (lf 3309873) (lf 548875) (lf 548875)) (node (lf 12819112095) (lf 116558702215196) (lf 12819112095) (lf 12819112095)) (node (lf 1144019320927797406) (lf 131956025983066) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 9371954918370892693662)) (node (node (lf 112710479126669) (lf 3285391) (lf 112710479126669) (lf 112710479126669)) (node (lf 8486322024707362447494) (lf 819749698234925100) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1663051) (lf 1053954471044661324) (lf 1663051) (lf 1663051)) (lf 9076870068535266164902)) (node (node (lf 12013723795) (lf 98965375615028) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 7896161325630509187124) (lf 7449600047) (lf 7449600047)) (node (lf 62127843418185) (lf 1053968764695822438) (lf 62127843418185) (lf 62127843418185)) (lf 9372026984762365821102)) (node (node (lf 2214797321) (lf 139654083960944) (lf 2214797321) (lf 2214797321)) (node (lf 105015642841239) (lf 125356808634426) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120967255) (lf 7453160222693544607756) (lf 8120967255) (lf 8120967255)) (lf 140203773386943))) (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 123705863954585) (lf 981870488727535644) (lf 123705863954585) (lf 123705863954585)) (node (lf 8338874188302428700867) (lf 131957099724906) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15504023779)) (node (node (lf 385031) (lf 3375485) (lf 385031) (lf 385031)) (node (lf 128104984289417) (lf 918828890037256236) (lf 128104984289417) (lf 128104984289417)) (node (lf 8634004080183119200394) (lf 1144037464882282580) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 109412288176133265261609034)) (node (node (lf 86321931657349) (lf 14630871130) (lf 86321931657349) (lf 86321931657349)) (node (lf 91882494582086001678942224) (lf 981883682867068980) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080987069898670224) (lf 792724801734443046) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16175145137)) (node (node (lf 50031738724379) (lf 125354526933016) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120623145) (lf 1008908579166224442) (lf 8120623145) (lf 8120623145)) (node (lf 51133398212635) (lf 7674566191972782178324) (lf 51133398212635) (lf 51133398212635)) (lf 3260681))) (node (node (node (lf 188423) (lf 3342673) (lf 188423) (lf 188423)) (node (lf 15235080355) (lf 7895981175048344272936) (lf 15235080355) (lf 15235080355)) (node (lf 1026932878448541828) (lf 117655797940296) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 128108474425541)) (node (node (lf 1433759) (lf 83571943997464) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 100067638165556) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724033677) (lf 1144039664039788630) (lf 114912724033677) (lf 114912724033677)) (lf 7315742797)) (node (node (lf 30238650343447) (lf 117656804573256) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466419) (lf 139650057306164) (lf 1466419) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 747672307484622856) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1728691)) (node (node (lf 8043618172539944263818) (lf 1144030863785885720) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 94905178115550791936065562) (lf 15033172040) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241869901) (lf 999883785980117018) (lf 6241869901) (lf 6241869901)) (lf 3162395))) (node (node (node (lf 684626317392527492) (lf 3391845) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88858040197222780681601030) (lf 131952670539816) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023109831) (lf 139653681070152) (lf 127008023109831) (lf 127008023109831)) (lf 131407277777095)) (node (node (lf 10805715081) (lf 139649251344395) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292621) (lf 119858847760436) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 1053962167626055770) (lf 7449862223) (lf 7449862223)) (lf 13503521126143398363182)) (node (node (lf 7895918115861830975622) (lf 119856096542810) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074917) (lf 954863182198407222) (lf 4094074917) (lf 4094074917)) (node (lf 118211661586583) (lf 5534689831825006821388) (lf 118211661586583) (lf 118211661586583)) (lf 16577781943)) (node (node (lf 87971467575436) (lf 7822230220953321111580) (lf 87971467575436) (lf 87971467575436)) (node (lf 1564735) (lf 123159530176596) (lf 1564735) (lf 1564735)) (node (lf 123710025195735) (lf 1044942877098541098) (lf 123710025195735) (lf 123710025195735)) (lf 3211559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309881) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966579355) (lf 126454307012636) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 126458870415456) (lf 5033730115) (lf 5033730115)) (lf 6510338081)) (node (node (lf 112711552835717) (lf 3408241) (lf 112711552835717) (lf 112711552835717)) (node (lf 2751782949) (lf 116559775957036) (lf 2751782949) (lf 2751782949)) (node (lf 99740291233317385855918090) (lf 8265105231896812109908) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 132506789404841)) (node (node (lf 7748434236364146507923) (lf 1053942377423388726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 8486457135990288580660) (lf 16040468655) (lf 16040468655)) (node (lf 101553901283135817486237712) (lf 1080992561483350122) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 62129856716849)) (node (node (lf 84122774184073) (lf 92369177608216) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505322647) (lf 12483231802) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120885273) (lf 7305604284502109274124) (lf 8120885273) (lf 8120885273)) (lf 1974497))) (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 123705863905425) (lf 1144037461124186140) (lf 123705863905425) (lf 123705863905425)) (node (lf 55531042054213) (lf 17047617648) (lf 55531042054213) (lf 55531042054213)) (lf 15772475619)) (node (node (lf 81605370723245044590002182) (lf 3473789) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 127554691580040) (lf 981879284820557868) (lf 127554691580040) (lf 127554691580040)) (node (lf 1679437) (lf 1035944470581657684) (lf 1679437) (lf 1679437)) (lf 109412288176132714901618730)) (node (node (lf 117108257235077) (lf 15301927012) (lf 117108257235077) (lf 117108257235077)) (node (lf 97318524526761) (lf 8855446060660679245876) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107603027) (lf 5460866824533992112136) (lf 6107603027) (lf 6107603027)) (lf 958563)) (node (node (lf 85232590957989897410068490) (lf 17046896664) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120606745) (lf 1026922977675739194) (lf 8120606745) (lf 8120606745)) (node (lf 104576584825608357357961242) (lf 1044943975133790228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211535))) (node (node (node (lf 1237127) (lf 3359067) (lf 1237127) (lf 1237127)) (node (lf 29140078338083) (lf 100066832859176) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630151028807) (lf 139652607197256) (lf 56630151028807) (lf 56630151028807)) (lf 15571132612)) (node (node (lf 1187857) (lf 1008889888475185176) (lf 1187857) (lf 1187857)) (node (lf 6862972516324592599178) (lf 837768491569725492) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713499443340) (lf 1080981566367072342) (lf 112713499443340) (lf 112713499443340)) (lf 7584194605)) (node (node (lf 84023517546404981246148614) (lf 112159515148364) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282405043) (lf 12214403126) (lf 12282405043) (lf 12282405043)) (node (lf 117112082825364) (lf 7305658325498614562824) (lf 117112082825364) (lf 117112082825364)) (lf 958549)) (node (node (lf 18143888236565) (lf 981868289704280088) (lf 18143888236565) (lf 18143888236565)) (node (lf 102816351084699) (lf 16107044936) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321693) (lf 8191237162221244547104) (lf 6510321693) (lf 6510321693)) (lf 3293467))) (node (node (node (lf 106507) (lf 3359079) (lf 106507) (lf 106507)) (node (lf 88859811120685952352403462) (lf 1008898681950765096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575865442438) (lf 954875279242330188) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 128108608413863)) (node (node (lf 14027071633) (lf 963864887586111532) (lf 14027071633) (lf 14027071633)) (node (lf 11611226252) (lf 128654940913716) (lf 11611226252) (lf 11611226252)) (node (lf 16040730831) (lf 1144039664710877280) (lf 16040730831) (lf 16040730831)) (lf 132507192090831)) (node (node (lf 1253401) (lf 123154631426144) (lf 1253401) (lf 1253401)) (node (lf 1482930) (lf 8265096208204882935862) (lf 1482930) (lf 1482930)) (node (lf 135804116066455) (lf 6124985642184786214924) (lf 135804116066455) (lf 135804116066455)) (lf 1007675)) (node (node (lf 2214846491) (lf 8633886960198017777692) (lf 2214846491) (lf 2214846491)) (node (lf 1432179320012783646) (lf 131955623329876) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 123710025162911) (lf 7674737351848366751806) (lf 123710025162911) (lf 123710025162911)) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3162431) (lf 1335429) (lf 1335429)) (node (lf 8191210140627843104918) (lf 17046929436) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 17047486560) (lf 13624713411) (lf 13624713411)) (lf 12986944728738600452128)) (node (node (lf 7527046280383705464964) (lf 3359091) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 2751782921) (lf 11543707692) (lf 2751782921) (lf 2751782921)) (node (lf 129206509478091) (lf 8855401042256591503444) (lf 129206509478091) (lf 129206509478091)) (lf 1080992019110461608)) (node (node (lf 46732801155093) (lf 1105992) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226791) (lf 1144030865664933940) (lf 12819226791) (lf 12819226791)) (node (lf 132505178595533) (lf 666609718516678668) (lf 132505178595533) (lf 132505178595533)) (lf 1657386792527724592)) (node (node (lf 720660063086346376) (lf 819738699897421848) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1107989974220161174) (lf 7896161328929044070458) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120868937) (lf 7453250294686092181516) (lf 8120868937) (lf 8120868937)) (lf 3195139))) (node (node (node (lf 9463472261) (lf 3342667) (lf 9463472261) (lf 9463472261)) (node (lf 1008894837821472912) (lf 1144039660147474460) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125907840311491) (lf 963886874261880904) (lf 125907840311491) (lf 125907840311491)) (lf 15772442787)) (node (node (lf 1433745) (lf 9060286475) (lf 1433745) (lf 1433745)) (node (lf 90067113590792198824411146) (lf 1026915281094344748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 1080980466855444564) (lf 44535388872717) (lf 44535388872717)) (lf 129207851638955)) (node (node (lf 117110136348821) (lf 983047) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030833297) (lf 8855464075059188760628) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916739) (lf 5534689829625983565832) (lf 14295916739) (lf 14295916739)) (lf 811091)) (node (node (lf 102814874558611) (lf 1026904284635660312) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 1053944575440011322) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 7674593214670058078230) (lf 120410684874907) (lf 120410684874907)) (lf 3326223))) (node (node (node (lf 79790579942186610048679940) (lf 3539291) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 29140078338053) (lf 837761897721184296) (lf 29140078338053) (lf 29140078338053)) (node (lf 98530627489893313900199942) (lf 139653009899592) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 65427854647335)) (node (node (lf 5435957257) (lf 10470121500) (lf 5435957257) (lf 5435957257)) (node (lf 8633913991695749628042) (lf 8412553066105004310580) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465223) (lf 1008926171352268890) (lf 5436465223) (lf 5436465223)) (lf 1957999)) (node (node (lf 100615582834835) (lf 1008922874092453972) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550856883) (lf 119858981978166) (lf 12550856883) (lf 12550856883)) (node (lf 6376054855) (lf 7674611221371986198536) (lf 6376054855) (lf 6376054855)) (lf 8121147479)) (node (node (lf 85837127663781805736280084) (lf 1035911485232824344) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 102816283967642) (lf 119860458373196) (lf 102816283967642) (lf 102816283967642)) (node (lf 1826911) (lf 127555160375332) (lf 1826911) (lf 1826911)) (lf 3522845))) (node (node (node (lf 1155211) (lf 3359083) (lf 1155211) (lf 1155211)) (node (lf 100617059377319) (lf 918826691014000680) (lf 100617059377319) (lf 100617059377319)) (node (lf 40136939708425) (lf 8634085144969901506636) (lf 40136939708425) (lf 40136939708425)) (lf 135805726941383)) (node (node (lf 1543675923) (lf 12080701492) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 954862082686779444) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 139653010096224) (lf 14966972615) (lf 14966972615)) (lf 131407411994799)) (node (node (lf 2214797335) (lf 1080989263955099748) (lf 2214797335) (lf 2214797335)) (node (lf 1499191) (lf 1008906380142968886) (lf 1499191) (lf 1499191)) (node (lf 1108003719927611542) (lf 7231790286609372577804) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17114783967)) (node (node (lf 2080595991) (lf 102265050841116) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309471) (lf 125358687682646) (lf 105015911309471) (lf 105015911309471)) (node (lf 140202699612367) (lf 1044949476047454278) (lf 140202699612367) (lf 140202699612367)) (lf 3260715))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 548869) (lf 548869)) (node (lf 6375858207) (lf 837755300651417628) (lf 6375858207) (lf 6375858207)) (node (lf 140200551833759) (lf 123159932829786) (lf 140200551833759) (lf 140200551833759)) (lf 8265145767599913156766)) (node (node (lf 42334217805837) (lf 3162479) (lf 42334217805837) (lf 42334217805837)) (node (lf 6715398561535624495238) (lf 98967589650476) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120437257) (lf 1026932873280389196) (lf 44535120437257) (lf 44535120437257)) (lf 9076870068535266394278)) (node (node (lf 12013707411) (lf 1026919680147488820) (lf 12013707411) (lf 12013707411)) (node (lf 7449468971) (lf 98964100153396) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412361) (lf 1080989262948466788) (lf 53331750412361) (lf 53331750412361)) (lf 9372026984762366017742)) (node (node (lf 1677893641) (lf 128652189565034) (lf 1677893641) (lf 1677893641)) (node (lf 34638307581975) (lf 116560715481146) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120885333) (lf 1044916486805815308) (lf 8120885333) (lf 8120885333)) (lf 140204310388959))) (node (node (node (lf 1204363) (lf 3547567) (lf 1204363) (lf 1204363)) (node (lf 10625756950164884619280) (lf 954848890963263516) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15235342531) (lf 128658296356966) (lf 15235342531) (lf 15235342531)) (lf 6913040483)) (node (node (lf 647185) (lf 3449251) (lf 647185) (lf 647185)) (node (lf 97318121824393) (lf 8412634126500250615852) (lf 97318121824393) (lf 97318121824393)) (node (lf 129207314800843) (lf 8634085149367948017748) (lf 129207314800843) (lf 129207314800843)) (lf 59930564976683)) (node (node (lf 99516339626131) (lf 14362402902) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695672361) (lf 8486484157588052852788) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080987069898670284) (lf 999880489391865876) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16175194289)) (node (node (lf 1269787) (lf 116558433779736) (lf 1269787) (lf 1269787)) (node (lf 3691421721) (lf 981886981401952314) (lf 3691421721) (lf 3691421721)) (node (lf 8120967193) (lf 7305604288900155785236) (lf 8120967193) (lf 8120967193)) (lf 3178761))) (node (node (node (lf 13221666949) (lf 3178833) (lf 13221666949) (lf 13221666949)) (node (lf 2886000675) (lf 94569274638376) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 139652204494920) (lf 125908377182341) (lf 125908377182341)) (lf 13134604257418382426148)) (node (node (lf 1302663) (lf 10201653272) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 1080958476622889004) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724082885) (lf 1144034166481567830) (lf 114912724082885) (lf 114912724082885)) (lf 1071985919098699946)) (node (node (lf 7822230220957683957892) (lf 2080907) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1080961229026328720) (lf 1053941276905127988) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698569923) (lf 5903651732698609958920) (lf 14698569923) (lf 14698569923)) (lf 2023603)) (node (node (lf 120409073868947) (lf 7896161310237346398232) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550665770) (lf 14227767368) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 999919527894007962) (lf 1071984264730230806) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277079))) (node (node (node (lf 92919001325701) (lf 3408225) (lf 92919001325701) (lf 92919001325701)) (node (lf 56628003282983) (lf 123156577386536) (lf 56628003282983) (lf 56628003282983)) (node (lf 118211393151171) (lf 139653412601928) (lf 118211393151171) (lf 118211393151171)) (lf 128108608643271)) (node (node (lf 10805715085) (lf 11274616843) (lf 10805715085) (lf 10805715085)) (node (lf 33538393350181) (lf 112162266251316) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449731147) (lf 1144039664308224090) (lf 7449731147) (lf 7449731147)) (lf 61030076833839)) (node (node (lf 118209782145171) (lf 117657073287254) (lf 118209782145171) (lf 118209782145171)) (node (lf 6863008549520194945170) (lf 131953610063926) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232641372183) (lf 1044943974328483848) (lf 52232641372183) (lf 52232641372183)) (lf 17114783959)) (node (node (lf 86322065875085) (lf 774704905868115996) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094074925) (lf 17047322700) (lf 4094074925) (lf 4094074925)) (node (lf 12913153249393756454942) (lf 7674701309857208188966) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195173)))) (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (node (lf 14966595743) (lf 119857237147676) (lf 14966595743) (lf 14966595743)) (node (lf 9371806279240076607646) (lf 14630715482) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 9371950412022486253726)) (node (node (lf 112711552868493) (lf 3309935) (lf 112711552868493) (lf 112711552868493)) (node (lf 8486322024707295297670) (lf 102266124582956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 1144042961903632460) (lf 58829979623499) (lf 58829979623499)) (lf 9076870067985174806694)) (node (node (lf 14161207443) (lf 12214919222) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 8043735278220454035508) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192781) (lf 1080990362460094566) (lf 62128917192781) (lf 62128917192781)) (lf 9372026984762097385646)) (node (node (lf 270361) (lf 17046790264) (lf 270361) (lf 270361)) (node (lf 100617327796375) (lf 126456320278586) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510272537) (lf 7674521151578461880332) (lf 6510272537) (lf 6510272537)) (lf 1148553160883421374))) (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 88521223381137) (lf 8412724189696705167388) (lf 88521223381137) (lf 88521223381137)) (node (lf 1613893) (lf 15704457322) (lf 1613893) (lf 1613893)) (lf 15772459235)) (node (node (lf 385055) (lf 3391869) (lf 385055) (lf 385055)) (node (lf 96768366002312) (lf 1144026467081486380) (lf 96768366002312) (lf 96768366002312)) (node (lf 8634058124478226456714) (lf 8855464092651374805076) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 109412288176133265261609002)) (node (node (lf 99516339658901) (lf 15033171975) (lf 99516339658901) (lf 99516339658901)) (node (lf 11216124826914795126800) (lf 1144034164199866420) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1080987069898653840) (lf 936845487368699952) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 132506789224625)) (node (node (lf 50031738740763) (lf 126454038577176) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120623129) (lf 1144037463137452090) (lf 8120623129) (lf 8120623129)) (node (lf 52232909840411) (lf 8191075026037589147668) (lf 52232909840411) (lf 52232909840411)) (lf 3293449))) (node (node (node (lf 319495) (lf 3375445) (lf 319495) (lf 319495)) (node (lf 12013887651) (lf 774711502937882664) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276495052932) (lf 1035947767908483144) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 127558718603460)) (node (node (lf 1695903) (lf 954846692946640920) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 819754093060210740) (lf 102816082649251) (lf 102816082649251)) (node (lf 114362968260804) (lf 1035945570093285462) (lf 114362968260804) (lf 114362968260804)) (lf 7315742765)) (node (node (lf 47832447000599) (lf 123154362794056) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 102266795671606) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 792708304429416456) (lf 117112149942421) (lf 117112149942421)) (lf 135255098540210)) (node (node (lf 8043618171440365453450) (lf 8265105198911463276568) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911276715) (lf 15301640264) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241869853) (lf 1044942876024799258) (lf 6241869853) (lf 6241869853)) (lf 3195163))) (node (node (node (lf 756683911430455428) (lf 3424613) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 88859811084653856798556166) (lf 11275272232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 963883583311200390) (lf 131949449314376) (lf 963883583311200390) (lf 963883583311200390)) (lf 131407277777063)) (node (node (lf 11879456905) (lf 810742500255236140) (lf 11879456905) (lf 11879456905)) (node (lf 96768634470540) (lf 123157382692916) (lf 96768634470540) (lf 96768634470540)) (node (lf 14027448523) (lf 1144042962843156570) (lf 14027448523) (lf 14027448523)) (lf 13503516619794991923246)) (node (node (lf 7896026202252887867526) (lf 139652607197191) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3557072917) (lf 1008906378532159542) (lf 3557072917) (lf 3557072917)) (node (lf 135804653068487) (lf 5682263784414951669772) (lf 135804653068487) (lf 135804653068487)) (lf 16577650871)) (node (node (lf 86321998758028) (lf 8264952078723155656732) (lf 86321998758028) (lf 86321998758028)) (node (lf 11732412989545260630046) (lf 125358553464916) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025195727) (lf 7674737340853250474026) (lf 123710025195727) (lf 123710025195727)) (lf 3227943)))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 1106053) (lf 1106053)) (node (lf 12819095703) (lf 128653330300956) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 128657893703776) (lf 5033746499) (lf 5033746499)) (lf 53332689952801)) (node (node (lf 112711552966797) (lf 3441009) (lf 112711552966797) (lf 112711552966797)) (node (lf 22542605918217) (lf 123156845821996) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 8412679184486756958292) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 132506789388457)) (node (node (lf 1220629) (lf 12483387450) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 8634031088580233429044) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298487312) (lf 1144046262451830890) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1657386792662171728)) (node (node (lf 88520954929289) (lf 98966247473176) (lf 88520954929289) (lf 88520954929289)) (node (lf 135801968320663) (lf 17047175226) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510256201) (lf 7453178237092054122508) (lf 6510256201) (lf 6510256201)) (lf 17047617760))) (node (node (node (lf 2483101701) (lf 3162443) (lf 2483101701) (lf 2483101701)) (node (lf 725166411895472272) (lf 8486529180390187106332) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 55531042086981) (lf 2080888) (lf 55531042086981) (lf 55531042086981)) (lf 15504007363)) (node (node (lf 1187979) (lf 3506557) (lf 1187979) (lf 1187979)) (node (lf 127555161366664) (lf 8634085127377715462188) (lf 127555161366664) (lf 127555161366664)) (node (lf 44535388921925) (lf 1144040763417215060) (lf 44535388921925) (lf 44535388921925)) (lf 131407411962059)) (node (node (lf 117110136316053) (lf 15301959780) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849709) (lf 1008905280631341108) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107619411) (lf 5682227753418909384712) (lf 6107619411) (lf 6107619411)) (lf 958547)) (node (node (lf 87421711769747) (lf 954846689523990552) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120508441) (lf 1144039662160740410) (lf 8120508441) (lf 8120508441)) (node (lf 104576584816600607743361050) (lf 7674755343157132083220) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244303))) (node (node (node (lf 1368199) (lf 3440987) (lf 1368199) (lf 1368199)) (node (lf 29140078370853) (lf 819747495990444072) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687899719) (lf 1026943867054456904) (lf 56630687899719) (lf 56630687899719)) (lf 1892455)) (node (node (lf 1140957193) (lf 1008889885857349643) (lf 1140957193) (lf 1140957193)) (node (lf 8633859947400709554314) (lf 7822257255745224917044) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114362968211596) (lf 1144046261109653590) (lf 114362968211596) (lf 114362968211596)) (lf 7315693645)) (node (node (lf 84023517546408279848181766) (lf 963886877550231636) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550840499) (lf 112162400469046) (lf 12550840499) (lf 12550840499)) (node (lf 117112082825364) (lf 7674593206973476683784) (lf 117112082825364) (lf 117112082825364)) (lf 958517)) (node (node (lf 18143888236557) (lf 8412724187497681911832) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155454634) (lf 983112) (lf 104466155454634) (lf 104466155454634)) (node (lf 6241820749) (lf 792724797103849508) (lf 6241820749) (lf 6241820749)) (lf 3326235))) (node (node (node (lf 221195) (lf 3408231) (lf 221195) (lf 221195)) (node (lf 96218610196643) (lf 1053934678895558696) (lf 96218610196643) (lf 96218610196643)) (node (lf 8486466157489704943750) (lf 963882478497087564) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131407143526599)) (node (node (lf 14027202705) (lf 94567329103916) (lf 14027202705) (lf 14027202705)) (node (lf 11812577420) (lf 131953475846196) (lf 11812577420) (lf 11812577420)) (node (lf 13893198023) (lf 1035951067651424352) (lf 13893198023) (lf 13893198023)) (lf 132507192090799)) (node (node (lf 1677910037) (lf 139653010219104) (lf 1677910037) (lf 1677910037)) (node (lf 12148162708) (lf 1144030865799151670) (lf 12148162708) (lf 12148162708)) (node (lf 1108007568553951430) (lf 6272559594774731063308) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 892989)) (node (node (lf 2214846487) (lf 8855247889082935050268) (lf 2214846487) (lf 2214846487)) (node (lf 1432179319744348190) (lf 14228062292) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 122610245099727) (lf 1044943978355015748) (lf 122610245099727) (lf 122610245099727)) (lf 3162411)))) (node (node (node (node (lf 1597573) (lf 3244351) (lf 1597573) (lf 1597573)) (node (lf 1318945) (lf 1026906483658915868) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 128658162139236) (lf 14161584323) (lf 14161584323)) (lf 123710025113761)) (node (node (lf 7527046286980775231620) (lf 3424627) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288670245) (lf 17047060524) (lf 3288670245) (lf 3288670245)) (node (lf 120410282221763) (lf 963886876543598676) (lf 120410282221763) (lf 120410282221763)) (lf 128108541542568)) (node (node (lf 46732801187861) (lf 1138760) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452263) (lf 8265105214304626065460) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353741) (lf 666609718919331852) (lf 132506252353741) (lf 132506252353741)) (lf 16175194345)) (node (node (lf 87971199107220) (lf 8264961083723387158552) (lf 87971199107220) (lf 87971199107220)) (node (lf 1107986125593821334) (lf 8265096210403906191418) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5704851481) (lf 7674638245168773726220) (lf 5704851481) (lf 5704851481)) (lf 3227907))) (node (node (node (lf 10000343173) (lf 3375437) (lf 10000343173) (lf 10000343173)) (node (lf 1008894837687255184) (lf 1053928082765594652) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 125908377182403) (lf 1008922871206674504) (lf 125908377182403) (lf 125908377182403)) (lf 8634112179769926238370)) (node (node (lf 1695889) (lf 702645113813434392) (lf 1695889) (lf 1695889)) (node (lf 90068884478223274941366282) (lf 1035922480349102124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947140) (lf 1144046260975435860) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 130857656139978)) (node (node (lf 117110136283269) (lf 1106040) (lf 117110136283269) (lf 117110136283269)) (node (lf 132503030800529) (lf 1026919679140855860) (lf 132503030800529) (lf 132503030800529)) (node (lf 14295916691) (lf 5682263782215928414216) (lf 14295916691) (lf 14295916691)) (lf 811059)) (node (node (lf 120407060603027) (lf 1053925882802536472) (lf 120407060603027) (lf 120407060603027)) (node (lf 33539064422427) (lf 1144042960695672890) (lf 33539064422427) (lf 33539064422427)) (node (lf 122060489244874) (lf 7674701301061115166742) (lf 122060489244874) (lf 122060489244874)) (lf 3522835))) (node (node (node (lf 79791760533807327459983364) (lf 3162463) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 55528894341157) (lf 11274879016) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 1053967664244621384) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13208400242012121219142)) (node (node (lf 3288604689) (lf 954848891969896476) (lf 3288604689) (lf 3288604689)) (node (lf 1417261) (lf 8633913994989921583156) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 1144037465284935770) (lf 6376005711) (lf 6376005711)) (lf 62129856929895)) (node (node (lf 118207768879251) (lf 116557561659476) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388643) (lf 123157516910646) (lf 12282388643) (lf 12282388643)) (node (lf 6376054807) (lf 1044931879700398088) (lf 6376054807) (lf 6376054807)) (lf 7986798679)) (node (node (lf 85837127663781805736280076) (lf 1053925883742339096) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 855786745484361882) (lf 123158993305676) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690034775) (lf 936856480001851428) (lf 53332690034775) (lf 53332690034775)) (lf 3178785))) (node (node (node (lf 1269899) (lf 3391851) (lf 1269899) (lf 1269899)) (node (lf 127005338443943) (lf 954855488033030184) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416071) (lf 1008918474770874444) (lf 5436416071) (lf 5436416071)) (lf 135805726941351)) (node (node (lf 1812127763) (lf 12080734260) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 963869282075738164) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 1035953266674679908) (lf 16040714439) (lf 16040714439)) (lf 140203773485263)) (node (node (lf 1677910025) (lf 125353654681700) (lf 1677910025) (lf 1677910025)) (node (lf 4228309031) (lf 1053942376416755766) (lf 4228309031) (lf 4228309031)) (node (lf 1108007568553853078) (lf 7305577262904345001996) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17114783935)) (node (node (lf 4228112411) (lf 7822257242551085383708) (lf 4228112411) (lf 4228112411)) (node (lf 140200551866551) (lf 128657222615126) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202699612319) (lf 8781587036667273412678) (lf 140202699612319) (lf 140202699612319)) (lf 3309867))))))
set_option maxRecDepth 524288 in
private def p35077 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc2402787ee8fe70e0c3f947ef83fe0f0c74f83f90fde229440f483d904a20f23e6c8a90f993dae03f82151eb53da6017801b089d01be029806e9ecf082c0694f658a023cfa77acef5058138860408e208b630c6c38845ad8b6216b471147b989fa1a3a05ac7b901693d8e0778023003a3d5a7b0c0f71ebf13c40694f5d8a66388a7adc0f71eb313cc0694f57855a01ba7aac7150a293d4e03c8ee89ea320ac3d34f4f8f9e20b2780c0571e013c0e78182269e4b105c7924f4d8096062c14e805d000a09b2765cecb01693d2e1818e9e9e93176c7114f4781ee3d0a675cceb08ae31527a2c82d107322ac41c4f4381020c3c06944af810612ba7a0c29d0f67012c05a87b311521e9c03080051e393b3619e80d2905f02d476681528f6f02d43d987b7115222943d3882f00be001c22e44b3810612ca71fce3f0a313cfe02b831101a53ce60ff80771e713cf630885189e770e1c3f94f3981fe3cde1c38ee89e6b1b7c6364f338c2217a2797c4db0096105c7974f3180963cbe240845e9e533ca405a4f2d908e1452795c71306613a9e75380b49e531edc3d580608f7b1ef405a4f27809605e40a94f258d52125a791c7ab10953c86170832a9e3f1ecc05a4f1d9d4609ba75bceb701693c6e39783489e33012c14b803700b93c5e3d58808913322640324f1582f2036414d82fd0fe53c4e05d80cd0dda3abe38983488fe7012c76c88630fe609b400780051d5d3b6602587af0f923b62765cecb04e53c4605a83f71d6f1ee4410c88d10413ace05a8eb3044d1e7600a80b51d6e1e723ffc8630ffd20a64528828906b209441a4f0f8e460d223dac7b501693ae61e180b51d7206c2776ceed04493c3607f8150857b0f0c15e4f0b8b9214dc2ef85b49e130c4c2054f0780f20af2782c20903e13c0e76787e09e0319d423a4e6786220a1a3ddc7bb01691fde3fb8e6706553bfe13e839a9dfb0a041cd4efb832e01c277cc4f501a53bde01f80708fd703943f54ef5816a3adc3fc4ef391521fda778c2470cb609d2777c8a50fdd3bb63f087ab914a1eaa775c17904493ba602680b51d9a056240bc8bb102d3b9e20e84d69dcb1fe476b832c9d373a6c1964e238e821de4711889c9d53191c3a08ea910d53b7645587f89d973b2c3f74ec7809e3b723f5c07d007a02623d1c03d007e07ba3cdc7eb0fe61e6c3d187a710663b1a771c7b701693b1e76380609dc322944174edf8fe6218c4194edd848e09ba76dc4170ace119272ec17f1d851f1601f8e5c8f43013406d82a502fe02d43d987b70f361e843d387c51db301740018150865f0cbc05a4ed79156201a76ac0831da713bc0694ed19d9a02d2764cec901693b3e45287c49d3b037c74e4ecd8f8a3b2e45287b69d931ee472c8150865f1eec197880d8f462032763c00708bd1f0645487c09d8b013401b80d902f23b0e02e8899816a22643d347d3911a1f4a755ceab0fd53b060fe81509d7f014c0364ebd91521faa035c05300d51f3e45587ce905722a44154ebb816a3ae63e78eb791561ed2753cea70f753ad6027829904da08943f588a90fbd3ace44c87de839b01fc0e64eb1820605aa3e3c7c7111a1fc2757c15100ba3ab63e08eab91521e9a754c8bb11393a860408ea09c93020c724403b86de00ec1304ea784da3a963d187f290ff22c443f4ea38fe602d43d187ba9d430c6416c41d180fe074274fc24704d9074608581d09d3b0cac74dc0b5100a226645487b280e3014c03847a58f4a2262718c0411c613a6603f81d09d2f13f43074e95849609343a74e9382ca0e7a0eec1ad03b93a46097886786aa0dda30ec7790c3a219c4574e8f86ae0dda433c8b110cd3a361178e8b826207aa744c5391d0f04c42a94e8586ae04dc1bb489f913e1d02428c8a710a13a0e42d88691031215645d88549d031d0442b88a7113d39fe1ec83db06c60b5a407c8a7101d39f6046823303d939ee128831b05ad39e618c82d49cef0c5c16b4e758882133a297c4a3099d149e29380bf0a5d39ce00d802f089539c62b88569022938e62118e389cdf020c27b8423096539b60c98e6b82060502734c7eb1ccf22a44024e6589fa08642b886069cc722a440e4e6188fe359a72fc05908e21dac2374e5d80a603b40cc806c9cb720c472cc88d0f8d395e23886718cce19c43a74e5586ae0dd2729c0c5019600ca728c6d11c9f1d4c3258e4d8ef221bc45388b28af31dac2bc805909ee11c2725c05909ee11ba724c4f90965391e28080d290bf1d0c3a4857a8a2f136c28b423f9152217a11cc23f017608e2722c61f09e614b2721c0cd0475390607983469c7f20ac45488469c7b1d9434c4e3b862a1c3a71cc08309ee12aa2bfc57f0e8a15e271bc20f046d38ae041841d1c5538d6278860980b2106c23846058c12033c3024e3389e214b2718c05301e201ba717c20f0c3e13cc3054e2d80a603c40364e2b898e13bc2554e2989e211ba713c5cd0ee6123c36685b31c4b1de442a8e23917622b2710c31b05b1387e12482d490db22c443642e985d21de4400889b116938763a6874505020e7a70dc7730b9a123c2db4e198d02384a70bc5c90b69385629e853f0065384e1248317051d38462e487730bbe14dc2d94e0f8da6174c25f4bfb97f616342c88bcc97f72f242d18bfa9c1b16345af4e0b9806306c704c58b17ad381e286851118fd) (ReplayFast.packedGroup 6 0x3d467a88060a05f083c07a8f58a05b01342b388b11cb60562815c2ff07dd40a631a86be87f30bfc1fc5027807211f422f90259ea2017a811c03d0135408618a872909ea1c2a80fc10b1ee940762fb901b8a8216fa80cc2110216072280bc38102a140561a083470e460ad27f6c0ef00823fb2809c203070e0542808c1a502d5403e0e481cd022616fa772c2e1048a3b92806c7a700c13a9e03b804f061207fc7534ffd9ffa1fc2805c55f02b140262ad85e89ef718f47bd467d8cee19f43a75007870e3e02802c313068d109e21384250e9d400e41a845c9d7301e41828eb89deb01e418283c31de9400676e82c09fff3e5c1e34ffd90c217a27fdc29d1e953fe678f844a9fef13c42384ff58fe23fce41083f69fe314e42a84fef911a215c2d94fed855a01ba7f5c5350b653fa61218f191d5609b27f3c4ff08e13f961aa83749e3703dc78d4fe380aa085c0694fe18f62213428c4fdf843205aa7eec38302a13f6e00c806e9fb318bc3274fd790460fda7eac3150e460d127e9c29100dd0fd641083f49fa30dfc7a54f6780aa3d9a7c4cf890a313f3e2d581b49f9b102c7e5c40d06ba0f727e4c31304363d6a723c21b1c8d05260a18149020e0dd27e3c70f0e1a3f1631a86c49f87186c2894fc181de3afa7dfc6f501a53ef641287f49f77040c0b94f7d842e01547be4fb98cae11c27dbc16d005e11ba7dac01b1d7d3ea62808fa89f5713f47d54fb3883611ba723c3211c8d3eb627e8fac9f631f1c1394f239e46144a7d7c7150dd53eb62b884749f57106c7d14fa98f1a3e527d3c3831d813e961a883c68d3b1c4c34e4fa38ae211ba7d0c4f10a513e7e018844c9f3721a43de87a7106a3e6a7cec48b00c93e6e030800708b93e662b381589e5b21a47964f9790361d027cac3210e1d3e4e1be84089f23106c23b4f8f8f1a183a7c6c7ab00c13e2e27f86089f13184411e4f878826117a7c2c2171f07040c0b54ee585f63b9415f4f6186421e0c2054f578f1a0c842064f4d87063ce67a587c71d813cc61de84089e4f106c2264f258836113a3fbc07905c209143fb4f1f8842107c3a74f1d80ba3ab47604f15908a22ba789c29904d93bc60bc8ec087431dbc1cd439987321d1c1d04edb9dbe117a765c8211f013b162768f129d6b037c75a47f785f61fda730c04f1e39395e0278eca9c2f016472b4e0f81b23d323cdc0510f35382e0fb8ec48af315e42bd42bd80f20af245dc2ff066122e603d8f24916f13b42f548b586123ce2459c0511de122c62728eda915b2fec70548ab80b23d5a454c0591ec1229e0fb8f26914b07dc78a489f89ba3cc244dc48b1cc10186025806080bb012c02e40638096018a02fc04b00bd019602580648d6b1dc435a46b18ee21ac2359c7710d651abe3b886ae8d5b1dc435645b38ee616ca324c7530c9106c603b81b084db013c13642bf80f20afa0d9c077036506d603b81b488c30144230445f80a2117a249c07b09251176028845c88cb0144232446380a2118a138c04f04e109d6027827484df013c1374273809e09ca0acc04d02b1054e026815282ab01340aa4157809a055a0a8c04d02a1124603d8490892b01ec24a48918a1e383a1b9c75706e515363aa854c858301e4160449780f6125a1e3c775078d16de3b985b68b6b1dcc2da488f8ee6385a1e6c77507990f2e3ba83ca87931dd41e4464b8ea6192a322c7530c89191e3a98646911b229c44f4879914e21e2437c8a710dd221e45888ac802b229400a4811914a2042434c8a91e3d1e664548798906f22a44434827915220da080c8270201206e413881a9007209c40147dd904e1f7242dc86910b5214e4348852908b21a442247db90d21f6a441c89b110521ee44d887a9087226c4214871913621c23cfc8bb0f3d21f645d887c90eb22ec43a4825904a2242432c82510c92136412884c90c7218c447481590c620523f4c8630fd1218644688609027223440947e3911a1f8a3f3c8ab0fcd1de645c8778915f22dc3bc48ad915e1de2451c8ad0ef1228645a8778913b22cc3bc474191461d023dfc8a10e811e7e44e874082031efc08040158f3e00523ccc79900293bb606c804b1dd93e061e181ff060a0fba7a5c04f1e953b0607f804d1d813c062788f009ccf015c7334f0b8ee63c2a73dc0811cf539de0408e769cf3020473c4e2980b238a2719c0f11c65391607a8e448957020c255409f80fa027a04ec07d0139386602b8e18850f015c14344ad810612b2258c08309610a3e02b828e8517015c145428980ae0a22146c05705190b7604082dc85ab020416a42d781020b5a16cc08105b1387e0408e1e85b7020416d447180b211c20b5c05502d505c602a817082e701540b9407380a601ca04dc07d0135026603e809882df01540b7416d80aa05b20e5c07f0395072603f81c8839f01fc0e7447380b211ca23ac05908e911be02c846e9c97108c7254e1380ae384a7bfc7910c193df61908ef89ddb3bb402e47f78fee0afa758c20b00aa064c7584f7b8c7600ca40ec7a7115220741fb4f7984621e5a400c89b10013dde31786c49eeb0154105819702d53dce17f8f7181be0caa76bc37f0fdd1fe676b87f880db01540cb80ed00d93c360ff804f070e3c3275bc021005e11c21fcceb707f111de02c84769edf3b3c40f4f6d8c16183474fc5410b89208e43188228fdf)) (q (ReplayFast.packedGroup 6 0x45ce0e09172a3031da48c05183891637f2875c8311dc23964771800902a540c631486cb0c8d409e31686509b971d243a1857c9b471a8c350862d0ca51a3631386448d131a343a186889b3735c40fb8d6c9b2b00342324d478b7e072a6a0cd411b9607646cd4d4183b607546ca4d3f8f82054269cc4a30d7d34de1c383091da1253e04b84d6929b07f4875494b9296350469a81d71a7d252e4a58d3903b2351a4a5c1db03aa34da325c25f0db2192a0bbc0c7017205d411e817691ab004c002903082ef0154029817691a3104c81348cf919e160c2cb894c919f253c2c28962919b23344688d451295233646a88d1119a35142cb88ce91a323446d189630b4a25326d1c58f0b26253a468c8d5119a162c4684d4580b2015429c857c9297252c2cf859b129d252e4ad85a5129506160c18d4482ef061c0bb818502f634f20bbc055030e014c6a281771a81061e0c5818702fe368a08dc2750f8e056208cc1190235460602b805507fe0d741d14de7a1220dd2472c8c711ca0ec447e4dbf8c5a1a2a6dec0571b7a0e041c18de69b7b015c02a8dbd06fe36fa8bfc2ad00e545f600e8286a2f71eb4418848108ba001c02f502b83f240aa8bcc2fd1cc11fce0bf87f28f371e6c13751778e921d34129517585ba45ce1ae83d8a2e3104c23d845ca2df090c8b6c30b04dd45ae2898f8d9f1a212a8b4c01f004a00ac01891679c2a1552414c829107545967298470a2c718d436351618df618d4342515f817e02f43c68710a2bb132c8adc41d095545662d781b4a2af07f407f8158a2ab013410287baa2a7150c8a8c42b0e9d453e0c9816ca29b16ec71c514b860609d246fc0470899236610181589187111c32948bf89f61adc21584ac823b220c42c411b917e233c08f88c28233046446c811d11bd046608d81191205452602a816d004e034a8a3c057051200a406951458db612fa8a1c53922831dbc3a751358dae44d289fc53d089944f621a913b8c52191289cc1650ede44de2a085bf213a160289ac4330c8944ce10690c4898b228442184c4a2631dbc2bb512f86b604ac1bc512d8ba63c54448512b812e0bca894c045013d3f1604180811f89449e03e808105e94496041807d09a5448e3b08dc38c56388a6c7c50d0e2d362e041807f0b8512e625c8d8f096e362a25cc4b90976370a890c13706f5447e2268556a23b1d2c1ba511b822e07ba3eec7790fba078288cc6290c8d445e24786aca22b123c2d95113810601fc888c53b0b891996332874e922324444a1510f91421e9438b510d914221c4322510b91061aba82cd0590d5d4426041807f0a8217e42e349118182009c0b9891120f244168828924a20f14b42694911922224cc882c793128d244601380c102d6244409b91029d3f020c03f8e9ea2071844492c9250b3224ca880c07d00fe08c40f6491192220ea447f50ff80fa01fc0f650fd80fa01fc0f750fb90da221c39d8646a1f30c5c1248288a1ef011404e50f582ca14e42a8857b0afa13f430443c79146205c1e350f3849e09443a750f18e9e09441ee50ef80f20bec3dd4f4589c6105c2328f45092d1e6602782430f3143b627384170cb61192875c0ff105d43a685284b2a1cf01ec2728868a1cb0c241038ee284c30a5c1218260a1c704cc1bd41818302055a870c6130bd13756309861b1ba9437e10983d303914376079820d01a5436e07990d9841e034a86bc4ff08e9379639784f10a55357e86b8d5f053a379286bc299054a356286ac6d12151434e2a09062a1a318a432450cfa18a034c03f83dca19b12e425b8d7ca04b409422e50cb830235b2864c0f501ce360a7a8c4dd09023d442314db185fa0c046d850c78d020a3a0d8c1fd01fe06c2862c0810632034a861c6c11cdd03f607e80ff1add20be026882ea18318dc3b6874ea17f02fc05e878d0e1942f604782f28ff30bec19587f91e0d42ee17d824505c20afa85cc0d1017e42de14490b5803a01ba859c715066142c6108810b02e542be27e8474a13b13dc84e4ed183ee3b440ab50ad84260f4c18c840886970f4c73c4343869602f41a150ab812e07c2854c6270c8d3aa63138ea8a14f04bc1bb50a58a821702851c1050391428618c840ca13f14ec2a8509d884611c284dc645213321bc4404451812e0bda224c449003e114284bc8a10f4a1c7284ac0eb0139424e02284cb083a112a848c74b0ca5423e29d8552a11b0d5c1ee508b8a76155a844c097038207ba358c8a310fa1ac2843c165210b1dbc2c0508386aa41c2840c76f073941fe29c8554a0fb228483dc8830d6541e629c8552a0ef070483ac4a30b8941ce2208652a0e31dbc0b2839ca0df0b341ee506d8c5e1afa835c4a30b7d41a63ed88aea0cf00cc319864ea0cb1dbc0b2857aa0c707042e050618c6600ca82fc3190815130628786d30981417609d8556a0b718cc3188032a0b321f445150578a7616fa766c3371d9940e62e59038a0ab08cc11580d2a0a704f41bc5051823e0782827c3cd209b205c3ec504b859a1b02824c62f0ca1411e4518351102e0f32822c2cd07ad410e4218858a0830d441e6503f827a0dea81ec4f30a4a034a81dc6290d6540e629a85b6a06f1d9c3c75035809e20cc7708ea51dc6002c137503380fa039c069487b8cc221ec3df4ee7808a026a6cfc4af1dce12ca06bc0dd01ae036c6cf503188be) (ReplayFast.packedGroup 6 0x2142de81a7057200ec49a90191bf21954329874b0e8646dc066831b21461e3c58e89ff17e608ec0ef8bf504471b246f841df93fe1a5c037819b174a0d441e688190fb628340ef8223134d37e615c848d1a4e1d5c4ff8bf31be71dc40e18bee93ff0f841f489fe9be31d5c6d78ba49bab0c6486f82130042034a6dec6c90d9632ba6dcc6d11271349e58989ed15ae2c5c6d98d238ea61b2c31483e520f924d604181c70592239649180328a971dc40e1c6cb1b7100ee2de803b0ca61d2c3a181c3236e0334851854a83871954329862d04a21d0c04181c707a607140a380330476070c8ee878f0f2d070e02a80530d2e066c472403b810a00ec49a81050386152e11d854a92730f846d749358eaa069c15c848d028e24d449c81c90412377c6938d231b5e281450187711b7318a483e4daf8eea411a693cd270d921b2c6104d279bbe36e2691c11f0fba349c69286171a4524e60d38083058a0714069897b1b7a24e249ac755034e0ae4041848d0f2224d46ea8ddf1b721dc46d74ddf87c20fa44fe4dd58eee36e43658b8d1312284a6e9d04d03c136e650b8b911313047c1a8904f03c124d60d382c5038a034c49a8db9131236f63b887dd11b536e636589389b5f228c3ee881710fa1acc39f8629079a280a3eec75507d2047c3ee4b3b985e260e1d48b6492fb34543688d0492f725ec36486cb12f925ee4bd86d113052b3e18d870c807716f401d802d0042071c0e190c505ba0c6c59e890116762bea2a5cacf0c26186c6ea854b1b5d2b3e5678df90c2a374a59dd0370f1e1d943b48b3a967b1e4457d47598d661cfc31483cd15b900ee04190df00761d6457d8791206e1e3c3b28769120223f459e4db38eea1dc456f4dad8b32160c59147598232020c3ac8dd48d631dc435848f98b2e1664583403b8076437c04188f915f52d1656f83e513e923e63c890370f1e1d943b4890111f22cf601982c916771d5457a89e915a62bac5798acd0ee20f941a98533224523e66de88f8959f152c6dc86151b5924064808b3b0d922cf2480c6d10d962d1201dc08300761d6618d8755120200cc87982c90eb21dec388876b0eda2d0421a8acf13d62b545828aff06a61dd41f286290d963d72480c907086a240201dc2ed05be377c6f8803b0233082411d403ba1be37cc0a38db31ba600ec6d9805300aa066c08c403b81be0bfc0198241007545ae06e916aa02308648084eb983fe3ae277ac1ff1de9476e23e91daa2f703748bd47f3853a1fca859c0e32165439602790e4a1c3137c8704f5181ba3d42816c205205947de36891f6990b1b2c6424df78a0a37da0eec3e503b9462e241918aa2b308048ac513d8d9644f2805c2052015098601b82609bcb03dc6f250dd8626437280bc203202d0af618282bc9177037c45d48b989c622e245bc207116d22ce18388b29163014445851bf89b646fa8d8c311236146be10a91aea34308548d0514f8416453a863c31f218d3d5e10d8f56915703bc45551a98cd246a273dc6b91cf5387e18b8e1ea3ff47fc906809ca4271a542385211895e12b429d841d0aad483e25784ad006210a483182daa41b007400f920b85ae034425652098cb61e6a903c73d0b6d48160e085c2a4070704900c5c10e9a0f728ffc0bd017e0b5c01884aca3fb0c6c06951fb8382472a8fcc35d073547de12d8646a3eb44c475851f384b21b6485451f186220a323dbc7b70002003481251ef8206006c0179079089d47b61c191d891ab235413851eb8e961a2a8f4c0db0f35476e2098039053a0e0c8ed87a710563af422f80b304e5479e756805ea3cb1d341cf51e386ae0f628f0c1711f7606928efc2e11ee5477627d831b0d761c2a3cdc8d50f35476e0bf8062a3b3090c14a826ca3af140410d878d0c15452e123914aa1a31d9c2a085f90aed34f62fc90a49a072e1c1f28a0c990b10dc86841898312321436986d1190532160c48d030dae322a0c4c6c90d9a1b2c6424187830e060c0c48d3ca15f03dc07986229e6b3cd43b7876d215d3cd627e874f084e11bc238867b23a937de2408df698cf3cd4633518395ca0ed44d1489ba306226c6b451838906460a8eac76f0ae20e7a74bc5691d2d474e05980b104da1f1c0ab51d184860c24136502381ca408a8e7c03f020606540a151cd85960bd28e5c53b0b81472610a90a283bb173c0ee51c78e9e3c7c8e2c6390065470e59f83e11769470620d8e28a37f105425b8490a37b0f7420751bb8cda3f9a73bc2491ced46e6184837f1cad46de879874f0d7a0b728dac0ed00e546ce0c580d900b946c6154866f051946be27c85bb0c1546b631d84a10d7d1c263848bed0b0e306a384c5830b1a2fda383c70701a21c228d5c2cd05e146a63a1874905523a548d3c3110511201e022809880770a7c01d8807065516262c4858f0b2a32aa8d2c0411d7d45fe077917ea347007c23749638dae19124abc96312b616344ab49638b32161c4b1516d8cb645b20f2c1e5013545e61219178a34316ec0e5519f83ee037c417519d9e0e1ffc877519b9cb611928ccc56702a5465e847844a9bef37dc2438dfca32b193c8c9c7490aad46461c388a4a31f18b4327518d80b201543a487430b01462e2448df6a313091c7304ec786063b1a7f4c2971fd143d63b790f4900f1f9c40351879ace11ec6b25185802211928bcc29322f1))) (q (q (ReplayFast.packedGroup 6 0x340c35a875717e61e4c237875d0d1e1b7435886c9193a32a42c68cbc8ebb0ae48ee878f07da1d7442946b59a0625cc24d849f0572123458b8b190d9211bc4fd868f162a1b7c35a49fb8572123436e89ef0d61213e15c848d1a061e4458e8cbb175237ca3aec7570ee22e1c5fb8bf106a23e943ae884e90a71d5c3b88b9d193e32641a88fa50eb6213e3158f968d6b2c3458a862b0ebe1ad4440887915fa197e22b865e8e1300ec47289730b821d243a28531214a126c24f82b9091a27ec3848afb184e2b3c6808653085e11bc3478ddf0eaa3104427854d0b0a047c511484f8ee2213c42988af0d922f0468883510c561d7c3cf4c4199ae31046684d01857233d66ef8960999b152c6848d0118831b2436f86b0984f2ea46ef8755057212345a74ba98ca6132c620470991ca25cc2e085490e921d14852849b093e0ae4041848d184e1e443c98ccd11c2051c5d280230586194c32884cb05ee11bc7f687090dba1e3c34790dd0d420ce47f181a5175237c2384c48d0572377c3aa86b10d921c246004ccd9bbe1d542a587710fba37e435887790dba206c3c783ed1f4a16645da4c2791ca23ac3c9848d0b821d243c887550572309c32984cb05ee0c943b88aef15ee2b9461ac6c91469309e3aa854b15e127ee01d90a513f630c260fc46f0d1d2e9616e80c9006527ee3c989fa878f0d441e349fb8e122ffa4c6cb9117fe307c613877506a21d7c3138ffe91cb17042a4874d0e921d1485282b905920f6461a88e50f26127c041848d1862251401988e1130324544b0c757169d239616482c509360ae45d288e5159e24544728757093e020c2468981197636f44708961006526065d288e50eae127c041848d186227ec470803300ae0164347898d0d92070c315898093f71d5c67a85830a963332472c3ff11ca0fa450d83a913f5239624f8083091a413c5f98df311c223926f9c7571be5413e1ff849f0106123459d904f11c200cc4abc957127d413e3ab854b184616646fc4ba58f22245424d8083093e2cd47f18757091a413c01988e11749413e02b80c71b5f0e7c2064c358b820b242a48749214a0ae424f8c3515f536b649a8b48986b1e4c61a8c431b5a2bba61ac9ef0106123457a854b11fa00cc57888e1888a194a01dc2b9034e00ec3ca879311c22bec3ab8ddf186230d43648daf172d413634983489ebb0ea41cc8b6491c31e4c59c89151672126c3c9849f0572020c246894503be023c470875717492ce63c98afa966b023c82349ef8ea21d5458d41198412034a01dc1a70936020c01d81191eba40644ad89731baa27bc60d83a907322d7a4f7c48d05722b6c4f78db316222ccc1f2875516722cd436487790386206c39f83cc96731e4459c4f5d8936127c0418f5d1262238616481c711c200cc22284d6a08f0cf417b4cf58a9633d27aec2b9091a2bbc60b8df99bf23b461f48a109bf3304c3ab854a9be3061c4dd8585139d28160268ed0823300ec08c41c38ee241f208cc1190936256c0e1852d0e620bda49ac54b16811d661f083e9140905de3bc88a11036220c3ac41198386126c04188e1002e24d405c805500a604640ce8177118d36f62a58cb29a4742643234cad8d92341a652c5970b32318a64bca1b15a70ecc4f14a6b985e0ecc53549c78b2e1664635491587d22872470c1df044703dc17b41c38b7a127c15c84d70386256c4b889c7122a2b4c3a18c41192e23844ff81a717ea088c65d48e1926a40643b38119033e3afc4704c9795fa168c58d49c7838640642de849f138d310617b872d0ca12b4e879898585ba0c3c17b491592e2113a475cad307ca27a233bcbbd12fa36ba0e1c4d70936127c04181c7059219dc47581c3088a23920e1c2b901061234620844f0e6a005c0ef82f7067a310c3cb8767038523ae16481c709ae127c04188eb088a00cc2cb891c922726141d4891491d719dc26b849b093e020c72f844f002e077c17b833d17521e5a33bc2c907a60f540e384d70b7a126c24f80830e9e189433b8c41088a1934019805300aa015c48183a312260e9415a88ea98830ae4041848d089e005c0ef82f7067a3104621cae907d22832620cb130eae2fcc3b88dbd20f92c4e5898b17119f1d4c2a5467787aa16f43a782c9038e135c24d849f010619dc2228033231a233a33bc3d50b7a1d3c16483d30106113c31f801703be0bdc19e8676975f165c50446778f2e1e3c33b8ba9a1a224125d2cc31169f152c6124a358a22425a484ca3511f9241e483854b121128d61f488da838728043b881c3192e162c6204a019886162c64d4977946228044bb4a31984628be1d48b6094031b2c59d49c78af224124c4c579115925de6d78b9507522d3a4b9c249062e0b724b8c01d00360b7406681c892b702f405d82dd005a072249ac105028d24162cb85990b063132470c187139616344e347dd8d92308201dc5bd034e126c24f82b90106123404284cb099202540478dd5007623840ef87dd0ca61d2c3a191b706361e3c59c8a35195a0fa482887d9102e41045d747dd920a1d5c4c48757126a1f745178a010d9624e23eec77107d241443ee87d90d96205c8208ba8920b2b6c59889ef1b66348c59948e192e22414470895b0ee21f7436489730f2225da4c4c9ff173e329465386cb1b5d24d65188bab07d226220efc2c5038a034a01dc0831baa) (ReplayFast.packedGroup 6 0xec35a83cb12e639bc15c848d02ee21744f689f30e6e20645148a450b3a288a40cc7710eae206436487350d62070c0d686df0c4a2eec347876d17860ea45a94819978206b4820881910b640e465f473793e61d5c1e589731cde0ae42468737146e27dc50c86c90d621b7c50a4a378ee21d5c51b86c90e6a1ac40e181ad0dbe18945d78b8e946f2e4c0d690411032216c81c8bf48e6f1d5c2a587710e6e1b2439a86b103861b7c3128baf13fe06b451b4737995e28e439b8bb293e727cc6788ca30b3a315250bc54b19cd27ce3ab83cb12e639bc15c848d13e62fac50787710eae047c8528c0c93e7152c67186c90d62070c36f8625175e33824f6c03b0d6a05dc4f689f3148227cc15c848d177e06b4820881910b640e465d49f393e6285a4fdc7690f1d27ce73782b9091a27cc0d690411032216c81c85b70a6214dc64d87670aed27ce5d089f3177927de3b2862d0d1d27ce2cc8793175527b601d8c0a90bb1d5c15c848d15ba1e4442e854b19662b743c8885d091a0ae43ab854b181228f424682b90eae152c39b8b8c90bb1e4465d8c0b0572285c2468b910e6f06b481c8e8320810f2e27d831b166905de35a803b057212346d9817715ba0f2c56b8b0f13da2c5c58c81ad0d921cd642e87350e6e1acc08e85b690bb228c0e18855240d0f2e01d86b515f605dc3aa8add1b6625cc73782b9091a2ea459383cb13ee1b2435881c313f61b7c3128baf13e50f2e3aa82b916560f2c36488a310aa40e40d685990f262b6a1e5cae1035a40e442e881b07960f341f6834d06a62b443b4839a96571d545718b4b035a1b247129038964f0ae42468b2b0d921ac40e189fb0dbe18945938baf8eca1a3a5d4cb470f262cce2cc8b3295bb2b7406884b3164b10ac56fc41d0ca52b7616e8251175127d64fa82dd01a212cc215841d0c9d27d6128865082ef0ae42468d270eaa05dc48087911b5927c63b6839a82ef1d546d988a310aa27d42a5817715ba2c940d689f093eb2b7c59489f5035a40e259ac2dd006212ca35ac03b0d6a2cd45d7907d236f245457d5099969a0fa4522507d8d6a00ec59a8baf17f241f435a803b166a2ebc84c918d8b3a2f6262ec5990b3a317284cc7570572123468d8d190ee21b2444e81c3148a2144312873d023e426283ec03b0d6a2cd45d78b1d0d6a00ec59a8baf169a2c262ce8b08a0f70e747cbc2110216072a5d7c79320f63e5c1f48ed1175e310a7cbd07b0eae3e5c16482c51cde0ae4246907d17ea1b2435881c30dba1b7c3128fff17e141f683d87571f2e0b241628e6f0572123483e8a190d921ac40e186dd0dbe18947ff8a14a0fb41ec3ab8f970ee20ae4246811f214a41f43c98c198b32306283ec48d057239bc16282c91f2e41ec3ab907ca14b1b2444e81c310a2189439e90998a9a10bc329508581ea14b283ecc330d921ac40e186dd0dbe18947ff8c28a0f73e5c16482c51cde0ae424689ef15f2414458c8c430d921ac40e186dd162b1b7c3128fff162941463c9904f8b322bba823cb431fff1d94342868f0f1e1a4c1ff82869f2f2fcc6fcc7931f2d32662cc8c16966b0ae42468b35193132961f48a1a966b1e4c15c848d166a3ffc6fc8ca5188637ca652cbaf0eae0fa42a58ca49fff2fcc7cbc9c7182d2cd62468aef11f22cd26f8d153096526064c08afa9a23189c368910c9a1321fc44a87169a0718a48fb4d0181ee0d2259dc3090fe51ad601d8b3b0d6930f62c685a31879335e0198365169f15143a74b3b8932147406780bf01961e4459d833b1cde2d3c00d806f0e5a32de44d8bd8969f0bb426b833b05920ae4041848d006611145a74b3b85920b147378083091a1e443ca8b3b09ae02540198cb70ca61d243a18cd7081a325c4564cd786ca0f6408585811159325e2a2816721092d3e57d8c31192e1d5c1f48b4e996f0ae464ccafb130230c259dc4cb05ed1ad601d86b50966107464c46b5807612cc20e842b0ca6123401d84b3004a1ad417b8083058a023c06982b9196e100c1fe8b3a996f0b2416282b922ea1e4459dcafb167628743ab83e90a9628c264cc2ed18831cc426b4c278e56135a5d8c72b0c9d2cd66218b128d6b00ec25981a7083a10ac15c848d0ca61ad43c88981109f1e4461846b585721e444f78b491b5a1ddc6218aed15e240e4314907b10b100ee24d803b012e213c59a81bb184e025c35a82f693ff152c6208bb30dbe2ec235ac49b012e213c59a81bb0b7a06fc47286b5061e3d0c16e80f301de007485589ff028931062a586b10d922eca4ffc79713fe43ca613c8e5012e0bdc8578f42966b07bc0f685c10a920bdc472830f01e60b747a1801d04520512567d1e1034527fe3b487672162068a4abc3e12081239601180c905b9214e296894e909f025c24d80830382422486981ed0b8204243a683d9109e005c0a2823112ad213e86e82f68d6b025c24d849f01061ad442786b5012e07bc0f685c102121e54429801d208e04b416e80cd0479214e5d2814504521c22427c1bb130a1c260118ecd05ed1ad604b82c50382422486981ed0b8204248a787450e9a2cd41ec87912266083402b8dae807700ec2e090a50e8a1d244728709109e1ad458e89ff19761d5c24d8acf12e6127c15c848d08de1a3c65f875d8d921ac436f8cb68d6b42942e085310e8a1d24472884f12e6126c24f82b9091a)) (q (ReplayFast.packedGroup 6 0x26f448349eb95aa244c1f289ea93ef42644678c6293eb1cdc5cc8a2118a206b448349bd93fe233c50b81ad143d260615c82f70e5a226c484895b17a6233c518497b844625dc01282c910ba1ad2485c3b5135521760418e150aa2154c20e812900651ad611186b508820b24041802512ee38542a846b58572123435a885d0592088c041802512ee38542a88553083a00cc08189888ef7168c57246b58ef6242c1648083044600944bb8e150aa2154c20e8033024a1ad2485c2c90106088c01289771c2a39bc485497995f21d5c61986c9194a070a4bbc01f088602544b8c4b309de135a485c0830aa215fc221841d23de00ca472c5a30b4e26f235ac8e50d6a31642d389be91cb31ac67c858b19a521763c989808ef71e4c618475d8aa2131c31147098c52426c42e4223810614ec24f849b0b82088c472875d0ef6025c0df81bb12722e94161870905ee034c85787969213242c572490792b62424483495b960a233c58149398886417249ac88110de44ea489c935119e1d4459f48538ea21d4c59f477b8a76170411190190106126c4ad8dd50eba25cc0d382b90ef604142ab844115f6377c3ab839912ed1dee29d85c104464064041849b12b637544b8875d12e6127c15c848d174a0944839854b95f6214c6ef87570a961dec61b48539eba34623bdc399145d1d7629d85c1044623940d3849b093e0ae4041848d0eba025c0df81bb0f261e444298251058643cc3bd907305ee034c3b28e5f1c7a03bc07b889b120e2424485c3e1170924263ab89ff0a9624e43648c60920f1d5c5cc8c691b72317a429c2dd174a02f422188528ef71e4404b88e504a20b0c879907305ee034c72f8e3d01de03dc44d8ae48ebb14ec2e08223093e40643c989888d6b168c2c88cc88447126c24f8083091a07040ef822312891ac647e83cd927e0ea448742238172015c02982b90f221e4c8c08223088214b426b82ed0caa0abc6d142238446242402c805712f6241c48981c30d62152c312862b0dba2ebc4bc42238ea21d5c48541df838e0b240ef8033011e110c11184d682ef3a0c1e6403b807639bc15c848d02ee025c35a8a1913f62c3c74c81ef03da2c5c11881930afe1dec5008a3d0eae27dc51c89f519822c4c58c8a8107c21a4c3ae4a398eae28e24fbc757079625cc73782b9091a2b8458689f716261b2458c83e10d621b7c5f84b19973e16345ce4b13993a16346544b0d9be60f845c34ae18eae2e8c6508cbd16260f844fb8ae0947b2c44586858d163528065008ca68ef7025c4fd8b0f1d3207bc0f68b17046228f43bd8796962f051417b801d061e0b72587c02d005e0b7406884b293f703340678b348ef70f2c4b98e6f057212343c98b0f13f61dec4fb8b1707c216645c54b178eaa306436486b10dbe166460a477b8eaa16643bd49fb93f62c3e1e587930eaa25cc73782b9091a2c3c6078b1313ee30cc5708b1587c22e52570c6c90ee21ac445186df10aa205c5dc8cf71c223e945708cce962730cc5ca86c907c21ac40e1854b0dbe18945d78cfe961f1e4c584c9c719f12b861f69036947b2ce451e4a419202290256ec02f003e051251ed04f15f128e65c383e11b79286601d86b50f22213c59e8819143227d434b8a37876629c250cc2b9091a25823bdcc130ef62e2a4b0c96107c22e5a40cc791186d1dee1f0854a8d6b05dc01d88190d6a1dec5fc49ed876a269a3bdc6b5147a1dec51c89f312070ea45ac46b5947a28643bd82c5004a0ae451b890313da1ad456dc3b51369240e2468903182128de51e8a190ef60b1415c848d147227cc3c989ed15ae28dc42e8a2e95af0ea45ae4a8187662a0251ecbf7147a27b4568c793186d28f650c82c5057212346078a3718661b243598629184528665f98df9186127ee3c98c988d6b025c118808303da1ad431149ed8592025c4f68025804a27ea50ac5430065206601d81770ef60b2416282b9142a1e44427881917f21234481ca3712c21ddc359862918492176365903a9033303c5f587950b32301a3bdc77b14311ad627785210d691dee1648a3d10321ddc162809705721dec3c9885d120627b64f6894f09de12cc215865290bb123442e8aed1cde28dc35986250c563ffc5794a3d90321ddc16282b9091a28f45a48b1d165e28dc520c6b30c522d0251bc535012e020c2468881110a214442d9039034e07bc08b854d085e253c27784b3004a00bc00f8a36947b20643bb82b9091a2bd4576879315d2413c29a8097167e18a43598881110a214442d9039034e07bc08b854d086a2c1a51cc2c5012e020c27d91dd09661d94012802f003e10a4215841d129e28dc1ea874e946f07bc0f6814501ea28a611480d2944708bc0a24819903228665a68b091639285604b879511d610f44f689fb819612ca475c097129e309c277864f085612ca40cc81905920b1473782b9091a1e444f7877b10ba23ac58c86c90d622c540e148eb8f22414447549f387fe27ea4f6c083087a11142598033017e033c0de81ef03da048411e48eb96961b2435881c30dbe1894823485d8f262c5c5998b468ef71e443c9809709f61dec8ee84b30c5a10a420e874f129e0f5429680f503d9206615c848d16261d5440c8935091a0ae43aa88190a962cfc2cc8793166120665d48b488d6b06e406941778d6a05dc3accddf11d51cde3ac8b4482ef) (q (ReplayFast.packedGroup 6 0x39dc1eb47dd8e921d143ee475d86ba1d7408283dc8d6b0f741ec831905ad00ee01d8afa885710ac2e485d318f500ee3c8803a83bf0ea41da899a8077077c01d84b1083a10a435a8b0d143a155c3e2c13115b510ae64085cd19bd00ee3c8803b161a077c35a8a1d08561f1404b897b05e91f163ca842b0d961dc42468c1d0ea20ed454f89b507ce3a243e2442b8f2a217201dc7950f222c3435a81df10ba00ec215897b11d644ac19d8b3088571234215477782624652215c7510ee22a7c60e83e70d9e228c1da8855136a3a243bb403b90ba2c34509842b0076262456949e3941e172450848eb888223aa42ecc1d0b9230423eec2830d1d1ad63ca86b503be1e4431486cb07d21d44246891503860ae43ee875113d51f7648a8b408d6b077c58686b50962107421485508d6b074c58687dd0f2a245435a885d13c60ed451789ad0eba14fc092855693c7132c17a49458e960f5a42ec44110b924562e785d5180d1f763c88b0d03a63094215c44108562c9426b84b301a202fc0678b1d0132006c3ee4649913a0b0e407886f06e60b0c32448198a762cba0efc1df1031236e48a8c1a8fb71a5c32a41df83be2c3429d891323f6020c3ed8b53093e11042ab89450f2a0ecc1da8b870baa236c4c88b7713c52e1e220893114ce26ac5bbc697026a419a5a9cb0d23f61e545934b498c6619423edc1df161a1f6c59ec441213d1f6e58691fb16922c3429d89130b821d440ef81a70ee22cf41f48b5316ee1e4445787db211e045c0f08be7010e2a7a5bbc3e90ea214ec3b888af0fb615448478447083a045c25681e11ca6021416482f496a71b343c88be683bf206458691fb03be2d263c88a1c83bf1e540ef85d50f2230725a3c3b513592d163b5874e928b47ec4a241df83be2cf459c879116831d4450f8a9e96731e446124b2f8aa2423c20e88de8cef0ebc56642c3885e045c2ab41df961a47ec0ef82c30cee24562ea8a1a8cef1e5460d43c7966e17544fc42c383be245424d8b0d0a7617040e291fb01060b0c49f867683bf245424d849f161a14ec2e081c523f6020c1e38b2f0baa236c0ef4b2f8f2a071449881df83be19da4a2c79513d2175457743c7922a126c586853b0b8207148fd82c3165e1e44041894512f20f1c59ac35d16670fec1eb4b31876629a2597c49b010623f433b4b2b965628942e98a329657176c2ea8c7e922b2cf448a8b0c964f2c9c5ef85db14212c9e2e985d51415245624691fb0f221d5c5f38915143a30942ed88cf057227ae4f5864696431db48e34b1d96260b5a586c791161910ae2778e2b096610ac5d84b0d961a2fe258cc35d07bd2c5e19d82f6961b1e445864a4784be096c5234a01940227a2535c3e914d52c4e3198652961b1e545864b0f812e0bd250cc2811431287e1f38a1e961b317461b475d86ba0f743ae81ca8fbb072c3ee83da960b159c6c24b03803a399a57ec3fd21892b861d48a8a8f3f0d3c3b0879e95ab1954328844520c12aee2d18afc954f244c24d81c1240617043a4874d07b2194c18c84cb088a0b5c0f68a23004644ca543c35d15031db41cf4a6b87ce2792530c0e90e65288e04681ed144607ba520c54120c928f673b91f894730ea45bb4a218852454250fc25f0c8d280e3658a0294030fac54344a5940248348ff8e770106483c0e090d303da034406784a51ca617040f78e7f049e1d148a78dae94331db48fc4a17942e1b6436b8aa8942f2aec36d8c8294071b3c3668aa6940300b4017920a93ff021c4578845098527ee02a858093ef2fdc4fac90315d127ae12d82f1067629c24dec3b314cd26365358af493130cec17849818d9a1b2c643497987522daa4bbcacd075a29424b0c2b720460bda4adc3b314c11a4631686910ca1244e2a481c70b81242604282f6920f0d748604901884613dc256485d85e21cb432a47dd83963f2a3e2c8af10b61dde6088e1118091d761ae83fd07ad1cde1eb8213039519de76682f08c8f1dc431486cb0797393432343c79d9a42f40694223898e13bc2a8853d0a7612ca01dc03b044625dc4bd8b0f078e41cc01d822312f60f2c4fd8b0f1d3225dc33b809703de07b4098823d0f2627ec5878e99012e07bc0f68131079608f43ca905f12e6009473782b9091a217401884b309de253c217854f21e61c243e287370eda241c4b089011482244c440890910de44ec8e1859116411cde34c889b1212256c3ab8ccd17a51c268fa857e8cef0b0c01d454b8ece1d3a1e5c0bd017e2cd21e3c08304a210ac5d242c3844625ec4fd8b0f12e625dc01282b90106123438483c707961d143a68e1505861e4c205839b02e6152a1e5c3c713021c24111897b13f625cc4bb82b9091a15442a9875d083a39b4259879301a2102c1cc83cb19ea2bea1e5c73716921ddc3ab8cef0cee2ef40d68a3e878f0f1c4c08796878f2604384822312f60f2c4b989771cde0ae424689890a621d143a4878f0d1e0fb44c6877112f21d5c6ef88cf13fe1f741e3497995de2bc457286290b4625e24c6c73715ea1d5c4c64989961e27ec04185510aa610745d290f30ed23eec4c449818e121e544564907969234643bbcfbb1eb91c26111897b161e25dc73782b9091a14e483c85770afe44c42a881410ece1dac0ca842f098e132c4c08699113627d44fb875113d6241c3bb83e907c21c24501490793ea) (ReplayFast.packedGroup 6 0x2ac463a83e7091e33045c78b9f17192ade29a8e1a954f2c7416b8aa5803a00c422549fb86ba2a9c46649c78ee61dc466d496b8ad61d3a466cc5d1199241648286cd0d9e2a92482cc7d0db62ada466c42b17f1167e2fc90d2804b10ac47c896b119a24140128d3d16fa2e3c58d87911816271c21e859f18a1271e58d865292d710ac574842b17ee10ac4668025171e240a046c43d0ca5009646687911816241421581c116fa009421e89fb011a2c7c63d88f90b3f32043c8842b19062e1c5988ad31622167c4e385310a6a152c4b58aaa938f1d5462f8597138e0d3c8918c64990710ac5f64c818d26194263dc42b15d210ac58f8c6992062fda58fc8cd0f22302c0e08b7d004a10f458f4bb995a62be22cdc59b18792d762cc859d0b4226ea4fdc7670e921d2c319862d13f62ee43c283d6811b23343c88c0b03822df4012843d163e0234562cc5115f102364668791181607045be8025087a2c7c4bb88cd0f22302c0e08b7d004a10f458f8c50804b07045be81a7119a1e446058905085600946348b13139e18c42a1854b069a0d74046848d0c9e1a4c5628b8716622fdc5888af90eaa2b4c45188552072303a046c54309aa133c216808d08ce14b2562cb0111f21d445628b990ba20ea44c18b6716ba2a2c5b186c90a6a0f9c3ad8dc298d319543c88da296fb007c049844512e1167e598875716fa2ae467b8abb19f20d3c1f391228b37166c2cf8c5a98c30d8c1eb4c5f96fa165c5b84a39947233025f6c3a90b322dd258dc74b0c661ad2588c5d10b963372580cc5f17d92aee66e8535195523e647c8b07166e165c58d48f9960223e455d4b01960216745884c5f8b462f1a5bacb750b3a2dba62ad18317ad31466138b69074a29ba613c3b3075229520c3c1a5030e309a625c3b3132930f64ec89c10b2e272a613c3a7132d27ee0de807f109e45944fd89ce972303045c84c198766298a606c4f90c19302e03e8083016e03148834b1f87fe1da460591f8920b10ac05cc0b9120a30f458f4c0b80ae39dc604caab07ad162605c890516f2272c2c48c9e8173302c60480b897732ee44e74c0b992a32ac2c88c3e9813161c2ce8c4897832c343cb4b7780fe00a435a40b998b6161466540258172009258fcc9f0b163112466c8cd0f2d009606580250a5a133a466cb0d08572eec5bb8447087e2f0421585390ece3a244278ac9119a273a215c42b15fe2c7c59b859116012f062158afa95ff2bfc2d18b238b162c8a57fcb070b1a2bfa5dfc62b0dbe1aba5ddc35720a52ee606482d68f8b08340f5442b8f8a111c21f842b16fe22b429c8767109e2ee456489ce977346041e64bb387b20f6c0408aaa974b01fc04083da96ff3a244564b798b4e16342d189b896e714e42a54ac9816e030411e90fe939f2aac01981bd0d6921765c781bd10b916564e785950b5231224e7c9bb0b22273a42ecb8f10ba06e40b6480f901e337255acab51e162aca555c36306ca00ca3e2c42b0f8a14ec0e0855702622e3c1d34a3d9cfe0f6c05e91ff047a07b23e2c7c5085628f43c28aab0aae2abe09883a68f8b10ac3e28557026228f41d3c1df074e2da23e2c42b0f8a2eac29c8531147a2abc3ab8b7315a60e9c5644b73885628f43e281de937f07ac0f780e704791f1629e8bab096210ac3c889bf0a721d342988a3d155e1d5c2938b79034e1f145698adb1662228c42a8b728f8b0ea44c18b5516ba2d5c5ad8b670a22123c3e24b79826207bc35a8e8d003a02725b9cc2f181e386c7858c7696631dcc3b88cec95932dec5bc8b7316fe177c7134ac58ee61dc460543a7874e26ca4b8c97109a928f61ae83ff0ed20f5c56282d7147a43ca562c3ff06ba0f5c18d89f315561542557caaf18352aae29c8aaa955f2abc2a8485d86ba0ffc3b4885d07452abe2158a3d17312aae3a683d707b2085458e80d10c0d28f63a6874507fe28f2215c42b0a7647ec0e085c509f215442208aa9883a12b2427c3630c661d3a407c75715b633ec63f8ab918b6123c1f3850d1e2a45123e2c5df1c0510ae407842b0f8a213c2208ba4909f213c36686cf155d213e56286db191d1f1659886cf0d922b22215cc1d186e213c3e2842f088210ac5548be718221dc43ab88a11086123c25f850b17b12aa61f38a9e8f8b1f142ac49bf95521b3436786c91555213e2d385a3109e3a244df4b87970e1b3c3648ac697632ec436686cf15592ec656186db19192eae3a4907297531db4140862d0d261a1a5d2ce750e5619525d0c76d1df92e7e0d382b90e692e7660d8b9987522d7a5cbc68b0d0e2e4e27f846e901f020c40784f9235e182c5c8c0cd043639fa407c369101d2dde5bb8550901f00ec3cb480186ba28f21b9c757113a2284407880106e60bac042911a971f0d741ff83d8971b0d741ff83d697170d74553c3ff0ed228f2252d203154e12925c3cd150daa2b0a598cb311a2d2dde3a4865296a71d948e34b41810e3482560c25f1c9d2aa65548c8b0db62b02598c6d515892cbe20e84b095531b4c36a8aa8909f16342d18c4a807700ec427464987ce097c3244adb95b617342e48c7e95b733742e98c788e7f203c39f837280771e4401d4a3d947a0f5a569c3e71539284e67885c919f928463b689eb8c721d3a4bdc40d1cfd00ee01d8c3691d723ac66e85cf146523ae2e485d5145900ee3c8803a90bb))))) (q (q (q (ReplayFast.packedGroup 6 0x8c069849b0bde4812172c6df05c90b0e290851b01a5064e3c98025804a064c61282e7004a064c161835d06ae0dce5178af085cf2e2c17382c3004a064c51742e783260094578905305cd0b0e0128c2303270b0c0c9837306ba2e72161c37306ae2bbc0c9c37303260b0c1d3835d13050e9e0c98c2e8587064c1b9835715e9064e0c982c306e60d742fb8e89074e0d741ab8acd1d120d5c1d78996832717dc0c982c30c521b2c3b8837306ba0d5c1a6874d0ef624142e48ae10ea619223bdc2c306e60d5c3bd45f785ce0b0c1b9835d06ae25e20c9c37306ba0d5c3a681c1032621cc83185c50bfa25ec09883a706e61d34439837306ae064c3a681c120c617f42e2897b026217fc889874711fa288c3c28a3c85872a341618e8906e60d741d385f685872a742fb8ad3151a18a4365877106e60d343a6875304be0b0c44e85c9181e0dcc3a68a8d06ba47ec0e088730b8a17f4557897b8aae07bc26592108bef0dcc1ab8af886e70dcc60e85f706e62e2c5ce492b8ed61d3c47cc6372389217650880328bef17dc1b9905315dd200621d85568bef0dcc1738c1c86e717dc400837307522d945c58c308bef20042fb83730b92285c5708b8b153d20061b985a70b462ad44008aff1d122662400cab511f119de33b89968bef21742fb88010a721dbc60681c1125630448a185391d121dbc5bb8b8d12f6094409d85511e3e273a42ec5f715da20045c58c1090af430450889ce900317dc1b98ab5100224148fd81c10b3e2b5a400c5f706e62ad4576890486e70dcc42b876f10020ffc61b4857951a0dcc7448ab50f170e9c57c43738f160dcc55a8857034e2be456985c90ee6191c3a988a310aa3c2c5c58cd890af2e3c61b43738f162a3455a8af910ae069c1b9485795a617243b985ab0c8e1d4c42b885d04be2acc29b8b7a90af191c39e862910ae334a42ec5c90ee62b4c3238753113a2da46508c0286e72ad43c583dd05722be42e4877315a6191c54e8373069e2da23c5ca8d16361e2c744885c8f171e2c0e08b8b19e12c6e55a8b1b151a0e9c7448aed181d2c6e5468b4d16362cb23c5ca8d171e1e2c6784b1b838234f43c5485d951a217429c876f181a20040e083ff19e12176546885d19e22bb60e0878a95af17ec43a478b87b214ec8fd88730f16303255ad0530bed25ee83c885c92f325e457d45f7951a0b9c2cc8bf883270704173874d0e8e0d741b2887320c6171474f85f70bf625ec06480bd173e320c2568901003e2c7c04e819303d92a5e3b78e92951b0b9c61b46478db21b2c56142e7951a0094173864715e20ea45c58b608c8f00945c5835716c20ebc85389ac85cf191c54b8647156a0b9c05c859f0ea6305c6038aef143f172c50f4ab5951a02e43238ad70ece200455a4ad787fe2ad61ab8b5f075e2c6a546cc1b0c8f0b9c2cc8646920b2b5c5764647920a0b9a172c6d90ea60b9444388a30c8e225443e871905c2323a173c0b917ee2a3455a42e585ce2254436887f22320b946474ab5956a1d9c40089f4956b0ffc4fa4935926a323a546cbf701721d9c5468ab496230bec8ce4ab586ae2d641d78b10951b0ffc400485796621d4c42b8629158633b41f38c9890af2dec1f38ab510ae2a325bdc89d115e223442d8f0b16f5215e4468856897f410c25f4a23838214ec51185c51272322a641c1c1093e320c5554b9f847a2e7a651c86f21a932861a78753111a14c4161488d869e1d8c4464c9d86ca1ad2173c6290e320b8c1738d23191d326e50f8afa99333894785437384be0dca64ac25f153d323e31486ae8327064c2be4c0da1e21ad2439c1c120c617145c88c0c90071dc4726913a85d70f9c12f864b05d6200c4394c8b893e2aaa641c12d012607ba63ec8a10c52442a330c62b0ec21b7c1348660944731f45bb86b507ba0f6400e8023005a0c64879840301a614ec5114c7d8bfa126c2e1411d823a1ab263dc25f215131a60e0911098bf123c25f4a178ea6287a501ca03142d21ae785885510d53176213847698a71d4c3234c458af615f427e860a97db143425f4b9f83d607b40218144973302fc3064b1d8b4a3112012ce5500492c6e85389aa9623429c4d34abb875a2a2a558c3ad13352a9e2a1854a895f13e425749fb8a861d3a466c8550b69224e09c8378911f01140f7471b8a1e1c6a43ac3dd21420f62407c661085721d4449402593f610ac40781c1111e23340128d3d17ee12962c18c02804b0094215880f094a1e5a51cc7711a3123364478c1a894b07043c884a5119a1d342e28b25120713e425648cd963a0f72447c80f038210ac4668b8f111e1664481488f901e23340e0888e894b070425285c2911f2e3c5cc480f93f6223c012842b14722a9c40789c78b3224162cb8bd6901f271c4828bed18fe316c67c84310f22203a553c42b18d128e62158a39154e16642cb8c72954f10ac51c8bed19f9223e44789fb885623e2447c02513f610ac5588b3115b62ec43ab8b11171e2e340d38ad3115e216c55d8aa70bba223c2cb8c52911f14d44474aa793e60c6c5534abb98fe2aec66e8e1b19f12c462158ab115b62ec43ab835d15a62c6c5888b1d8d6a007401882cf08962c7258fc1eb03de039c04e4b11966222bc42d8b1096372ec43ab8b31115e216c1ae83dd1623069c67890391926123c68c4ab196622b6c5d88ca11972) (ReplayFast.packedGroup 6 0x1b4c6464a178d921b346484777817a02fc38640c98d82387c347401799ba1a5c5808cdd002e032404b8b1681931e5406446b180fa020c26a464f80fe020c2e241b782ce15f45cf857a8193032454f415b95f62c6a064c01719ba1a5c06484410eed032606486b119ba005c50b8697169232cc32787490e9618c40db815b0066394c6cfc07f010603047b68d8a836f337434b8cb30c9e18c45a48d9f002e285c4b8807d036e00ca659ccdd002e285c34b8b49087a37c43a4874b1bf2056c61e8cb282b704842fb81bf022a17140af815b093618326fcc9471be2005c21e8cdd0d2e2b540dbc1210e861d2c3a480b902be31140db81149be705741cf4df199ba377e34b86509b871d143a38114942f11143ed40c999ba285c012401799ba1a5c5a480170676262434886550ca20bdc040874b0e8618c4317804501161e547fc80c900422b1200bc79519ba1a5c00b8d9f1692370c6ea80250d62348456240e58eda0a045cb409d81ca0272358c0c70d613756318843f0c9d367e66e8a178d2e412200bc691002d16162c28bf6802f337434b8017142d351620d864e996f2e745774a178caa1944318844a8f17285c3c540178f2a337434b8b490fb6010415b82b506220a3c19f86510c5e1d2c0238045003e005c00c80251a8a367c3988473196d370e22387da9b7b1d2c3a1839c9b7309e41294db38f9e1ea26d7c161081536b633f874e9b3f059484089cd033535166a28a1f03e135160698f0503dd34be2df85c5203a08540694d278eda1a2a691c53b0a7e3a62690d0fd02622b2268bc73109a533fe1048e98828b011c0a24cf586c23a62677c033037a2eca673c35d152d27ee3b789fa99c70bd417b833705b90ec64cc83b099bb30dc66e877a99c32ac466fca55075e2652558c3b71561337653883b7075a26d47488b6a8b0b2f5c2c28c0299b72b941d98a5e92b7256c5734ccd86aa4302546ca8d0b0e16745e44cc98262423a65fc43f22d132ee37886c09967171403f8032995f01fc04083dc995332a465585d318e932a62e885d718fd329e0968048987b020c61e4ca184360f6264dcafb19153266279860c8bef06fc2fb4c8b8a824502641c21102d9312e5aa83af1345311e108810b02d530fe1098e98987b10740194c3182a600244344c2787c23e9260cc6a9057d2dd621484aa86ef04f42ab874d06ed08ae317822a96db2dd42d18b6c874f02ec1d34c0585c22a4a4f7c75713dd2fce18e8288933326644cb83b714a12eee1908710973f13f42384b1d963a2b2a576c57f0171264e24f84ce8a530f0c4c940c99ca600cc29480c915d92e467fb8fe70e652dee0af819c96e3240c2e24b6f81a617ec0dd85c096db2db45b7859916e108760dc83fd0452058410e4b798eda2bec3a74b7795fe1d3a5b2c41b22c916565bc859496bf2bac5acc3b314c92d3e60c8ae89667043c3a74b1f817a02ec2054b1d9a320aec5e14b1b8ede2d3a580d11d0ca1049e328874b0c6218cc1bc812700652bfe1ac835b00652bee1af8afa818f015c06480c695fb02f405f8710845708ac3604afb86c200ca576c7110e652b8618f8288936f2b844db85a7187d2b862d085991375270e4e189be8b37166c61e8b1d19552b7e897837906b200ca56bccf1091e324a439c87315dd1dee3bd8afa95a71dbc2a283610e9d2b1670a80330252154a2a1c16520ca15fc2a184709583025c2694ab582ca0e62557c12f06f52a8e3a6839a953f26d461b83b515f5293e5148a3797ae2fdc2cb8c1a94532c042ce859917991ede02887b687632be453783b113650eae5b48a6f075626ca083c10702121d3a50fc0bf019e08f24fac22f14512736106840a9387083c0f549bd946e2bea115c62f0ca218bc36284fb05e21c8c1154999876a312a4bbc10d0af921ce4de8c1a90af091c77a477b946e30da33bcd2f212d031e02a80c708160e622fbc5490b8108ae17a865105e2022c18a904d1c75077e0ef8ac483c718bc16686c103c6070490083db06421e3410d8fcc83c7078c1668b0e83c718bc16686c10d8a13ec56f84aa83bf309c4bb419387ce2b02011c1df0456008c0c982e70bed008e011835d16ee009483c85390ede450c09d8551181a351442b843b03c50b9e5ec8591180908ae11582e717e616745e942e7985e08ae0ef822b05ce2a540c9859d15450b9e0c980230ef60b9c43985cb149d0b9e0c98e91138508ae0c98acb05ce077a011c35d004a07041158e7d07ba1ad41ec851b00462bf2173c1930cee1d4c66082e719e2287c5a642e786ba00940e0822b1cfa0f741ec893f0a362bf2115c1c107ba1ad411582cf05cd19de1ae83748933188c2698d9f093239220efc5f7139a2eec01281df133219da4e6c9cd0bee064c8c689f4939b0d5c2fb8193214e27344e1c59d0b42270a4e6cc470b522732546cbc70b222fa2527cbeb0b3a2f2a115c025172208ac3114a3d8a6a172c2904a2f8ed61a1a511c57d1fbe15da324c3e71525078e31f81b903c6079c8798b330c91077e0ef89999d1204c41188999216207aa50bc1df0ced19261618648939f1d142a849998262067a4c1c0bd0176103242bcb7710ad25ee12f825b149d233620d847290e71d4c64d477b83262fe232fc6df0cbd192631185f11be2134a2fbc193186d148646688a2874f02fc30742e796ee00940e086b51cfa)) (q (ReplayFast.packedGroup 6 0x35c423f847b03ea360c6be8d8701e238c42798fed218a35cc14882ab1af235dc1708d7505fa037c7b88ec708aa2012928c2951ae5222e18684e108de11c42ad85710cae361410386ed21c22184445521381da065c75f801b1eea41fc43389a51e671e4c54f4b5d8cb6104c275846495cf156c2b892131b0a14b427682071e6519ae27080dd054a1c547f080648ccb19ac33249c9811607c24dbc131214526962cd89b716ba16a42d189c88b03269457383b517c915be29c85808ad315a42b78e94830b06440c246638c4e198a775c0d91dd5493e5fb8a1b023e2be26dbc5750e9d12ee25b8db70976360a25bc4bd096e36027c6c0dd1f1a4142926c17902ad3ad627f8eb50d0200c423b524b83ee15840ab524989ba186c23f8518a48f007c23850fd89da21a2833c4b720a21aa442488390925051e0238146a0a312dc8334ddb808201ba6ced0f905e936462768e0a9ab307148f14a478de241424b2c82f1cda004422e495d9bb60a8c6ac495987ba084c1eb422d845a188a49dcb75095648e43a7492d8e961ae48de49198c16367c069491794a2291c53448fb890211e46b248f38a722d12477c13d21f9232e46588fb07c623ba46ec8dd11e5161e48b85870b32259248bc9590b1a257246ec8dd127624b4490891711e30aec041807d010201fc0438d9d1b22123c0d689188d63110435848cb87c20f9c47845b391960ed447f411d891e1b3408e85b29b3f03146cf52458f26263a8b1c0830102458a6d3c7470e961a123cecfc70d8516d61a482f2835714dc2da41a9835206ac3ce4d419a82369a921c07d01020bba920c0c30182102291fc791131d47ae3a391ea9fb702dc7ed523d86ba32ba91dc08301021b12846c08100fe42327a7c8b11e9e4562907c7650c6a483a91cc031005e0d9a91bc62d0d0a1a3c34990f08d5b1b343b887570a6e123c44688810d59464e220919320e527ae3b289ea946700bc2a38a278b8a446c2df49e3944e17445194915922a278a91acbb3059230225d9c033038e2eca7bbc08101063dda8d5c2cd235648ce17a80e9013548c63478e4b0d7d48be3688718a45b0e0c7814b5996b2300a915c243052e09c2914c7a700b9489e2668ee6a21b189c886522581e60bda911c03b0b7d200e3658802a44303a40f843a38eda0e8a2c0cfe70b0128be3518a2ea43f18d4360521d8c6a1be4360521b81160bda90cc50d212d485e21485b9096528661ff8a18a42b14ec2a991c98b8a47242df521185920f72907c6f90d093e7e00e8f9ea41b010c04f520b888215420adc15b00652c062808b00a413128c9024ca1842a3282590cafb1641481e2a08b74a40344ac1508f16905314e421cc76f02ca15f204ec415092620a421c403d807a02728ffc53920c947de83c91f5808e15428f7c537222947a60b281a0a2f714048bd51e1867e0a2465dc6351975471639191dc8a3f147c26751c381020c6c66e4aa38e8a2a8a6e4c4eb241136660fc80e10f79364e18d82dc83b713c423a41d985020ac20eac1db03b207546cc41db9b26076c6e44da79b4e35fa8cecda503ae36a26d3cdab03ae369a71dc4eb1c7546566be8d751afe13ac1218e3b882611ec71d425784ae096459f497f92fe23dc12f890c92a31aa44a8512b806e44aa8c0c03700bd45ee190870ca2a30a6c712445580a21154434514f805a05028a2c1070281450687982d4a01f084c1e9900ea27713e48ad51318cde0a22897c80d065544b68798e789e2f3c5c195512b85420172891c7e3044d447605d80cf0a552aa62778aa8a233006c88c511b842a07223fcc24505c21fe23fbcd791ae61fdc6bb5119805e1132888c031005e0d9c78f4f0383ee3c0c0a8510b85f60cc2883c2ed04a543fe7ba90fb80363bea878c249062e0a1a875c0ef21ab0c441a450d3937e082c0f54c838216320a735c03f1cd542f627b842308ed42ce81a845f214f00340098e609f8711fc7e150a5883a240a640c62d1901428627686eea1370c7c1464b5796ae0ea4573509982ca068a83ed06115f62a5a833c4db0a29418631b846b0d15417627c84aaa0a71d343a3857aa0a318d4343504f895216fa826ce130561411e1f288869a133424356501b8bf2406a63ec75318f9410e17e91e8a083341481dc6d719193b4e104807f01ea3b4a7aac0e31ea93ca60258f28a0733a5414550258cea18227fdc3831ff5405627491709eb303c4029821b1eb14036040831701a53ffe271841708b9094616c82d504a21afa7fcc10b23413e661028f98899303ac27784c90136007c2554fdf8c5e1b027e6c0db00c13f2e369912c9f77231c1da88fc9f4b13ac1218e3a9ebb123435f4f15835a3c2a1e4c35107c20f22782c6a50e153bf623e8dfa92c739344b14edb8e961d0c1cf4799806e1e648064ec98ace386a762c31b21e645d275ac68115c132966528af89d3f0c048594c8f812e1352535c6cb191d28065358a009d1b1b2c89d48538eae214a2d6c7730b593a0e1868ec49a6f013c69b4e7f809a3b221fcc1f907f139f618a90149ceb0bf475a4e6d809a43aa71ec37f23a138ee32d8edb22d9389e243803900bd38963f887ad00ba00141374e1b82f245ec2408e59114e004400190249c071d4c87d4df98b9a22726f8c0471ce6050a225c0470895337607a8ef89967126c2df4b01862a436a50bca171a2a) (q (ReplayFast.packedGroup 6 0x7e40fb81f51af635b46b7807f21620df41c88d750cb60a647a58d891aee1e3472383d3163d44c66b98ea700a201ec26d80e110d220147779131053e297a898cea705220aac9298d751b1238f48bc83311af6195c3898fa89d4f0be417d82fd060235dc6ba8d8904920aac89842938526090c17e84dd00a2038c05f850109f636146c0807b1d4e35c40fd861710d23b8c3ef8ee124d611e46be91a524db05d41134ea780f61374028847f1d4e20cc7708ea51dc609b4102820106fa35b480f8d6e9d4f3a9c6c3526788fe01446bc80e3054200dc03087a710563af49338d7505fa090c7de826d1b120df428084fb1b0a36048738fff040a08042ad8d6d216235ba933c47f1af2038c150803700c21ec442687af101a1e9c41592670cae49a46c4850109f636146c0926b8aba3ffa934cd790542038c18092590e2a43e419682e11aed499e26c80e31e5e360427d8d890e2a106620c8518a49705cc6b651d3a16a02fc0188471236b19d46c34edf853e3b7a772c4e91dca361276fcedf1aea060c8e991b505f2029405780b305f60bfc18081571aee35ec6c48e5904921eb48958d35230a360c23f8fff08c6360432b86bb09f60a3c5dd83ff12e5474e41888351cb21ec4925815502ae35c400180a300ba474c69a51b59dbe35d40c191b51a6a036c241912b0f4e1f040aa8157002202c422e51b5830646d426e847f01c611740068a051ae2474e5268d86a36b060c6c19185016213ac27481571b1236143e4831f1dca208c1fb8d7aa30b45c487dcd7d1c623bee1558d869dbf060c17e8383230a090c8ec8d8923a61fc43fa8ebd1cb220d43d3915702aa055c6b780110006028c101820500fe117402e8d7b1b0a11fc69a83211eb2360a6d8ca4d1aea03b46ed8d7d05fa0a646b983830306090c8ec91d30fea20d48b84a4d864a12dc6c480ed00a6114c18f866f055643e4144828d1aee0074014835f1ae60bbc0358efb05c235b414f8561149a15fc7239070896f1b7487d8db11ada46d46bc8edf02ea46146ba82ab21f61b746d88d6d236a35e476f8175230a35d427580ed1bb635f423d917110623b8472c884b096e0df41c08d7b063a45f225bc05302aa055c07e81f30406081403f8d7b1b0a0c747ac80d31b0613e425b8f54a30b0c0427590010cb60e0c13987f10fea396441a918502a946d687d84eb1fda35f423d9171106220cc7708e591d4a212c8da817524ce35d4185865b070609d40078154a4cf3fb46be82ad01da499c1be8b02a4cf03b48ab81571ade07cc051820500fe3cfc6c284f909e643ac6c08d830e2641428dac2ad23693b7e07691a51afa43ec6b98edf1aea0aac0394f898d4a42ec6bb4edf85262d7432d88331d4a45ba6d8cd8921f603b40cb91a51afa3e246c18e2d1ae601cc00d82ad05563dd46bc8d751b620df45ae8edf23b13e260cb8f8922ff45fc6bc52659e7e45266ba925123293e266c484eb21f603b40cb91a51afa104c23f845d1dc2212c105871501c63e2287dc55b0ac235b4076820b032e05b400d8e2d00d6360c92982ad1af13a9e20b84e31ffe117c2ad8c831b12196c6ba82ab0ac235b4105819721f605b2641c55b24ca15846b6820b01da065c0b68c8302e2452400d8d6f06fa0c54190831b063e38b40358d791af635dc6ba8d830522038c1238ea6a4cb1404931c55d1b092c1607680531ece034c6b6820f1609498606e8060a4ab0bfc6bd5253a4a6495469a45e385c20a4c1964419890213ac44f8f2f08c60b8c6c085e3083236128bed17d00dd2c0e1538b0300dd497e166803b09f2485a92ec1610739496e7258d7e9c6f05ec76041b192e60ef41e98d6f01fa456476081b11b0a05d40bd81d31c6e35c28c4c079231144ee0c58e250fc61fcc1128d6d03a644ec1bf8d7b24b601e403b8d771ade042c86f525b90d239843d38005236548a603c807b1aee360427790c4a27709cc72b8ebd000248a2800c2931ae53fe632d84eb1dc23bbc22f801322d93ef6071830b05363cee2408dc89553131c5544f2d843613cc02980f1218a0c843c68e470106361c3908fc69dcb138c26e8d811b06020c7ac4e9b8b7639ba444c2fd009e39843dd8e9b0482091c43182df1aee1ba41a58e790d4a0f3c35a487d85c235ca41fc20703fe36142dd8d6e8ddb19b46c346eb9ada432c79d46b3843e07dc0fa8d6d098735bc0f88ff8846712d42618d7b03fe080c6b78d6d1ff208cc3c091ae898713e405180af03e61e347d48bbb08161c4c35286bb077a14546bb90011091106626e84c3111220dc770884708be3d542088013082612d420c8d7c89870c0438a84dd0dd9106627c808306021c5426e913b120616ec3528d6f03fe07d40fe8d731af635c46b684191aea196c14986e91f7a09ba20cc05503e61c54071831d0722034c0768d35054a495477290f11aed0b8e00683010e2a038c26e80510f7a3cb442688250a320b8c375432f854235ca171c5d3082e104c20c800d01c613740288d1d1a3e1b34261883f108621f445086b305c60cba92cd2551af1495e43186eca4ab0c040718291090237246ba871509ba35cc01b80610f4e1ebc41b880d065a0b7c1708d771cee1a94375525386021c5414880e3055635d46b9865b22de3bbc404833088ab085c22a816b003611fc2418d831c5a34d222ac077042e01542418d35032e) (ReplayFast.packedGroup 6 0x3c1c1de85791afe12dc6c483211dca034c641807f0032490447a8d6f1d7e0594941457980a603b48998d771ae6145c1568d790606090c1488265041a3dd413687ed1dba42ec3528fb51b121aa46c0909d084639bc34985790082423c22745799c9639bc2a0855b213a195c21192131ada4a7c6b78e9b0af1145e02980ed226635dc181820d1ae6090c13280731bb601bc0cb8d7d0032007c01a8d6d01a643741c18295064235e4177826d1b120b843f6919514921f9c237826320fe10d452540e381c635d415586752171038e27b8d8109e2360c27e84d900a603b41068fb51b12038c6bc8fed055a494493b40e3861635cc1218265009e360403d8d851b060a64071871522aa35f48668f7504da1fb43fa8eef1072213477191bf0bc2145a8aacd730486099407691a5032e3dd46b6826d1d4a45527dac321237613fc01580d29eeb0df40768d75070635b47ba81971f6939a61e181b49117362438a84e101c6195c17c80d10ab6222c6b6804d0406003c6ba83171aee495c877400f840601341c3811b1dc63ba4777800f04e9046e004800b0235178e38a80e305f20c7418c8d751aee40046b98ec71cd2178a445c46b11154a8e8bc8d72a5430be418883131aea35ec1238387253f09d43e391569783362427584ed09ce35fc6c28d81243e39bc83c85ed0bf22f0294ec7130e2a14b46c1529b83ee07e494ccd6d252f0e446bd4b33872205cc0868b32a52b0914181829704dd4a4607b8d8309b6137426f84e11b0235fc6c28d89084615c45c94eab9d56018279ec0ef1a6a00dc0798d7101ee360c06a80bd03ee05e49488d751e7a136c26e92931b0235fc144828f217a0a441be855b00ba3ab49264f3d81aa03bc69a80f31ae24a446ba817903ee00dc03c80bf017a3cf46bf929505120a3c148837d00ba382c3d383050f8235ec0ab838b0726156c62e4f3d81e635c40778d3502f207dc03c804b01ee360c06a80bf0176120470d85672302156c6c287a70f621eac434884d0fde0c1c6bd8d891f521e343898f3d0c194a5601880bf08e14a4e26d84dd09be36046bf8d850ad242f2948c1f706061fca947c17502f24a360b58d6c9e630bec1708f311e0d492e27d84ef1b12360c8f0cd8705520aac92c8d34a2bf156c2b3924aa03f081410081fb1ada35bc6b8901f2217499c69a4c8b863a00b40888c8b0e9e2c6c3b5828e991703ec017802d029601fc2ad831d00ae19e4144828f05220df46458d77251a05543e4880d1fce325c7238fa922be035438991e1221635e2946c1831ad9322e109838b063a09241e982dd0d72322c58d8e98a5171f04944837d072206046b652899c264a1e3378d86a50b0df41c89283a2ae35b2940c5711b0949fe10d878d0d761714307527d8fe635d293dc6a505b949e66c08d8301c635e47f682ad24ef35f426890cd14e7121453951ed8ab60c2c93b91ed1ae549de3f88e590706055a93ac00f04dd30c642588471d9e30c2939c29100de35cc00f9271052a35d2938c675217211c246ac48111aa49be32b870f0e46361a935c05301de034a71bc37d072238dc6b6525b86fa0ef41ff83f31af544c66c2855d2261469e1de916983a60722898cd850dda012c06a91a7226212046c190c901ee35c48b48d7903f6360403d90e71c1e0bf43868d7aa34f361411f8611046a35c40fd85e8a2d320dc11f86ed017e44c423e84811afa360c6c3841d01ee38ac26385270e4235e42d584ad0e26362435288b7060235ec37483910cb635d2898c165179139d61518d729c1f07e417f8868903f35e40ba80d51f851fbe03c83051dc51bb60b0805502ea0df426c838d1a6a45a43768d7f09c613ac73a8d811b1235d4041831f01a51bb60b284d908ea01540b2838d034a44c46c18d350dda362427384ed1b02361404187ef205e0a146ba47ef82ca496c05880b30a0a05840ba837d0fde35ec8d38d7107ee207c3d58eef1c1d469e02a90c91ce93d1e17e83031af23d1c6bb47ef80aa138c27484eb1b0236146c4808322d2391a1c6c165032e469c6c187ef1af60e341ca92531afe13ac77283211b11494e2138e28a34f0594898516982ca45a40d280f12262360a8b4d0c92263137426d84e11afe36046c486ed21791fbe3f780f1034939d605380b309b2120c27184eb1b02362404180d306360c546bb8d79048e0a6c1368eab00c91fbe6b8816502ba058402a817506fa02c426c85851afe138c27484eb1b0236146c4808301a60c7c18d83151aea35dc6bc8247053239d43f781d3234235ba2c2ce29238245a45468584a1630a946bc9051a352361a7e1d12b1ae51b8623f86e09f2f0a7c6b946e181c2087c20b805109b601ec02986e11af23a9c898883b10963b8c0fc81fb03ee07d46bd8d851ada35bc924807f09b61c4c38a8d891c8e42fc35284970b5607c47cb46e181c2105c26d805301de3fb486692531b0a1b840fc81f703ea35ec6b68d6f00fe391c7e18d8910963b847ff845f0ab6196c858870d872235d2370d2531b0a3fb48668d7d01c2105c02884db00f6469c22f882d1dc220e44258ee30926414417c86a50e261b846c485010f021c328d3c505091a3fb426890cd01de0ab432b806f14e635cc00e8295234e35d2929cfed219a038426d86170a26212c770926aa2633b847ff926309b6105c770845f1ffe156c77780532262)))) (q (q (ReplayFast.packedGroup 6 0x38423c8d9908be35ec41882130436396407e8f991b0936c614880bb019a42da294c0cd1ee5054e69a81f31ae600dc7da85291af6083410b8213043635c46b680fd1b0a03642af805d1d5a054a294cd351f6a09246bb824b07da36c46b882091ade0f7c2944db1849235dc69a8fb51ae600dc06c805d0f5e20348ef8db09f6b35cc1508db19b0e36c46bc4f75819a3dd40b0928705193dd605d80cd00d600747b9d28705113d9e105818f1ae13d962ae90151ec717a47acc86110613a0e0c58d710416432a52acd6d0416062c6b8481d9d0635e2050c29114aa3bec6bd82911a6a207403b8001001202846b782091ae205e402e8f078f4e1f0480b481d9a6a05fc69a8d7b103a35c47838f0f806e35ca783c20f1b0a13b41868291009a07cc7618edf81b61f62706c2a91b0d207669a8d7b061a07cc06c8d87055235e46b9912b0702207252ac2131ade01dc77d8d351c1a29546b94e0d86021f62528c37d0176033414390f1051a35dc6b98079060e374c52a8a511a69374e1c08d7a9b7b39d469a4db1817619bc6cecd9d1fa936660f9830d09d636442b38d85042a35bc07e80771cfd36467368a0500f200346bb84650cae43e2641cef11add2c0e58d846e9337087c0a58d7b03360e044cd40ff81fe01dc0f983811cfd295e7d98d7c94ab083410d8d711b223612528c27b216925360378d34922f13fc23b48e7860e362417d8d79250e3cf20cbc1970bc2360a0cbcfed1afa038c6b883911af64a6c1be88e70cea065c23c8d7e91cf0a9c1888f630511065e32b86750cde35fc6c484dd08260c340cb845e902b03cc7b346198522141415582a90cde34d46bc8d73006e18646bf848124c21e9c3d78ef31cc6203493380d79a6a035c6bc831f0e161a9485d8d771c260df440a8d6d072235ec17f83f106560ef416f8e1e902b12dc6bc4619806e19bc28284ff0c1218646be86a5090e49843d38ef3104e42ec6bb91dd1b0212ec26d841509251f666c382a91af1186618f84ff0e15074e0718d7101c205ec02986190cae196c6c48d870dc236043ec80ef1af20bf40e991d88fb313ec04183211c8e034c6c282130ace35bc03b8f39129a35dc17e91c51af11866121827103a7074c3f843f3855a3c6a1dcc31d01e2038c6b881f71fb638c40378f591afa00746c284130512159c32b919b02ad08967f68d7d08260df418e8ee501de038c6b88fdb02f607dc02986e108f2360422f88311cb2055c0a8856701fa43ac1a08d85042a13e476641e181c635c40bd81f700a20e044738d8309ba03845268d7503c20a4414f8d871af23fb4077831100de35f400e841308f20a2432b866f08be36244188835061a396448b8d9883c301440718d7103ee05ec26e80e1149a35d41c081d314a21f247678823102a1f843f783b9044e08946bb836d0c3209240f08077016a0bfc1868d791b120a9c9438ae083c307843ec881712ae0fca528c0e31ae207dc028815702a2159c00480fd1b0a02d403f821505fe0c346bc8d8901de3d920e9c0e31ae203840bd81f71cb21f8c0ab8151044a159c07d80fd03a636148d08d810dc2361a526c38104860a54184826d0fe23bbc72c8ee3122f00240a848e78702038c6b881f70af235d4121829506123fd413645798af243ea408c0df05fe0e040bd81f705be0bbc7b982b9101220144058ecf1022398c3f18ec107720fbc113822506da255c2ea8dd28af303c41c080e31ae20fb40fb814b085e15e44338dbd1b0e0aac2f08d7905fe194c6bc829f14a2239c028891714d2097c1778e9d21f213ac3378d888bc30aac1888f1a8af32c0c6bc829f1df6295228bc3811ad912de2b08ede832f3fcc41840e39b0e03b40718d7f096e145c6c48d7b0af235e41568183862a3c3a071c0ed01c635d41559271003e01ba071c0ed1ae609940718d7b0612293414882ad1af20dfc71e87f11dde3964409880914ae36242f091bb1aee007c21182e11d7e0cac0cb818324f1295e6b98a4d0522038c6bd8e3d1dde20243f888131cb20ab46bc837f04ca3a7c6c18a570307060c6b64a5781da35cc526829101c635ec71e8eef10120ab46bc8e9f1b0613c43f888610416065c7db8ebf003e2b9a0c1cd7b0296060c10183990776055c2af8e0d0c3e3612526c0e31af609940768ddb00e601bc6be8175032e007c9288d6d073246ec1c382031b12295c2428d8323da38a22bcc4b7149a36246ba8579190613a426e8d851b061c847224c8381da376c6be8a4d1aea12dc6c48ea7190645c46d888331ada3a947da4517896e36247838d751eea0ab46b98d790a2e13d41498d829eeb12dc6c483211dca320c7838d7501da376c6be917110663a947ba8d7905fa36c46b68fb5a1fe0df47d8d1d91ae53dd61908f0e9e0f03b47838efb00dd3c1e77d801d063a0a246c386750cde35fc25b8d88960b3ec40ab40e381c6145a525d09d1b0123d6238841b1af9178627f80ed00a60204899831b1af6034c7b3830903e6083c1048d6d1b0a0e1c07e900b1fae1f222bccd73052238f477788090fe2208472c82ad1af20dfc18484b71b1215e46bb808106361784067820904162c149418d6e8bc30c6c04080ed00a6470c6c1829301a515e66b982e10656028c1fb451781da35cc121826500a608348998d770606145c14882ad1af20bbc7ba82e104da1fb43f88edd1cb2) (ReplayFast.packedGroup 6 0x1ecc14b8d7281c303fc6c180dd014235d40f980e30416083469a8d6d167635ea06ec0dd01c20952133c0e31ae105a632b81691a6a038c6b881d31afe03fc6c180a11aea033c05d847108ea427400f841b084a156c6c084d11d7e01ec866817502c635b469b8d7b0426086c6b785c71b0a16bc61c41698cae074c6bf80a11aea07cc067816908e2427420d8d811afa01ec01c829d1e5105a60508d75061209ac1338d7b0a52157c0b443f3853a1e6a0e9c0ff1b06074c6b6820b1ae208646c286170c460fcc23f855d1376058c62443f383a63d9c6b641d381fe360c26e80a11aea013c0f983f31ae203840e985671b0a086c10a8d7b1ade03f4184838700ee3b8c73f8eef02ea05e469a80a11aea02ec0398d73052247420e9c7291af603fc6c183f31ae213740708e1b1a6a02846ba8d73052a0e0c0e9472981fe360c1f98d7109ba038470d8f651a690fce07f8d8309ba02846ba80e30412083c1068d351ade36146bd80dd0ace22d207fc0ff1b0d06a689187f081ff03fc69a80e31ae202846ba83f31af20bf406f81a887e703341f941a981fe34d46b980e31ae202846ba81a902f635b410b8211043220146bd8d6f1b0a3bbc03b857921c906a60508d75117636142bc872900ee00246b78211042635b46bd81a9070e204245dc8bb043235b245dc2151ade086c6bd80a11aea0e1c78688118f8e20422bcc4e90af235fa408c0a11f6235d2394cd73014235d402781f3016a1eec72c8ea5100a1ca46b64805814235d410b8d7b06fe4762394cd73014235d402781f3035203f41098a4d1af506a60508d7503e63f7207fc0a11aea03fc6bd8217042614a46b68d6f035239647d341a981fe35ec294820d1ae2036405081a91ae915e627684e508b336243948d8083531eb422c40ff9b0e02846ba81f3019e02ec18481a91ada084410c820b1ade36146b8807701b215e407f8d790e5e20143ef82270c2214b2402c0a11aea013c0f990e710d2360427684e91b1235fc394c423237503fe2bc81a91ada082c6b880d9042235bc03b82191b0a361c0508d7503e6033c05d829b01fe089c308852d014235d4184804f03e61c4c39088bb1b1243f440240ff8af206a46b6820b1ae203641088d6f00ee08646c280a11aea0c2402781f30fbe1f8c4348e2509d2195c07f8d7e8af329540d4ce83014235d41c3830903e615e40d48d7101b21fca2bcc0a11aea1f24752829d014235d41c391d11ae5157e75680648a53083410b8d7102f235b222ccf191ae50ee687982dc851b0b7425983bd1f9d03fe2728a4a8143028407f8d7101c6082c8658d3481ff03fc12e818b014303fc3ec80a101b7037c06d82559ae2038c69a40a181fe028440487ab04aa097677d8d3481430c9405080ff051a09741dc8d7f1ae60adc33a8e131aee0bec79043b984ba0ee43e0828d08b235ec17f832b05be0bfc69a8325077220dc73180a101fe07cc0668d73056e054c17083811aee35b41248e1305ae086432b866f0d4a36148508d8888b307cc10b8213043635b407e91991b090ee63d3825504ba34d2199c2fb05c23dc212ecefb01fd095607f8d87055235e406d8fc2814303fc6b980a10fb107866be8e351afd06a610582091ada3b046b740a1814234d401b837d051a07cc06d805d0f4e398c3e0816902a635ea0b4c20d042e084c6b88c831ad9054e06d82ff24020fbc16f82e10351028607f828106fa07cc07182a702a635c46b98d6d014236240b487c91d82055c6b7855b0426435c6bd81e11afd05a607f80a11b1235e406f8d73050209e41be828d104620340b48d7b102240ac8ef81a99aee0ef470f41699af2033c20383fd1f2a2eec38986a506661fdc16f8e7882a703fc433828106fa038c6b882a71af2037c6b9828d03e6033c10b8211071e0e5c0b481611af635bc0f488c5132e26a44c88c5d119226bc17f8d7f08b6116474e83f904aa09740d440ff81fe054c69a857902c202ec039415381fe082c6b8818b1e1e03fc1058d7101b2012c10c8d85042235bc10b8d7b051a07cc05d80cd00ba1e9c3d787ab1de620340a9828721e209046bb8d7323be1fbc15e8d7909da137c16f83451b121ca46c1415381fe0a340b0899481ff0a346b681531b120ee452880fe877329646c3857902a636246b680bb019a14a46bf83b90cae42da294c0cd23a6060633a828881ff35b414681f31a6a3a0c07f80d90abe060472c87ad1e1e01720a9c1530a513dd60bf8d3494b335b440ec0e3043f05ec6b84153817600740378d6d1a6a207469a8d6d043e05e40ce8152903b05fc07fcd71041a35ec1078d85041235bc0668a5905120a1c294865706fa362476084ed061a1f2407f886301b6207252ccd71041a35ec1048d6f051a092c1248d7707be0f0c52c455f9a6a156c1468e830abe15846c28d7f042a083c75a8d6f1ae2362406c8a511ee73c3c78e4f6583c235ca6d8c0cf0176468c0374579817603348be428d83e602ec06682910af235b410c820b1b0a35c46de8db1051a3dd430a8d891b0e13b46ed86751afa3d946bf4db19b7a15e46b68d73053e361c0cb8d789b3345fc6c345799b3215e46de4d9985220334143801d017601bc6de45799b62195c14880bb1b0e19bc33a8d891afe0ee40ba8072877313ac05d8ddb1afa0df40718d711b32360c6b983b90af235ea6ccc4eb0826)) (q (ReplayFast.packedGroup 6 0x219401b85e71a6a185c1334a518616362405084f51e8d29263c486b90e9d26ee27d86b721d1260e8ee8d76849b260c2b48d85049a0924018801d08e236246bb80bf09ee360436386a9132e34d4155806e932f184c2458c590f2631b24c1c03108e51f761af87dd14211c36026804f0e1a35b24a4c4e109d6139c6c18d7f1b02020c45448c99ae203546bc817903ee0df405082a51db2208c92d88c902a239643d68fc2919305e40fb80fb000603f48b48eec918b0c146bb48bb863e02841c88f57130636143c484df03f6185c2f4855b1666093433c828e916b35c4050814b03ee405c0a8819b1af60df42048e8f0f15227e10187ab009a03743f78d770f4e20ac004801110d20c2417f8d751af222d469a889f1c1a43e244fc6570d02227c6bf48b5854e4a1c87c48498406013406e81791e1e20743d387ab10561f0492681510ab6002400888111b123ad46bf84dd113e1fbc32b90f91aed207606e848b00bd2046270830d1dc5201614d8fcc8e5303742828d810976136c289455f9aea090c6bf916d0fea3bbc41a855f24c605d40d48d8301ba35d46bf824322da1fd442680e31ae2465492487151af217867f68d868abf13ac185865b02ea013c5ae846508c635f400680410abe36140d4847f1b05157e0718d7103f63b8c06a80df00de35e41568d868a53038c6b880f7055a01cc0ba81a91b0a07ec05080531fb6141c6c484ed00de007c7f68d7d1ae61cbc32b85e11aea090c18585291afe13c4719846f24a218442ad8ffd04dd14a69288e3a8a0f0c5477c447b81b2063402f447581c634d46ba829d1aea195c0718d35090613ac0c8847522de35ca23ac7f51d7a20d43d3845f000e018a212c48101ba13ac1838425040e08140fd8d7b1ada35c418984750cae11ea23ac31309020374275847508f711ec1488dc91c1a35d223dc0f301ba0d24389855d0c2638fc23144758cb6361c6ba82a9072247c2212c48101ba13ac028830700f221a43d38d73006e39d40304333a1f20a246bb8241057f0c1c60c427181ba028432b826b1a6a12041388d7506220aa487c914705120d146b98d770a0213e412082df006e36246c083070d520afc3fd87ab05460182138c26b1a6a195c26e80dd00a2028432d8d890a020c543858fa90d4a35ec1388f4301a635dc03f82471dea35ba138c30900aa35b410187f284d7028407182ad1ae23f6c3708d8109f23cfc9358d75062a196c6c4420b817a13e435d8afd242e1e1c87982f705ad06a66c380f109e605a46bf8053014235cc0d48d79055a3fb47ed8d7d01a63cfc209847b062a35d46c492511f4906a66b980f109e605a46bf80e31ae2037c753820b1c620a441558d7504d6362479687211af614b40fc8e3d0c2206a2135c0e31ae2090c06f8053014245b43f88eef0fc6202419983311aee4a7486286111af607e4113420b9ae603c427981691afe014c0508d7d08f6082c6c0808301a60a7c1358d89232a0aac52f426b864a35cc18d8d7705de301210cce6d08b9082e0b48d7f1afa11ec75380e31ae2037c1928d7301e213cc02980a1053e082c80682ab1aee0bbc1708a48841735fc271807b00a2038c6b88d75232a36247968d7b03f23a8c71e416981c605a400f8d87042e38b4105819e842f007c4558d791d4e038c6b880df0846360403d841b1afa109401780a11b06134425d84db0c36121428989491092211c41c88691c1e46fc0fb81f51af616ac6b68d6f1f5a15c40b98907187d082e2b8858482d32e7c0b481f3a36a35d20e9c0a105f20c049358d7882d313f4237857101c205a46c440ff9d4a452a070c0e31ae235b40fb91ec814307cc0508d7501fe360c06e80e1041634d40718d7103a6361410c821b042a35b46bd8d6f01fa0c241c38077042e39fc2838f02842f074c6c282191ada082c107c81d1a69074e1058d3501fe360c06e81d31afe02846ba81f3019e02ec26f820f02ea3afc6b9801f08e2195c13591791b31083e07f8d83041634d40718d710c2e137c06e80a11aea013c0f9820f1ada085c1088d7b1ade0c2403b8eb2841f03fc6c184df041634d40718d7101ba074c6bf80a11aea033c10782131af60c241c385290cae11d484e855b1b0201ec502420f814235d41058d351ae6090c6b780ff1b06038c6b8861709be074c6bf81f3019e0e0c7d382950f921f2c752886504e2195c23a909d0ab636042d785e48417038407f848b1b0505a68dd8d8681c302846ba80ff1b06038426f8d85043635ec10c8d6d070e083c6b8821501fa037430d817d1e05038607f8d8301ba03846b881691af6085c6b6817b0436361430b821301fa02849168d7482d303fc6c180dd02d2082c69a826b01c235c40508d75009e07cc18480b50fc614a46b682191b0a185c7b382268a5302846ba80ff1b06037413581f30612074c6bf8387001e395c2ad82911b6109ae07f8d8301ba074c6bf80a11aea033c03d8077015636046b784230422084c6b68d7b001e156c237420b81c235c407f8d8301ba02846ba820b00ee00040048d6f0422084c6b68d7b02f2479c809420b9b0e03846b880ff1b0603740e98d7f014235d4067820b1b1219b43048d7d04d60c2418182fd1af635dc6bc821b0a5247146c28e270976185c791426b81fe360c06e8169014235d40f98f40841703fc6c180dd02d202846ba81f30616) (q (ReplayFast.packedGroup 6 0x39bc6c0445787b20b721f7d14b1d961fc2055c10b1ade01dc087810d002a02ac1be839702ba0e443a78d7b03fe12dc6bf805107de0a0405686351b12179c4b984eb1aee0f0c22b87bb10463e0222bc9731aee006c01080270142035406e80d300d6360c2778d351b0242c43548a5a87df12dc6bf80ab0722059c1cb810b1ade043c010802701420fbc06a80dd01a6360c27784f509e636042e38d850f1e16bc6758cc687df12dc6bf8051021635bc05583911af607fc086810f072e1d3c1be8077002a19ec6c484571b0613743dd882303fe00540168f8107de35dc1de86b91b25115e0858d6f01560df41c88d7b096e35fc01682890cf63624148805103fe05740b38077002a008401380a119ba13d46b880d301e234d40c589af1352116c22b88988cf701440ff8077002a13ac3dd882303fe00541fb45e59c1a496225bc10b1ade02ac1c88d7b03fe043408783970e9e059c1be8077002a00bc33d8917217a11dc6c084d909e213f46c18d850b8e1e3c06e85af12de3c42055c10f021a00b414780ab1afe05c633d86830e9d02ae087810d005a0a3c0568d89050e042c6b7801502e23bec69a8edf015608046c284f31b06179492c425d892e09561de927a815702b477d8d351b1213ac028829100ee02ac0c34171805a0a1c12e80270042028406980d5021e0434016828f015a36242758051050e0a440858d6f00ee00540558171030f3c3c7614171804e008405080d3040207d46c28d712192436c92c40ab814205d40b8876b0e9e02963348d86802b0be40528d89005a00540559287051d02ae0528d89002a4a1c1be81871afe005417c802d051238346bc82ff1af60e446b684b71ae50296055801505f200b436e83011af2029481482259c1a0a22052c3011af20c346bd81870156005417c802d0142029414782870552483c20640a581560c1c6bb86bd060235e41868d7b0dba061c6bf8015016602bc05282f901f600b41be836107220e4c3a78d6d0a92044c6b782550cae0a0434286e71a6a14a41128d828dcf05fc46881511afa396471587ad1b0635cc240918084ab0a2414882a71ae634d401b817f1e39061e055801504aa36040e98d89061a061c6bd41d3805e00b486386810d6e0d843734187804e0be401080a104aa360427b80d301560054017801b005a0c1c18081d31aee35e435e90dd0fa20a3c143868306720b5466b8e8f1666061a3e8c2551b0213dc05583071aee1af40178361160509560558015091a09541b087d11af60e443eb8d89060235e482886be8faf35b40178681122e151464581148fa30d840558015005e0c341828d891aee1a0435c86e79636245a33cc3d31add1996010802701e23d7a12ac48d0156005417c802d051e431c81440ab802a0be401680ab1b120c046bc82550bcb38341434255802a02ac6c483071aee25cc1868d7b07a635bc01780270042006c55583bd01f602841be839107fe35b408a85490bca35fc74b8e6f1b0a36048ac87d11d9e3b0471b817f04a9179601780270042006c00a80ab1b120c1c6bb897315560c346bd83d3072204542a483011af239dc1bc82f90bca3604259925f017e492c1a445e5805e009c010801b002a02ac6c483071aee25cc555830d1af60f4c1c881150a8a15240168e151ada0df46b783011af202bc17c80fb014212342f28d851eb6134c6c186650ac219e40ac466588f239cc6be45e58b5e159c81686e7198502ae00a82f901f600b405584f509fe140427d8d831afe36146c085e5051e0df423f86651ada159c7cc86799cb63ffa332c02d002a0be42f2828f0216043c1cb83911af63b1446245e786c2042c1c883d88bcb4a1c00a40ab802a0be40108027005a028406980ab05ba35dc17d8d79250e1786385833f051102ae01382f9004202840698015005e006c0168aab015602b4147870b05121c4419f83ff24aa35e2056c6791b5902ae01780270042006c55583bd002a0be407d802d0142043c2a481130a8a35b42598d6f1b0202ac32b86811afe0f647a78f8f1b0902ae147871107fe45d458c4015814a0be407d802f00360084013802d014235d4185830905fa0c0c6c48d7b1af235dc00a90dd01a649ac6b88d3501560ef455583d31ade02b416b8ecd1ae642fc3858d8504ce043c2a48d6d096605e46c08f191b664562133c6651b0d02b66ba83031aee0c246bd80ab07a600bc013802100362aac00a830b1b1200b405086b9015a3614133854519ae15cc08a42678f1a49fc2a4860e815b35d41818d770616362435d8d810d4a0c246bd80ab07a635bc1de82fd1af2009c00a802121ba35c45288d83016602bc07d802f0c2e16bc8ac87d7107a219424b85e5082e156c5c98d7e815735d417e8d790142009c17c801524d634d41848d7b004243746b88a511b060c0c6bb830b1b1202cc052802f005a0b7435c840920be0d8458d878d14921be46c2810f122e35b47648d7e802b35d41848d7b05f20284133840b0616362427d8d8109fe35fc20b85011b0a00845288d83060635dc17e8d79061235ec05680ab01f60ef41e98d6f0b5e45643e887d7107a46fc6be8d730486005401b85e11a69099e1858d8909f6360427f8d7f082e14046c2802114a2360c1818d77061235ec05980af015a02ac17c80fb005a1bfc16e83bd07a635cc6b782430b5e45643e887d7002a) (ReplayFast.packedGroup 6 0x36406980d5070a35ec0558d75009e042c6b78077021e043400a802f03d20f1435281b31b020e241ca85250e9e1ae44968d7706fa059c1238f4b0fda3bbc76e88391dc60b040d7825c872b07a405083851af60e5420643898142042c086810f070a35ec1e281b31b0207a432b867d071235fa0d9c6b70d7606cc3a743c583d203641c28d7b021e04341338bba8713088401380210142036406980d5070a35ec0558d75021635bc00a80fb09c60e246c283bf03ea35c407190c908fe1e6c69a43bf809e01dc72b87bb21660df475284548713013c03b82011cae02d41be87d3081e0ef48ac41e98442009c01080a101b2034c06a83851af602ac6ba804f021635bc03b810f021a005407d802f005a1e243c6874f1b0a08040f48d8109ca16bc05a87bb0f7a1f4c4308ea5107a45642f583bd0ab6097416e8d771f263d2a12ec6a50c6a125c48b84171afd088601380a101b202ac6ba90011af249ac06f41e98d6e1f420d9c789072a46f206cc0ab1aea494406c40df853a34d206cc0ab1aea036412e8d7709b2013c0858d6f00ee043c00a80df1afe13f427b84ff1b0a171c6c08d89040216bc35487bb07123a947a5837b16520ea467640df81be360c0558d7501b209746bb824709b2013c0858d6f00ee005407d8d1d1a3e07a46c4850109f636146c082010b5e11fc20b80b51dc61ef473087d31dc220f432c865d22b206cc7ff849709220efc1e285630d4e3d220f4c24709b2042c6b7801522da196c3fa9189106a08042868d85082e13e46c040df81b209746bb84d9017e0e146bd80ab1aea042c6b78015004e13c47be84f31afe36246c2865b0402462206cc0ab1aea042c6b7810f01ba116c6c18d8909e213cc2778d7f1b0a171c6c0865b0b5e494406f8d3501b235c42418475189d037e6b780dd1b0613bc6c084f31b0a16bc2788d8901c635c40f480df1af2088429486888443038c6b88d7501ba360c2788d7f0cb628ac11089d30abe35ca12ec4d9015635d40858d6f002a097410081f51b0a35c428084fd09e6038c6c48d7f1b0634d432d847f07e5097626c80bf015635d4027810b1ade01dc0868015016a1eec77187bd0fa63a944318ee1107a09746c483ef09ee13e42778d7f1b06196c286801322da0a448008d790b5a1a9475786e88b5b00b416e837900760d22286c4d908fe117a1f7c10b1ade01dc00a84d9015635d402780b50fa61ef441e825d1b123b8c77087bb1d4a02fc1c28d7b01f6006c0168d8107120b741de91591b0a13f42798d7f1b06196c20b8f2f08be34d422a815d1d7d0e266c08d8909b201dc00a804f0f7a20f47718ee10f76218c352906d071216bc6c284fd09e635fc6c1865b082e1ba422f850d09250e2626c802f0036125c24a8415096a11346be425d89b203ec01684ff0a0213ec6bf8d851b0216bc8ac841704b90e160558d75009e042c6b78077021a005407d802d07da07fc1f7845b0cf61f4c1c284d909fe140427d87bd1afe36146c0883d0b5e456420b83c30bce125a1c2c3ef021e0434133802700420284069867b0fa60fbc22d810b1ade07fc1f680ab1aea043c08680fb005e00b429287d7070a36043da84571c9235dc2d58e68870b00bc1f787d70d0635fc22d810b1ade01dc00a81ff015635d4027810d021e009c01080a101a614943de883d0f761ffc33d88210fa60fb407d802d1a3a105c37984570e2235dc3c3824707863ae47c082bd0e9e3bd40da83eb07120e1431286cf0b591bce02780a10d4a125c2d587fd0e9e1ae437947fd8f0e15cc30747d787de116c0858d6f00ee00540ff80ab1aea013c017810d021e009c01080a101a614943de883d0cf61f4c1f680fb005a36143eb8d810b5e45641e18d7708ae1ae4352874f092e105c6bf8575122d1f5e6b787b50fa3170425947b5809e1a9435d86f390ae35da292c5251b0a13a42728d7f1b021b9e48b89bb1b6d149605086831afe13746c1852509c63602292c6e70a46149448188bf0de61d3c2b9860c8d0715c448b467b87de116c0858d6f03fe02ac6ba804f00ee043c0868015005e02d43418d850cf6137426d8d7f1b0215c433e90bc8cf700bc086810f07de042c6b781ff00ee00540558d75009e116c05a80270042028426c80d30d06361440587f107da00b46c18f5b01e235e469a829b06621c4c33d8d7f09c6360437386571d8e35dc35d84568dcf1c2c38786b70f0e1d3a341c4e91afe19ee33e8fe688b7008401380a101aa037406984f51b050fbe0858d6f015635d40108027014236241f780d501ba034c6c184f109e613bc6bf8d851b0216bc2ae845a8bcf1a9422b8d7688b743b47ac88b687df36241f780ab1aea013c0858d6f00ee00540ff845b0f763a941bf8fb088b7043408584ed09d6139c6c28d7f1b0239c485e43ef9b1202ac6ba804f021600bc32b845b0ed60fbc2f384e109d6360c7148d7e8bcf1a9432b8d891ade07fc03b80150f76218c37743ef821635bc1f680ab1aea043401684571aee0dfc1f7445b8cae36240858d6f03fe0fb40558d75009e01dc087810d002a03ec017802d0e9e18d431684571aee0f7c12383c308b60af416086a91b0212dc05a91890fa606d42d58d731c9209643c78bb6896f0434085802f09da13842758d851b0635fc7388e2888b701dc00a80fb0ffa3b743e987b5036a13ac27385ab1afe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13746c48d851b060c7c66e8f5b051e034c1b080f1022a34d42a4854511920e9a05ac1a700be35fc0278021004e00b40508395063a0efc05a8d7904ea0a1c1be8361022a15242a2820f09b213ac27480d31b1236143c683a6841f013c6b681fd00ee005407d8e7f0f42083a13ac0b51af2069c1ca831d077e013c6b681fd00ee017c6bf804d002a4a1c6c48efb09d634d44348d730f4e05fc89540b5805a02d47068e66816b01dc0278d6d03fa00540d38395063a0efc026805f1afe09d46c184dd016a39642b0928484eb069c1ca831d00be013c0108027014203dc283827505523c6a1dfc65700be35fc0278d6d01f60084013802d0142035406e80db08b6034c6c18d7904ea13cc27782a91cce36146c0837d20590e5602781a71b8600b46c3839501b635e41548e6706c20e721cacd7b1b0e19bc6c4810d0713017c6bf84eb070b017c6bf804f1ada01dc0fe80fb002a09fe2b08ee884eb370c6d386850e9204520b8c4f11b05043e02783831ad9017e02f804f1ada043c8da817084ab35ec8628d76843f013c6b68021004e028410f4171805e05c4238421f9f9203dc6bd8f3f070e35d20f9c7130e2a3ea46c441b3807203747c685151b0212d48a6417180be0df40278d6d005a0344147810f870635d202fc05f09fa36140278d6d09b208142788d8301ba03ec00a84f71b0201ec73f8175017e006c75f8f7480bf013c6b68015005e006c050846f08e2156c32b805f1b06043c69a80e30cca03c46b8806f1d7e07dc148827f02ea2c146ba410f821e35e406d802f08e2195c237804f002a432c12a8e5922a207ca087c05f1b0600bc238846f0042009c05081b301ee141c7a18bc080bf00bc238865708de013c6b6801501ba05c46c2821f1a6a0e1412a90cb091635e43e48e59021e3a943d68d7500be001413a421f81c6087c0b44385805e11bc027801504aa1f2472c90cb1d4a122c3d6828d04ce35d20b8c0dd005e11c432b846f0a8a156c0278d6d002a03ec10284df1dd201dc08d8d6f1aea04440b8428d81b6389c6be90251b0d043e013802d014206cc1888f3f115225240878d8284cf0a6c402800504d909560278d6d01f6156c86581548367013c6b680fb005e06cc1888313061e35d46bd8d7708de11c42ad865711b2074e3e3914a8367013c6b6801501f600bc01080270142034c93580d501e634d46b8817903ee39fc03b8d6f0222044c70b8d86821f136c6c48d810d02074c2f0410d809e145a085c17108e10366147847706fa156c8ab40ab8faa208c803404f802a03ec017810b021a043c6b78077015606cc06c8d89062a0c8418d831f1af235ec6bb8d7501b60f0c027826704aa35fc3418d850dce36048ac84e51d75095605580d91b120c546bc831f1aea0a641908d7b063635dc7e880ab01b2362418f8d75009e042c6b783211af60c6c6bb83c3048e0c546bc80db0366034403b801501f600bc3f68eef1dba1f3c77182c1036a138c352825484cf03646c4810f021a099a06cc0ab01b235e4189830f062235ec6bb8d75051a1fb41c2865706fe452a1c2c28d0fda02ac06c8d79062235d41898d7b061e35dc1c28d7f06fe22ca1c2c0ab01a23ada146c10b1ade02ac06c8d79062635ec1878d7707860c446ba82470366034400a80fb005e3b743e782c1036a1a9435482558b5612cc6c040d981560344087810d005e00b406c8d7504aa35fc146817108ee059c145428d84aa35fc06c8d7501560344017827f08e109560858d6f015603646ba831d1af60c5c6bb83c30366036c03b801504aa34d402584eb07ea02d212ac10b1ade02ac06c8d75063a35ec18b8d77078602f400d8fd301b61fe46b940d9815602f400d80d905220a6c4a640d9836602ac068810b1ade01dc00a802f01b2361427682211afe3ee406d91891aee0c648dc8d7a8443036c32d92a283d31ecc7948657007223d206cc02f01b213842758d83051a35fa06cc04f01b606cc055810b1ade01dc087810d002a00bc3dd8ea501b235ec0d9810b1ade01dc05580d1005e3e8c6bf865b2371036606883191aee091c8b680d91afd06ce05580d1017a042c6b7810f021a00540178021004e028c10081f503fe36146b88d7b1c8e038c86e831d1b1234d46bc8d75053603646bf84831b9103662b88d870ce211da055c10b1ade00bc06c82551afe02ac1008fa31b0902ae01380210142036406981e91ae243240d98d89102a35e438a84e1044203541c28d7b015635d40858d6f00ee0e2444441e98366362425b81e8851b15c471441e9821635bc0fa838903d236040d98d890442009c01080a101b2034c06a80ab1aea013c03b801501f600bc01680b50f761f4c43191890dde35dc352828c871309546bf80d9005e3ee212ac1e91b0206cc6c48221004e008405080d901a603541c28d7b015635d4027810b1ade01dc0878015005e196c27583891ae207d43dd83bf10c61f4435286ee83d306cc6c48221004e008405080d901a603541c28d7b015635d4027810b1ade01dc00a80fb005a139c0f48d7f0cb60e246b881f5016a1eec1df91890fa6218c6c28d7722b20954377438981aa038c864825d88fe372469a41e981b200bc23781b31b12139c01380210142036406980d5015635d4027810b1ade01dc08680150ab639c46c282010b5e02d443085ea8367088401380210142) (ReplayFast.packedGroup 6 0x89402f8d7f009e35b400a80fb003607dc70d80ad105d01ae0868d850146043c11280ab1ade017c6bf804f1ada005407d801b0042009c05080ff1af23dac6c180b50522037c6b881f71c3634d493580ef09f201ac6c0817500f620ba06fc0b5014a35d407180de816b028c0868d85004202ac6b780ff1af23dac6c1805f1afe02946ba865b021e08940278d6d002a02d40fb8d7101c6097207fc05f1afe02946ba865b021a3614051810f044a013c6b680150042009c80080b503ee35c4071902f1a6a3ef46c140a3844a02946ba805f1afe013c6b6801502aa028c0da8d890cb6003c6bd8313063235e46bb90010bc63b1c6c187f5106a43b45ae8d811c5635f2051c0d1044a02946ba810d1b0a017c6bf804f1ada03ec05180dd01b6360c6bc821f062a0c3c0ac8d891aee1f2432d80fe836b08940528d75009e35b400a80fb06420c6c6bd8d7704060e1c7a94155844a02946ba810d1b0a02ac6b7804f1ada005407d85bb1b0201ec0aa81b51b120c846bd82031e6d06d60aa80ab1ade04346c285bb1b0216ac11280a51aea017c6bf804f1ada005432d800f1e8a35ec35483191aed05560688225021a36140278d6d01f6028c06e80db1b0635e410f8315061e05646c48d770f8620e40aa40ad82ea01c469a40a5821a361405283171aee0c7c6c48079002a0c446bc80db009e35b4026831d1af6080c3de883d02aa21a43ef87bb1046034407d80a1015a35c41c282030ab6181c3088227029e0fda0aac0ab1ade017c6bf85ab0b7622e46c040ad809e35b402f8d7f0ac2038c69a80a5062235e406d804f1ada0c746bd8203062e35dc03c801501f6432c41740a5821a36140558d6f022604440278d6d002a03ec0108027005a02840878225014a362405682210a020a3c069837d1dd2080c6bd878d1916083c1d340a5844a06d40868d85021e017c6bf804f1ada03ec01680a51a6a12040e9865708c620c441a8e590f6209d4143837d02fe055213ac05f1afe12040278d6d052208de0bf806483a7029469a805f1afe00b40e9422580be35fc02785611ad902960558d6f022600bc00d8021004e00b477d8287051202945bc420f838e102a0e9c5e5051106d60868d85021e017c6bf804f1ada008401380a11b0640bc2798d7101a607dc0788d3502f215840868d85015635bc02f8d7f009e35b400a80fb105e1edc03d847d1b0235f42dd8e2a821f008401380a101aa037406984f31b050436016810f1aea043418e81b506fa0a1c0e980db0fb1074e0558d6f021a06d41be802d021e35d418e828f0226044405690ad1aee01e46c48657050e013c6b6820500be35fc2b3804d002a03ec010882f0f7a478441a8d83116236040bd8ed31ae106d60878d75021a0c740278d6d040a017c6bf8567015635bc0898111002a03ec0168f990f9620d40da8ee900f201ec0068d771b0211941e9865712e60a3c35e83930e9d06d601680db041e074c6bc410d821e35d40168d7b021a06d406d8d790622083c0e9c657044906d66bd805f1afe03ec0278d6d021a3e643e588351d9e043c6ba82050ace02ac6b78111009a00540168ee90fde00346bb8465062e195c147839d21021da44b4411b8cae3652087c10f036a35e402f8d7f046e362432d81d3009e35b41028567002a03ec107811b1dd1074e02f8d7f009e35b407d830f062635dc6bd838703a63e6211bc1b51af2013c6b6820500be35fc2b380ab1ade005407d80a1062a116c110882f1dd209d40ba837d070e35c46bd80f3081206f411b4221815635bc017802d00f201ec6bb82211b0109d60da8d79062a116c0278d6d040a017c6bf8567002a03ec1c241b5809e35b4102805f1afe159c00a80fb01b606d469a80e31ae209fc6c48275070b05ec4174275805a01e403d8d771b0209d435d8d9284ff036c0278d6d040a017c6bf8567002a196c80080b484eb02ac6b7805f1afe013c6b680fb077a0f4c6bd83871f323dbc81541b581b606d2110c4fb0d760b740e384b2836b013c6b68015040a1fca05ad035214e1192055c0ab0442362405a8d75009e35b40fe8015004e028418a845b036a49ac3f98d34836b08846c4804f1ada07f403b805f1afe013400a84d909f6140427a87bd1b0236146c18835082e159c23f845c8157013c6b680b51aea0e0c6bc80ab016a35d402f8d7f009e35b40108027014206d46bd827509b2137477280d3219234d44528d7084eb35e406d8384836b02ac06d80b51aea013c6b681fd00ee013400a8f1100be35fc0278d6d0042009c05084d909ba034c6c180f1219234d48c88d708157036c1108d89016a35d402781a71b8635b40fe805f1afe03ec01780a101a20c8418d8d7b1aee0e1c1e180ab070a06d427484e30b5636146c084b30e02183c2a2857c844302d46ba804f1ada07f403b805f1afe13ac13a82211af109d613a805f1afe02d46ba865b009e35b41878d770ac24a8213ac05f1afe02d46ba865b009e35b413a8383041d09d60278d6d016a35d41c18388841f017c6bf804f1ada03ec01080270142035406e80d31b0613cc2778d85205a360205ac02d016a083c06d8d7906220892107c1a7016a083c0278d6d04ea0c746bd8381070909d603b804f1ada07f400a81a7016a083c02f8d7f01f600b4147837d04fd083e02f8d7f009e35b40108027005a028426c84eb09d2)) (q (ReplayFast.packedGroup 6 0x195c3898982841f07246b7420b88f207820f9c1f70ac208620f0c2ab1f2e297a0e9c4dd08f23e1a0d9cd7f1aea35cc12181b31b1245b477788091d3d06ce1928293221506c60fd8d7083030c946c484fb1b0214046c2847f082e01ec120805101ba136400a80a11a3a347c13282491ae635dc17d82e103021eec7718b110ffe3b8485d845d08be1aac8af85650ac6159c43d8d6d07824a5a0c0d01f021b0814103929881bf037c27f8d87055209340c040df833a028406f40d9814213f406c8311033a037e06f8d8681b3122c27e804b1af2043423b855b0ae215a46b690cb051a1e9c3d887ab0f8221340d8829103a60a3c06c837d1ade055c05882031af607cc6c381b3204a35f20e9c0dd063a0c5c18f8d7b1aee36241018079102106c6145828906fa0c740ab82031af5043624580dd0062104420d84231afa360426d810d052243e45708d771b121c54833410d883635f401c84231b02122c27e80dd00c23e3438a8d89063e04320cec0f31ae2062c0ce8e0d23e106766b9803701e635c407b8d830096035405e929b0546361c02e82a90f560a2487c92931aee1fbc79e929881af09047988d7680b706c46b94011890635cc0d887a71056120c6b981b10f5e20343d38e631de6018c02d80d5017e02dc0088159033a35ec6bc82ff05423cac06b40118906361c6b981b10f6221343d3823f0f823bcc3d580631b06137402880d51ffe11746c08411002206d48d880f3238a35c46bb88a725361fbc6b688bb1af506d66b980bf017a35e40da870b23ba3e220dacd791ae6035405f87130a32145430984b51b0a12b41058f88836300dc06a847b00c235c415080f31af1067618f8057002a02842ad85610aba35b46c2816d0a02436c0d24159802a02842ad85611ada0e440b9415585360bf406d801501421eac777806504ce05d4865837d02d5052e20d80db0a32361c38a91bb1b11044e6be803909160a6c0f98f8d1495043e6b682030dd504363d8884d0f4e209c26d86091afa433401c8f8d082a3d5424987131e0a362207dc48309120782070c0e11ae902d63178652815b00dc18080db1b9201846ba87a700ae3bcc0508301217637246bb900d1ae902ae18f866f228d018e0318d791b0e1c8427a8505015643240788d711a6a02b46ba80b505fa062c06d837d01fd02d66bc8d711a6a35d407d8d6d05fa0a9402580db002a40446c2857903f644ec32b80b481ff3fa46b940fb8706229205ac2af0d4102b66bc82a51ae2062c05e80db0cde1c3c3858d730d4a44ac3fb87a71c26398c1be929b1192054c94c40ab9af21c8427a80a101f602d406980811aee02b46ba866f01561c2a056c29901f61c8427a80ad1d8e3d2c32b837f07061c2c6bd8d6d01563f8a056c29905fa036c05640fb81b60be4190831b063e35ec6bb8d7506fe0a647a580ad9dde202443e832a80c7361c39084f501ee02b432b85290cde19b469a8d751afe14ac14e8483032203ec6be84c71b02138c20b845f106a1ec4787806281f700e420980a103220a748ed80631ada1e9c02a882b009e017c22f40df8552451a056cd87015a02d602980551a6a068486588c6815b1c8481080a1009e02ae7bb8698814b012c7098d771ae601e418280371d85028e05280a31aed02963e687c109ce1b742468081015635e415490f121f20df41c89029014a35b406a81b081570924040807b064a036c0528e1307221c346b6886903fa35bc053c2f70695029618e8057105601ec05086570cea19a43398d7f00a2105c232886908be156c5998d6d116207dc6c28d7108fe40bc6c140a39de61aa405190bb1ae5028e27386a9106e35e405186570ddd028e154831d1de647c41998d7307220b7c6b68f3d068101ae74c8d6e809f03dc28340219a6a029c05880b3009e017c0508021062a3d6a02fc0150052006401580831b02361c2718d7f0cda4592027c05724f900866b88d351af200840bc80a70162136405080d3009e35d402f80a306fa23240358611207a3c0c113870f00061f8434087ab1afe120c23d406b829601aa051cd3502f2266a035c4d9014201ac305405f9ae234d40278d750042052c02f91d700d7067484789a480bf35c469a81790296136405082c3207a06747d486810cfe35fc24184e30ac226e46c092070af9013e05380b101661fca010c31f064235d48c88d7a802b02840138021005e013c6b6805f1afe02ac6b781110226005426c84eb09d2138c26e8d891b0a36046c185bb096612ac35b874f0f0e38bc8d78d7105860c7c18a832102fa35d46bc8d7b0352464469a4015815635bc0278d6d002a03ec0108027014204346c28225014601ac6c482210a02034c0528d8321923dac0788d711af234d40bc919e814b028c0868d8500d63624110810f044a013c6b6801501f602946b881f70709029605680a300d63624110810d1b0a043c11280a51aea017c6bf804f1ada013400a8021004e038c580847f1a6a35e47cd80b5106620d475287b104ce053403240b580be35fc0528d7508fe009c010806b1b1204346c28b011af202b40718d352086195c0278d6d002a013411280a3021e08847cd80a10a02034c0558d6f005e3ffc22e8d81002616ec11984aa815b01ac6c480a51aea04346c28021004e0a440568d7101c62c0469a829b1af102b6051806b1b1208840868d85021e) (q (ReplayFast.packedGroup 6 0x1c40be8d7680e301cc0268d3501420c3c7a1834900aa0a446b68d73070601c20bec30307e505a606580a101063cfc6ba8d831afe361c0268d3501c71c8c6c4830b053a013469a80dd1e75032e6bf8073019603440be8d868197034406580c51b0e013469a80a105220aa46b98d75006e038c6c4916f0fea3af441a87a70202360c7ad84ef1b0a36042ae90ec8203120493040e3809a34d401b80150142018c2808d831b0a03747a8848122be0df403840739b0e013469a80150142347468f80731aea05a41488d73006e065c6bf865b0cba19646c480630e4639f46c182df01ba120426e827101c649846c287a70f5220ac75e88270fce38f41308d7b06d6074c27d8d8100f6105c7ff87990ac6159c8af87bf0e820df444181011e96060a0e9c65b1b120c543c1926e832f361c32b81971b06379471a909d09a9065e0268d351b0e05a46b98037052201cc6ba8657032e136427e84f709fe36146c08d89061606a46be841b08e64074245807b01ba013469a801501423ca41028201040e35b46b78d7b0aea15b43098e9907a2154c8b5874f096a193422441a98a0a121c25d8f8d082a498436f87a7104e124a0cbc04d1a6a05a46b9803700e635d41488657014218246be848724c21e9c75e8e3d1af60c4c070418394d616bc24b416980e635d432b8d870306362432d8d7f213a05a46c18de51c6a13520b4cd8702d20c3c0bec72d069105ee9478d7082e3122c3098fe124c105a606e8d87030636240398d750cb635fc32b909d1b02013469a8d770d5202746be841b173e36143618996813b1aa428284e70072121c25d8415013a419c320869c81c70a5c121803724c2098c3f487ae81c30164069802b08e101ce32b8d8705520c4487c80731b061cbc17a834480e7195c6c382a921f235dc05080e11b120c448a380731afe013469a91a9090210946c284f90d8a3604354804d1a6a35cc15482a314ed03861548d9c80e70c440268d3501be05c2038d22b006e3aaa037c17502d501360268d8680a74a046b6405185c20cb2026c0e31ae201446b6804d03ee014c6c180dd00de0a4415682ab1af235d46b9817b1d4e0e0c8ec87f11dde3a9472c87e31012054410c8331001214243dd406f80a6360c06e80e31ae201446b681f7009a01bc6bc8ea700e636240708d7f0cda46ec84e801f042e36040388d8521ce185c3ef926c81c301bc6bc8ea700a235b40298d8301c635c406e84dd03ee05f423f856101c200344b2407380de35e475380531b0603740718d7100a235b40fb804d09c21c540398d7f02fa49242b08c3081c305f423f81f280e7014c6c184e100de35e475380dd01c635c40288d6d03ee01340bd81691b0a185c10c87e50fbe20344348e9f00f2002414c8d771e0635d41be90f080df038c02880ef033e01ca029c21f00c636240288d6d01c635c4078817b035236142768d7303ee013402980a101b63a9c0cb806f055635d41c191d9149a3bbc6bd92291dc501be0318d8900a235b40718d7101e205ec037801f1c5249c407041979d4e036c0318d8900a235b40718d7102f606a46c284ed03ee35fc1058567003a01047368d7d16ba104c6ba84650556195c6c8837d051501460288d8300c636240cb81d31b0a13b40f0855b01c635c40c78615044208946bc82190fbe08fc2f4422589e214a492388aa8443038c6b8819700a2360c0e98d850c2a063c0318d8909da07842ad8d7f041601046be917110621f8c10c821f9af20ab4294872f0d41086606d82268417018c6c48d7301e23afc03782910556157a0e9c0e303a635c20f0c0e31ae207ec6c281d3831e06a2028c19701c635c402881fb1b0a15c46bf86e10d663602028c197014201446bc82ad1fda03bc7ed81e103a6082c6c48d8509f215c49328d7283c3038c6b88d810dc207846bf420b8bba01446bc8fed1afa038c15682190a0a082c211862324e2121453a92511ae9082e26f80511af23fb46be8219032e156c6bf847908263d8c22e41d389f60c54935419781c60054050816d0416087c6bf8d83043211fc0cb8d850c4615746244197802a02840b9816d043e360c071820b1afe35c43708d81044201446bc81971aea3fb46be80ef010603741c6826b09f2074c928926b05f240d2110cd7103f607d42618d84843f082c6bf8015014205cc1c6817501c635c40318d731b1206a46c281fb0c2a157410f8d7901b60a7c113855f0fc23b848c2421f80c636246b98fed032e4522105c17501c635c40b48e4b1b0a07ec0f085851b0507866c0850500a235e41568fed01de35f426890cd24e629ca028c2191d4e038c6b880dd0a0a01446bf81e102ea05a41138d850c461f7c26f820b1c96360449790e68417038c6b88175044e1f7c11f8169201236120f0cd7101ba141400a80a102da15c46c28623031e137c46b88d31d65014623f80e31ae21b846c0820b1afa1074020808309ba014410c8ea700a6037400a80a103c2003417188691b121f7c42384fb044e144c0ba84b502da05ac45f8c9b09550866071861b1ae107860718d710dc2360400a820b1afa014c0208c3d0482137475380a104323b84777845d0ab605cc1be81e11e2635d210cc0dd0fc2063c113420b88f2038c6b886e11b0213740288ea701ba186c0c7820b044e35d43f087e50fbe0a647fc880d10d242cc1988d8900f2) (ReplayFast.packedGroup 6 0x34d402f80071afe13c414d81e90cae03ea037c05f00e201846ba82fd009a34d414d80db009600540508e611cae00141be83871d8601bc6b640359af613c40508203040e07e46b68d851ae215c4722861f1efd003e0038d7f213a195c03080a1000e35fc02c8ed500e20c946c480a3064635ec211808309e2017c6ba82fd01b600547258e5f0ab6003c6b6856d0ae243cc3c78033006a361c0518d7b000e35fc725805f00e2036c0308d7505fa156c0078d6d0ae23614103842309e2013469a829b0096037c7618e2511da218457340df809a064469a40a3800e35fc2788059009a34d403880611aea0a6c05090c51aee427432b80a31d8e35f475e80390f4e1224402405f800e35fc02f80df1b12139c52540df8142001c6bf805900be36242738d8109b201c40308d7505fa036c0268d350536037c0878d7b218a2f04725405f81c2361403880611aea0bf406d804d1a6a0a6c06f810f1af6001c6bf805900be391a070c07100c235d417e80db009a34d414d80df021e35ec0038d7f00b2028426f84ed09ca360c6c48d8106423b5206fc0071afe005405080e101be05b2070c0071afe005405086ed02e6037e2b88d8509be13b40398d82815b0df400a80a102ea0534946409d8cb601ca003c04d1a6a120c0038d8300e201846ba82fd009a34d414d80db1b9201ce0318d88800f114c03880611aea0bf40268d350536036c0508fbd0366120426e8d890f36195c6c380071aee020418d80d300aa35b403988bd009621a47718f291f361e9c777800500ca053c1364073840602746bd400780c235d40268d3500e20a6c17e84dd01b612043cd8d870cae3ef46c484530366091c0038d7b064201cc04e8d6d1fc601fc0418d6f1b02080420b8d850f1a2eec0aa86a50ff620ec16081af092d02761028d850e3e3ea2039c0611aea091c03c84dd009a34d4240807105fa0a6c06d804b002a02844348ee31f361e9c777855b00ca09b40ba814f00e5001e0308d75048e01e426e804d1a6a120403882fd0536036c02580150142001c4348ee31f361e9c777855b00ca09b40ba838700e705b46b6400789ba013469a848100e201846ba82fd0536036c00a80a1040635b4039826d0fea3af43d3880500ca001c0ba816d0ab6400a039c06106fe35d2030c04d1a6a01c406d807305f20c5c6bb80ad1b0602746bf848100c1032e02680df1a6902760568d8300e60c5c6bb831f1b120be4068807101b6013469a8d87204a19d46be909d0072121c6c080cb013901860308d7281bf040406ec7af101a3a7a030c03705420b8478b8060815b361c03983171aee0c7c6c48071015a35fc33a909d1b021aa406e40ad80e60c5c6bb8079063a35ec18f8d8905f201c406d804d1a6a012c27580ad01be36045548e2b0d4a20fc3dd8d730ffe42ea06fc073062e35dc18f8d890d5201c406ec0db064a3e5c3fb40ad80e60c5c6bb82f900e2013469a8d7d007211f405680cb81b6013469a829100c235cc3d782e1225d02b60268d351afa11f403882a514bd028e0b48cbb155101ce02b8071009a34d405080731b063b546c080ad1afe0a9405140ad80e6360c02b80a109e2034c0158d870cea3fda051c0731b06015c05080a31b0a13cc8068d7700c6362435480631b1213cc038804d1a6a120c0568d728147013469a848309c601ec0398d8300e2036c0268d351b0e018c6c4830101463c3c79440a3809a34d400a80a1021a081c1028d7b1ada028c0b587a702ea0192039cd8700e2013469a80731afe032c32b866f1b120374152804d1a6a3c3c08040dd8e2a13740268d350902036c3d387b11056213420c40cb80e635fc0388325009a34d40508d73006e0a8408087af101a49a406582890302451a065c0731afe01c41928d73009a34d4150803702021ebc40692691b12036c30c871300a2032c6bb405185f60142065c05700e20c940268d350142499c806407380e2036c0268d350cea03646b98d85006e0a8426f80731b121c540b840738cea028427f80e080e3013469a8d791b0e01c40658d8300e635d4188867501bd01ce0268d35053a35cc0658d831af201c402c8073009a34d405080dd0f4e3af494a916f1aee362427f8f4281bb013469a803709164982065cd7900e201640398d87009a34d405080630e5e13c46c48f430a5a35dc18380cb1aea091c06e829104de35cc75e80370f4e46cc071c6211ae103760508d8700e213c40658d7500b23d0c6bb82470e5e018c6c4807306920d0c18982df1af603743f687f11dba218415f82bd1b0235bc725855b213a3624333921f21863a6c2d588b71b090376026817d1a69032e15483110cea451a038cd8700e21cbc0658d7505524352065cd8700e21cbc0658d7f009a34d40718d8102d235f423e8d7f1b0e032c038872f01c636040b48d7d0826018c6c4925101b905a6263852a81c735fc03880631b1213ac6c3872f00e6105c055845f105a037476e829106920d0c18782df1aee091c15f40dd9f4a35ca055c04d090634d2038c0cb1afe361c0268d350142360c06e8481015635dc0408f3f1aea038c03840ab857205a46c08d7f009a34d46c184810196361c05081831aea0aa48d480ab1e7e1b1c4a88d88830701cc0268d351e5e20cc752817d853a3b1a0b4cd7f1b0613740268d350902037406580730142020c79f8d7502d2)))) (q (q (ReplayFast.packedGroup 6 0x35fa005c0131aea004475e800f06fa017c1488f4b1aee0014006805b000e1dbc03080f31ae203540268d35009609b4005886923f207d433c405f802635d40268d35053a017a030c0052522003202fc00f00b6001c0b28e8f0761016e0098d7500223af4007837d047e001400680f31ae203dc6c180070ab603540268d351ae63fa48e89291015e0c2c6bd8d89163e1e346c286170bd1004e0268d35000a0034007819d0502001c0b28d7305462652007c0a1002a05ac002804d001e0032008c005009a34d400687a701ee360c245805a801b35e40068d7505fa013469a829b000a0354008848b1b0643240098d7101f61f8c0c686571c49004600380111afe15c46c2804d1a6a35e40068d75000a03540aa87e11096004c6c184df0c26144c28c814b219a1c54029c4591b0d004e00380111afe15c46c28d79009a34d400280f51ae206340fd8615043100466bc800d1aea0bf40268d350536001c2ad80110f4e20ac75e80ab00a60274137801308c1014e003855b00221e9c41580ab1ffe36046bc800d1aea0bf40268d35000a035414d8dc91b121ec44268ef31b061374821845d0cae10440da4011809a34d46bc800d1aea0a6c00280d50906037c032400d9af2001406a804d1a6a00343d381911f85003602f8d7f1af2014c6c380a1002a05ac1c88d7b05fe0e3c003876f0ab6004432b8669001a1d3c2b58d848023398c050801502d60e446bd8d73009a34d401b82a506fa00140c8801102a6362494d80cb219235c202fc0a1002a014c0b5838f000e1dbc00280bf0ada109c0854053800e001405e816500a635fc2b685751d2a46d4147405382ea35e400280d5009a34d402987a71f85014e415800702ca05d46bc855b00a6361402f830105f636249448d7680bf013469a8d79054a3bcc00280bd0142017c6bd800d0cae384c14780d71ae50036274882b000a03540268d350096118c2328481001a43240d8886880bf13a4415800501aa013469a804b040e21a408d80a480a7001c2ad8005017a013400a856b0ae6404474a90c908fe0a3c26e865708c5001e00280d5009a34d400a80a102e605b40ba80531af2001c6ba83911af60bfc1528fc30f4e1ebc731880d065635cc16f82ff06fa001405e82e11aee092416a83bd07e1001e0298d79000e35fc00a80a102e605b4376817506fa001406a80bf009a34d4025826505360bf402f865b013a36246c180f9090208d4117806502aa1e9c75e913104da1834005878d0ed23b8c6bd91f903fe083a02fc0531af20bf40268d3505360054050817302da0df400282731d7a1e9c40f4007802a02840b68005009a001c86481a4800f0054050816d000a0134003800f1af1001e0038d89009a34d42458505002a02840b9816d0dda05d41be800501aa0c9407c8235054a01943d687b11026213402f86131b0a399484783bb0b1a16645f4405f8296361c6be866d217a1ca2003c053000e35e2029c04d002a02840b68005001f03cc0d24007809a34d42458015014205b40ba800501aa0a9406e8064800b013469a8071000e35fc0078d83000a13f427f8d851b12037c24586130cd500160038d7f009a34d40308d7500c600146b682031af6028402c90c51aee01ac3d38ebd1ff50016029800f1b06017c0038d7f00b201c40308d7505fa013469a829b002a02840b9837d00d61e9c75e8f4b04da09cc6bb80050cae020485e8f9101a636046be831b03523622035c053001e360c0038d7f009a34d403880611aea0a6c01a8a5680a7003c6c180071afe01640268d3500e201846ba829b01b602840298d7b218a35dc03586571d8e3af43d381911f3901ae0298d7b00c6003c6c180071afe013469a807100c235d40358d6d040a3614304811280d7003c6c1805f000e35fc0308d7500e2036c0268d350ae236142458613213a05546c0884b0a26052c866405380c6001c6bf8203040e014a031c00f1b06017c0038d7f00b201c40308d7505fa013469a829b01b602840318d7700d635f401c8487006a3ca43d3807b00163af46c0826d09ee43141bf8d7a80d7001c6bf841b00c635dc040800f1b06001c6bf805900e202840358471218a034c2378d7b0636222a035c00f1b06017c0038d7f009a34d403880611aea0a6c06d84ff09ee36246c0871500f601ac239865700de22246bd406b8ab601c40308d7505fa036c0268d350096017c0038d7f09ee360403d87bd10ca003c6c184fd21c23612031c00f1b06017c0038d7f00e201846ba82fd009a34d414d80db009601e48c490ef1dc6195c43187ab006a35f420d909d1fce36046c486a91f5d00d601c848724c1003e03180071afe13c402c804d1a6a01c40308d750536036c05080a3006a43146bb806b0cae38d46be8039001e20ec3d58eef00ba02b47a5400f800e35fc278806b0cae11c420881db001e36046c480a100b2028c01a90c51aee1aa402f8493096a3e840808d8503f6038a080c5710c3e366a070c1f71ae101ae0078d811b12001c6bf84f1014201640518035218a35dc35480611aea091c02f807105fa013469a829b002a3b1c3f687f51dba20e441282c10dd20ef4389852b096a12542d581af00d5028e0078d8100f6001c6bf84f100be016403880611aea0bf40268d350536036c05080a3231201bc12a40a380e201846ba82fd01b6003c6c0807b009a) (ReplayFast.packedGroup 6 0x17e42a0906a821f00443a49074821b001c343410b9ef61b12084c77118690406337909a81ff27941f189fc81fb12e46e040fb884e11ba07ac775208d038e0f6804303d500de15d803681c3042450a40df8be2188c278857e81bb0d54666885c81b7416c32940d987ca41a40ee40d7820a072a065c043013502ce213847281631dac1408e93156a0594673874d0e9615ec2be8b1f09fa086c23580d316f20c4c057c067055d02b636282f509f64572055c95d053a0a546a840a980620b5416d831b2359029e31e8010814b0b3417a40a38a1e1c5a050c6cb18f9027609c8e8e80f314e429e80e480e71bdc7df407195fe0de2037c4430aad01ae1aa813306f1019629c90791052154409a812508d62bec5a9406398221e4c6034061805e007c0a0405f810613e486c405d86ba33d202dc7450e9a0e72029c5cd0d9a123c25f91ee80a3063c0c2404d8f22005a025c539241500e61f586db13fd00de3648bbe806b1b7c38b40218436183200ac2cd0d89004e019863d05a6004625186c4801f278c2ec85d5195500360198e151001002e26784d501d60262004c7730eaa28f2003c74b0e860e6a002c7070e1e13ec3624003899643da000c0071ada003c6e9800b1aea00240038d6d009a34d40018d7102f2000400280d5017a00546b9803711ce01746bb87a704921f0400680fd1169003e0268003000200140078d7901f20c04039400f801635d400080071ada00140078d7711ce35ca007c00f1af6002c6ba8009000e35b40268d35000635c40bc800501aa0054124800d1ee635ba007c00501ee360c00480071ada013469a80031ae205e400080b3015e03541868f0f1b1201743d3889f1a7d003686f89c90695002e0018001002a0c241818d7b1aee002c6b781f121bd002e0038d6d07060014004804d1a6a000c6b8817901aa3dca004c04d1b79000e002804d1a6a03cc6bc832f000200140798d7905fe35ec17d8d770602362417e8d75015e013469a80031afe00243d381592515002600290c9009a34d40798d79000635fc24080071ada035411b400380020bfc6bd82fb1aee0c046c482fd1aea02bc0038d6d000a035405f804d1a6a1a0470c838b072631740bf855b1f864a2c3d34001800e35b400280d5009a34d400080b10042000c00690c8800700040268013000a03e40048d811ae2002c6bf80071ada34d401a8d7500061e9c3e08ebd1c9642742ad865724ea229a004c0071ada013427384e50011000e6b880351aea001c6b6804d1a6a05e4009800501f235e40088001001635fc06a805d001e000c6be8e352382195c2ad91511cb2229a01acd73000e35b40268d3502f2004c6bc8011000a035405e80a122561e9c3d78ef3101a00e46bb91df006a35ea01cc0110002002c6bf91b51c2500860098f971af1004e00080b1000e35b400280d5009a34d407b8d83001b003493e40118002002c6bf837d002235d400984e109b6014a009c0071ada00140268d351b06432407b8d71114a35e2008c37d001635fc05880071ada001406a804d1a6a35cc0068d83219203dc6b88d7902f244ac3d387c102ae156c7808d86801b002c6bf804d1a6a137c2708d851b121a0406c400b800e35b4002804d09ba13ac2748d83219200266c480211b0900060268d351cea001c6b6804d1a6a05fc0038d6d0012038400480110f5e20343d38ef3000e35b41028d8503fa35bc00580131aea00040068d79000a43246b980391aee09240534039800a035485d80510d4a1c4c38a90bf1b1100d61228f308013002c000800501aa013469a804b030d00060038d6d000a035405e804d1a6a028403c8077015200040048d771ade01741e987a70f823e4c0a84013800e35b49288d730486004c3d38ebd070609b2009cd73009a34d401b9251000e35b400280d502fe0172008c005000e35b40fb8d71219203540268f9d1a6900360038d6d000a03cc6b881f701ee360c06a80bf009a34d402588691d861e9c001803900ca20bc6be84810ab63ecc6bf400b800e35b400280d5009a34d46bd800d1af203cc6b88179001635d41c380fe8017001c6b6804d1a6a00140068d7901e635c40bc800b1af603546b980370022382c02e80091e0d00460268d351ae600dc00280071ada03cc6b8817901ee360c10180d500960a448788d770fde1eac40e400d809a34d4197804d1a6a3c3c0038d6d1af6080c0268d350096001406a800d1cb9003e0268d350072003a006c00d1ae5003e00280d5009a34d400a80a1006a0174864817a801b35ec0268d35000e35b40bf804d1a6a00240038d6d0406001406a83810021002e6bd800b1aea00340028d7300120df40038d6d040603540268d35001e35e4865801182a23ab4895400f800e35b4002804d1a6a03cc0ce8d71050205e40cd82a3118100361be80071ada080c00280d5009a34d402588691dc61f7c767800d000e35b4101800501aa013469a804b002a02846c190c901ee35c46bc8ef107f235bc8d38eea801b001c6b68203009a34d41be800d0f4235e2006c005009a34d40038d6d06fa03cc0ce8d7105022122005c00704ca0e62003c005009a34d400680f31ae2062c03080111d7a001400680f71b06001c06a80bf017a013469a800f06fa1dbc0098d7500be0a4419c8f4b00b635dc1ae800b06160c246c48d7b1cf60ffc3a788d50ada)) (q (ReplayFast.packedGroup 6 0x8de02a8236832301540c8420180aa08020ffc05503fd06c602a81b082b301540ac410b80aa042a032c05500c901c602a807081b7015406d405f80aa017a070c05501c111ee02a88f888f3015449540b180aa02c223bc05520f911d602a8b7681bb015406e407380aa01ca027c055009d003602a800c88e3015491a446580aa2de2231c0551765118602a905a88bf015466b445d80aa302222dc05519dd116602a89f4824f0154093445580aa30f2213c0551589109602a8afe85870154161441980aa2b7a20bc05515f5105602a8aaa8827015456a441180aa471a207c0551e850fe602a90da87ef015486243f580aa433a1f9c05521b90fc602a8ecc87df015481943e380aa41521eac055205d0f4602a8f6a81a70154069403380aa00ca1e6c0551c290f1631d8aa687870d741ff907087830e0482543bf8f2602e21ddc3e514110e6e02a80972156253c6478ed303dd032631a80c8872b1e4c52743938f2626921c8d20f1c72055a1c7c6350df21b1a184c44300250b4602a9075038a41ac251851f0a5e148c184807305a21b0a1c6c05520ea071c83584a307a6042c3618e470a460e2e04484d287130b344a28014802300441e99074870b14047b640118946004436186351f510a3683592090e920a320b4c16917b10a362518011201e170a0b4c77117a605a43c9828d070a17e405c43858f2605a414680b90a821d9c8688385213a16fa1c2c6f9070a1e3a1c3c05505c6413c0194169851a05a4847401380aa113483a81c700250e0e20e844c86470e043a741698f2605a4191826c870301547bd432382d20a3429d83830ece17e469e9057038a0e1c02183890702029490e863505a20c8a1c4c5f90ece44dc7c189f30f2247745c6438780aa34f40e285f91226415c3b3859f222614ec0a083571256454c89b80331f0643cc5c64169851a14ec1c083870b8a01541469113070209fc1c1853b070e0e243a783d502d10e2614683870efa415a1c3c055051a444c09a83830952080455582d3070a0f5a1c0c77117a5027604e8380870b0e0c1ff8b5517ae0ea472a8ae4851b1dcc5e5426f81160a32136c26f04d90e0e3ba8b8487030154901906305920b8a1bfccff03e10dae21d85508233015404b82f508a20cdc19e90ab03de046428e8ac1093a13e424d836b19c63a3c01d436b805a0b2467f434b81e60c3c1a440f781ee3cfa1a0c62b0cbd016636b805884171d3410543338d9a445a063c5ab095501663b98df880af1b5c313896280ab0ccc47e891d127e0f347dd834100aa1644493405580aa015c0c6805919ce421c2f980c6868324fc48e85a312610a6614c8d4e86673f94487893f123a0ebc46391210b3a248a01ac6c900690cc669c874920d50cbe16983dc865b011c447432b8ea63442191c74f07aa450218ec30b1ad23bf46fe43178d7e1b1418d9140861b0c64102430b9bee23ec6b343098a3a148c48c4307a1f247e2182c6d31b1d0c0e4278cd686031e443bd411980fe046217fcae514be0ecc5eb407b8f261dea03ac07500f6365a17ec5b909f22dd217dc0c1211a102a17cc76f0afa372c3a6815a85d71d4c3aa8cb082b727ec0ad42e596b6300c1d68a64850f0c7c14341cd8402155208ac1cd02290b7e16f860681b30f9406c42e38a92151c01942e196c2308c1d68a6881fb12e407e8d8d097a371216fc7930c1d0b061d68b66857f173431586df02390af60a386528543005427d904a85370f941f089f8852f1dd45e142938c7a0b2c360428d859a0bca144c549022909fe31d863d04010886110905d02ca18ec8a986c1079e24ea13ac03b20ad0896112885e84e715042bd427181ee14b2137c55b0b2a316c2c789c084db16544e88c4d0b4a332a135c7470e961a1a133c4d3100e133a131c263190e1b6c55e42638db21b5c55642618c8e2af43678d0484bb189c89a4255859618f46dc40fb81f61a3a126cbab2415091e13c82b4848b1a8482442438ee61dd456c40f58ea61b4407a42418ea6200a11fc42f1a2103660d687750012185406c423d8a1e1c7211bc53920f220a4100823388361542113c4fb0955047e08f8a06844b2e7c6e542219c722dd42be411f823e2e8a10fce73028d08664f48991076a286a10bc5410bf234f43b390190af508465ab8be4841f408c157420b8e8e15f2103cb4715e108163a3874d0771080e08881ce80a7177c28580528403049409a803283ff057459041fd893e28ca0fdc75b0cc5008e320802280c7184403141f98f1a45ea0fbc1951cd507d63b5906083e714e48fb41d184220742075c0eb244d07a63b9873483cb1dc417241e18eae22320eec6d905d5076e2d9894283a7174c26041b58d9624d20d9c35f142106c635f86c509fe47f2073c0e71dcd06a64828c0e833b14e47448d46832f039c0f241918622436a0c7c5bb1c9106363a291e4831704dc83c41878bf243444809056830b0c94282871c81471b4c05141838506094a0c0c131034905fe3b48b8f06ba0ffc83d417d8b9e06b4290417b8ea6189c36b8e4d226905e657b8b6702e70ea4619417192f230da0b6cd131a361b7c68c416b8ed615f20b4c6c50d861d243c085be82b334bc2538b6e82af1be481441558d2241242d8898882a71b1435f831b0e1d05463168b44829f03cc11e414d85a6094a0a5c5f91481046e2fc91388227) (q (ReplayFast.packedGroup 6 0x7f420b46bba18211ec232465f88a22c3c18783b8807310bc01c4205840a026c67143af8d760ebc32f46b18d62464c8398125026a11822dac08100fa02dc06185b48967191439e854c875f1af425983af03161bb63768a4e8d9f1e4c61240dba24e01c4099812301b610f431b407186f201c43a5808c80e3449c1bc80710e9623822ecc5d90d9d08be11789c8896712cc3c981708bd3077c64085e889c7310c2ce84e28dd31ba42d184e28ddf1e4c8db46ed8f2646345fc46eb8bb6173450746bb89661aec52744b3996e168c25946e99da22bba373d12707e2486c06946e186ea1d2c1ad83590ca610f422280328ccf14dc33346b7826232bc35b82008d7b1af435d8a8c8d9f172c50746c78f2a2fea35ec3a915d6164425946bba2420eba35bc3630592035e1ee895901ad1ace11881f1012242ac355ce87227e1562354c53b16e2472a1d7c3af0d5226742d1899f0f262682354c5a918950ebe1d786a90f2626d2354c3af1356168c4d146a78c5a23ca34ecda30ca90d2e228834b161d1a364c282f48d1310fc21246879c9200ea342d19320e604ec09484608d07464c839813b02521ac4230433d929e11545604205817a0cf410282f0830b061422846818a2200d233fc6cd17c519f6868909d203512ee30184ba8bd31a5c2f44127a24e049a33dc311051d115e04580d287bf115c1ef4679879a0b248bb4571a0e61ac42b891928833449c6ea8b490caa111c20c45638c5a158a086c311021902766c5809c8ce71b44346422d8bea08b2338c3131c8101de3b88af480eb01dc03a42eb8ea20baa186c3cf061919be29e880082fb1dd40be466b8ee24162056c0ad0d8111de3b784768073176c01c46698d9234220acc54102b102863b880a0823b173408e4463974a118a333c7570f3d183e3078c2881b7449c06d4471974a11c222ecba508b90d063af83408ccb011c0a445a18cca16842ce89a28ccb269c2d48bc68cc71a4c8c7465f8f262daa32ec79317f119362d4864c8cb70cd416e45558a9212b406790a30aa9196619a82b086ef1d941bb46578e9e3c7c2a7844a8c9b16444d44093812601221bbc47b0a5d0bee06182fa827323bc09c843b06ed17c623585f08c9303741bd46478b4616a44d543f5880610041fa462184f61882160c2c114d918de21283748c430b241294607879a0b24303461f81222c5a30dd023056518660e286170b861d346504617838a171230ac1331d1d184629a91148bdb17b45b1460f96c60ea4579460b838e3272303c27b22ed17c63a6835b144504e61ba837b02721092093c1270ca21d2c44945ed875e26ba2f5c15f0ac517a619d904d1311179e5b383af1361179621f835901b9178e29c836b0bc3080483c417786a605da2e3c47b0d0d16e601e81f08b6f0ce403482b68b63101c92e45af8dfe12aa2d6c1070285169e2fc91368b3f15140db451f887e147a2c2c62d050236fc6a280e48aff106c17c457d879a13f22bcc195031915c6318863301b9056e21e815a8a3f18b4223851e8ad727b4574441981ba10622b4c62f15a50ff60b083fd073106de3b781b68acf240c01d45658e961d0c2b244138caa10f42094565873e0e745a48bf289af157c26b45638c6208922afc5230a3a034a1dac9af076a2bca2aec52904cd03fe07f83e507d62a3a2aad1cb09f21522128c2510d85152629d91c88a5f0f343a7452981762e62292c53b0e9d148627880328a3f0f34232451982c20e6228bc40501a514561fd83fd01a5037609f80dc8a2714342a9855108760802286c53d079a0804284c4430ab1141e31c87490c6e13f6100855289eb134c2df808905c513b60f984ec89e347d42a944ed889a3fc2253c131094d0606118818081bb04ac019406b8eda0a04275806b01b904363b68313062a0432275c3611be513a61ff9172851306fc14444e78e0a1c0c069415b882e056a272cb55075a297a271ca0907d22b92270c64915c909ce2f6827289bb12a435f44b9812e07b225ac4b5012e12e2248c0f517b107ae11881eb03a2067a229c6fb0dfa034a1e4c6fb22c213dc8144177857605da0fdd0f305b505de2478537035a05dc2db40f58f222f5c07a81fb15ca0ea45aa835d07fe137483883bb8f2622b20fdc0f5072a3a145eb84dd01eb13845ea8bcf0da21d4c5c2849114120eec1ca816917ae1e4c5e685d501ea22bc451887710b6205c2718ae507522d541d98a5f03f62f2c0a588ac83f706b478a83c917920fb44148ab508a6099414081fb17a1138e3a981690da21754457885b026e423c5e58f1503162f22270c9a317ae1e4c2d38bcc88f314e423c44df98c6239462b44dd9caa460a26dc13710cd130637c84c089b301bc01944c3866a0ce406943bb87762e12260d1ad08de483a25fc0bd1c8512ce2598bd6897b1d9437c878e8977180406944b9a11e154c29f837f86fe07ba25ad08f0aa6156429f853d089a12d4022837e896f128c6344185830a253a248c4910f262dfc1ca44b5865a1132259cb5507522b92253c9390019125e40c9056892b3884750878e8923124462a4493856a3f0415840e985e20bd40748348892340fc1ca4487988e434a03cc74900f11206158926b056903ee3a4874d01f5084e10987c480ab01548b342f980aa0be2171c05505c5056e02a815a839b01540e6427f80aa09fa181c0550605) (ReplayFast.packedGroup 6 0xdd4344866281af0b3406b412f8a82152a028c97d0d9632b2023c9e70baa2ae201fce55008e01443c9803f025d04e62e88c1a807f00fc09c8051808e1e4402841338ed216c206dca2109a9014601f85e700a20dec08b91270f26050c09980db02dd04ce01f814306ea0d641bd8fe5026605220b7d0e30c6e0bac0fe8c2302de036606c8b9482df1b4461941338ae21992028c16f06f604cc01f81770316179c3c9800f0ece01441ba874d0e961ed40f240d9801e036450d40518bce0dd439a894300a1081651d85d519e505de0bb816e83d31dd45ca416f9fca05ba0eacca3113905be1c981d50ece05bc29c869906f604fc2498e950f3107563c9826c82df00fc2b8839280a31d2c4708424807f1cf4028803f025f0dec09789a480a340fc01fce55007e011e7f287b0807f00fc10b879100a2011c0a18239054a19920a1c37b06ea179c890813f1286179412e4051808e0dd43a5837b1fca00fc2d791271c260b1c3c8805102861a64023837506b20dec7f2803f0c3619ec19c91cf0976414a0a1d12706ea1d2c3a68767016a083c3e08339097615da028c1e922420142023c7910bce1e4c51b8793007e085c2f380470f5e2cac07f814303aa05ba0a1c5e7028614e4102812b027e118415dc5f30ca508161bc86890aad011e01f8205008e08e63c985e701ea11242938699086237ec703878d0cb5011e3b380b5008e0dea102c793007e179c10b81e901ea03fc59587ab184630a40bd8be483d318bc05a8f770be500fe01f817786f604dc1df416f940603fc6438d05176a28ec672816f035a123c0f4416f8576341206ec7490c76447a01fc7930b120dec06e803f0a761554095813f0a9200c422a855081bb3f9406e4143930e238c48d88f712aa23c44b640dd8f2603742f3859a81bb0dec3c9803f027e179c06e817706ea0d64102825c81bb179c4a1813f025611846ef858f057d014609f825c807f0dec1ba835b01ba050c01f835502de179c3c9823900a2160a06ec37b0bce0dd44a1835901ba04fc3c8825d86aa0d6434c879883ab097407a400183aa467400046eb85961bca15fc9e1138a27744e889d513b2277c29b85df057d186e30d82f682ef0fac54e8a1b16d22f946018b950dd6303c0bb8c2e8b1f300c2c78c1a84bb1d4c5d888a110e22f9489a825d0c5234323d7c7750ee22ef20f2cc331846079461442df9586090455e40d9981e2fdc06c8c1a81bb02d406e8df085ab0b5473c80cd01a21c0416f878e8db71b6c36a8c908293052401f87ae8e7b3f9437ac7930f6118368d58043014916be37986c50d82007c2d7420f841e0bda06ec43f01b917ce3448b72808f011c3178f77154a39cc07087b689bb17cc2a1438789ba0e1c25486170dea183226fc4df2475042e01984a90215137639e80810702137401947bf8ed2101477f464f9c820aba2f6c50102a5179e7f283ae89bf1d24327423f8f9a03fc3a885e7122a17b43df823f09bd1f363b98775171104f629d813d2391169e3b385a681931d9437c90291c9603223e5c7cb0daa1b6461047cb95361b4454c47c9903248523d6c981207516a63b98cf089bf137c2d487ac87d70fac54e47c78ea644323e2c55109e23c9a16bc0cd05ae25620f2cc2f03ca2a723e1c6390c4110361eb895908191f0684e8f8b0d7d1e7e3cf8ac70da22af23dfcff104d91ae631e86b88d13111c34447bd886a2fe215dcbb505762af22aecc990ab91ae61c086b901021cf23d7c6990cf51e6633d84930f5e1e623d9c5d119f910b63a6842c8f4f1ecc3dd8d06815318ec05487a08e1f02f405f870e8d731c1c1c086b901861e9a18ac315068d08d603482350345196e6558cbd0a1e31d2152d0e301b61bcc1ba83590e8e1d3432d82a48f771b4436b8c908de748cc17844318f7610c465845d98bb21bca33dc2b70cf60ad218dc6c506361afa218c431086a321a3ddc433086a31d23bece070ef91ede05a8455062d1ed63a0831687d70fac50d47b38da61b4464345f18e8e17c23d8c3af186d17963a685e50aa11ebe05e828e87971d4c1e547ad93b623944eb47a9805e1ea22c1c9d113b2160c4e547ab8ee61dd45d345878b0e257c4ba858312cd1ea62548a268f4f18ec39e8e530e1d1e8625086c48f3f1b5436c8d068f3733f467885df19b11e6675f803f06f513b67f88345883613b2138c34504e11e362cb8cfa8a17381c648850b19f511f63508fd8868b034405f834483af35044a5847d03aa00043c681d71b491e366d4847d1b5512261508f94890b1e3424484851ad11e366b2848b1bf51e2635086508f07133c84e831c8efb31bc61d850f18b51bc637880c88b2743c40808fde84db09b42ca85928eb70ab415391ea8e83020c2508636800b0014360466d9c9619b4836431b86360b5239ec6c10d86020c1c045ad808e16b20a4c14906f51cd621e8de68e5f034416f42a586f604cc72a80db05ee0bc404d80bd07710a7615282a3053a375a394cc6718e11c8e8c591868b27164c2d2858b13a1164e4ec859319951c8677b837a8e3b110429347158dbe3342216c74b08591c4653e848f15051c362858c908ccb379c332837a84e71dbc0b282728e17118420b91428e0b111c09d908a8dfb43dc84a86fb874e188a375c6eb17ba173c50546f3941a173c5f546b382621aca354c53b0d5210742e246bd86ba))))) (q (q (q (ReplayFast.packedGroup 6 0x2d6a295c25f168105f629b817c81e303c4295456b8c821eb20a6c63d0299147e29d87a8871b18e41c644f5805e167a0c1c639030512ae31d87a086d714f41b5422189f2088224ac7731fdd0f9605b84f482fb0f940be438d86c61882146c62d0bd500461c68011051911f64ad8be482ab1a5c0aa42a1859a46ac1aa860d0036007c84582a10e961cdc83742a1802a0a84255444b859a412c4ac8453000901062f383af008218b4348812b1902194c32885b50762336c24a88c3087e105c225847c892b179c0208c8103b1124e2ce8b4e889720a433a8a96874f039c77380eb0df508ae1d390ae82570ebc020862d0bce08ac07783b119b6160c095844b171607ec0c1823708fb16445af444ba0923ddc05a84250df2147c33687dc880b444c29d8464845701041d785e701de07665a7859d19b504ae1d7804101de11f207dc0bf0eee03ea077c6910d2607641408ba9056a03bc18a40418bce04ac8c1864d00823fc41d780410256179c0ed9183036e1932095c0410b1e04c42ac84050082163c74483af17f604ac7448793045504ae3c9812a8083179c24a8041075e124c54640418bce12542c783af151a28a41188aa502ca42640cf8041089600ac2bf4495892a15aa202c04d0b1d0afe5c682c9084d0856202827d156904f60488ca682571c1c1188e89199204c47438cbf0a7e156423984b1088e07c403e86fd027a3a2c095821504f219e210ace99019a447410a82be860b0c145f686dd1eb908ae1188f77088e10fc66481310afa08ac37e81f08b1f163c2c985e70b37191c8c145938f26179c54f858f8dda0ebc2c7837f17f5163e3c985e7075e1bb41f182e68b131e444de458391fe0ecc474456d87fe11c40bf40cb8086032a212cf77016a15a421241cd8a7207321f1d0f507c5159613c814c860f1da41ff8307171915162a2867f1859151636986c917c112fe2f38f32892b16748c1449386f2194a23ec5e71379112625f864e88631e5435041b78a7210fc0db8425888e10fc38543a3919a2cbc2814393a42a423c84f841d0aa90dfe29c91ff10522e7c21f855085b71a841c942d9803604ec1bf41d98d2607620c1c35f030507ee3b68ea11cee0b6c16c8e2103f6093c06887dd074615b407d44198a721dbc0b28c4487c741e40f9853900c206dc0a043bf82ca068421c804116c90e4e2b2865086f305942b143778ede25ac840435b85a6109a1accb7b00650d4e2a2835286ab46ac02280a486a71d9c4bb854a85d7085406940ed9bb603b40cf42c18f262fea152c48d05490afe311850307c508ae165822a857741b484982f6854b1b7483640cb8de6032c05e82dc85173de40f8426982c2417a12ec009007e29c400483b7136902b616580ac815702ac537423984721d3a11fc2d9092a033439740099fca002211cc253079906b607a87231fee121407a416f8c6a48c20a4cce10755050e4359030801339540044123869642aa055c0ab1865044e38086ff01a503fe67d806b997a165c637400980122abc035407193024102035c03f07562ac401f8cde80131e440048143007e0ebc0a480ff00e21ebc0288c230ea61e4c46d889d10de09a403540718c6a1be40388a2e81ff0ebc3c98a37075e250c004862d0576050a055c327153901c637c8037a1e2487a004c3af18660ebc0a48009028600fc07f879300e202ac6118b9518522da453787530da21dd4313876106a6388c11c8113006e303c29a8bf68157085c4754071815601c433240ff875e002401f8a6f01fe05bc0558793024503fe1d78be51436176c6148b950eea0524611817b17ad02ae01f86a1083100de01f816f0d361d9c0c5853920721c840554009875e30cc00483af170e00fc5378c29006e2a72004c23f186608fc3c980ff028600fc537824504ba044c4758c1b0f562a741938b951436303c0d6828b17ee1d540048613212d0a2e0a1823f04d300fc0c583aa84bb08fc01f879314de09141a180ff16562e546148c1b153a2da45f2877504d20c9c28790970ea634b40bb8c22848b1b5454e423f807e0b040a18217047e1e4c07f81430f9a0a2c48a803f04ba09141d68b6c851708fc36a8aba84bb1d4444e886f075a0b8454591f316c508fe0a18217007e1e4c11f8a630b32299a11fc7930286062c11f8245807e18bc7bb85f308f907960f28a2d0b9a28920f2c5db0b9e31e20a1c1e5077d048e1d78a17001e1ebc0a481430eaa2fda038d127007e01c409186a1082508e63a980510287221c43b814283cb0ebc89081e4841f128c83a85c30e921e0469c4057886e015a0f2c03f075500de01b8c2e82ef0a2c2c98b4882df00fc1224037864e1b7c38c8895112e21fc43c80370cc22d420a1c3af16d230a46198661185d04fe3b98775152104f61e685528257154c3a4878881b31b6c55686d3158d00fe72a8fe506f61bd401f81370bce28da035cbf7092244f4584403f8dea269401f806b0bce0dec09f80d9128617c421240d98f6201ac01f85e70a7204ac09f89eb12860dda035c06b0e7a02e2035d03f00d6444c0a1837506f60d6409e864903fa2062035c03f02de03643d883550eda0a0454089f102c20bec205806b01a20c8407d40d982de2abc0bb873d007e1e440b785e706f63204871811705d603643d380510e82055a0bbd12102df1cf4136414994360f945ca4143807e) (ReplayFast.packedGroup 6 0x46c69e8281143213ac20381c888df0604320846d02ca16c411a82310f2a1e4c06f86990a8617d4069827d156a339c78482b088db0604227c3e3145110d61af85a087c70f8c87a85e306be107e1418a9687c73a2402b4181951a136c0c08a8c85832fc463d8a9483031b1c0c040658d2a01920c0c491000e0604160864117f60b0e289827900da03ee34c82b1056a02640348553200a2a8a04cc2b1056a07dc0349005073101b6289827906be00b41b5876d09b2141c0fe8a810be2058416181b304f20d7c540876d003a094c18c81fb143203ec8028099055e01b424c43c98c821f2a0fec53b03fa0f2448381b304010f2629d81fd00de0d7435d41eb826219bc3b682810d2a01e407284eb0c72129a0c0c4910582001c5fd8003826208c474381811992144c2ac874900d207ac0f8800300460b4c36243218b261e5a006c1310cde1db40fa8281088613ac006847b082e060c5d0839f02c20c6401181fa8633060c18c85650b26102a160ca8d17f6001c02b826b846204c42dc818083f30a040fc82af02623a1c0d28671154507e6098803d00ce07c4743806d1c3907d60988558834304c40d080670d55068615a82b704fa0d1c7209220800f3f94003406586d61db40fa400780ca001c7994065800e166a031c2790561001e0318065000e160c0fc8cdb04d6124a076c0ed034109ae0f98477050608da0fcc007092107d62838b970506144a05bc3c90981001e03280630502001c19d82b0800f0194140829102ea018c320800702ca16c40fa8ab519ce2a5c13591eb064211b427e807f0102006403e8083016e03047e2852d081607e48ff841f09a2248421a80fd1bd237b47a68dce800f2fec2bc8065151a015c140806305820dac1c680e50182030c91e840b000d0cae14085f305690196237807b08de1e54237806502ca08d4031832b0462440406f85430bea113c069432b88de019413983e30bb21e4c2ed857d0f7a30ac271859d06562fd22bec46f0f262f62032c46f0f2a11bc03285798c82181a032c06509232d7c2c88cda80cb190403289290b221242032c057151a0124031846f0f260dac2be841704f2095415882b5064a15e421780650b222ffc746886d112a300438a922e80cb2f545e8872900ca19ca2bcc5510af2156221ac641086a03d227eca9709fa0ad2227c27d0cb1107e792844f083e421a237cbfb06c343d4514411580660f3408a428b897e1af43df813301a501260338048822b0d840ae812502660452031cfe500c6162403186410d4508a64398599169d018e03187950c821a6401f822900c616c47994063945200fc11480630b363fc441491ff21ea10ec221867523aa1a54605841680c728a402b8229007e3a240ec803f00c508a6114803f08de3cca114c46f0b29046604b8131045204641454229826242ac114809703de08bc3b487910d320a040b78a191a46197a237c46f0c822fec303c6b3151910d621a843317b517ce1408d210eda13ac033851906ba181c35d4519826212d2286c131143212d2229c40709cd08be098822e8707037438f82930d7e0e0c02a416f9f8a114c0b7446f88de00fc3268c5487fb0ff40b08399139a068a1f7c3ef05ed11be54685190eda1a54140805705820dac1c680810106030406180c5247a3f1c205846f000e1a3a1c6c36b05021db428384d90be217cc1ae838d0a1a1d3a2f9c40b139a05842f645f181a20c8460f45ed85022a040d184fd80ce105a26cc28117422a8c1af84fc83fb14ec0fe81b30402136228cc6410d8e1a62024c095026a110c024442d879a00cc191843b235a128486b842c880f101c28c405b8816016a2f5c3ff23f106d63a287430aa2094c21782b90369176e3b98c10828b025c855814503d9173e1658b0e8b6b06f41ee44b78bda1afa1c2c0090f2d083e10790770e920e120dfc53b096e128c49c907520d606fc1c08d390f0e0c5a107c1c1041d16be44e873f079512fe29d85fd196512ae34c8782828b04140a2445b95ba05144b843f5a35a1b041698032870b128c69c9209038218641c243898eea0f8444342438486116a174c7530db2097c17440138cde14ec845806f00250c2616680a5012a023c255807d082a11744ac83f50226127436142e786120b42121c2d308b904fe04a82f6802b1d4c4438e030486097c09f4011894600541c4874900210b8601781ca80af0b8402b804105ce2ff42c68c12876f0d8c0a642e78082015c36742e1897e00fc173805700820edc26d82e0876f010402b84bf007e29a41db89ac8b4309e454b44bf8082015c17384bf09da0dca25fc04100ae081a173c04100ae2fbc2ce8bce80af0ebc7f280568197032c346405780ae1ba437780578bce015a032c86d112a48ba02bc06517f60ebc02b82e700ca12fc02080f50b462f7a25fc5811242256c05890f485cf28a4032c0570f262f9a02bc057164e015c5fd82e700ae0ebc0208a290922168c60e89330296301c3b9817b00ca3052173c3af1fca015c2cd41d992162bba031c5a318a9015e02b85db0f26287202bc3af00ae12fc02084ed0f260b9a02bc057075e3f940ec40578b420ebc3a88a8d04e6018c32e80570b5e16c63c989470161018e3b980628b5f1e4c615454d886e1532276c4ed1051167e5e88ae518f62a4a2c9c7690df20a040b7458f80d2034a2bfcaeb0752)) (q (ReplayFast.packedGroup 6 0x63400081eb185e0904219814c8003063408680070f760034595803f194a190407a87690ea60a0450c840709d61ebc0e488a10f4a01bc83f814d086600540349023047600020c6c10d000e1eec0068b2b007e329432080f5002606340f581a10326422c01187ab02f605320d0c35d07fe41120c9c42f021a0634006803f000e423c3d58160831b1da401f82810b261be48148ab5211e08848ff4161994a1d4c475910d185104ce646817b18d503de0118b2b0b521d4c451885502c205ec63940c98dae324a058c2790cf2063203cc7531c9e44341b78b4280df001c0068b2b007e32943b6828109d6004c320842f1f3e00540339023089a11ec1e6890708364304347875b1b260bba00ac7bb055e0c941208c8d182e08f468a4013821a1e44320810d01ea01e4006803f1402001c3cf8013022e0054475806f21ea1a640648b31032602c2064d0f5024a04d43b4827f085a00c41af8279073e1d3c0ca854f035901be3208015024a04d43b482811432073c23d80c9047e01bc2a8874d047101be09a843b0a9e105c0d04015824a04d407a876908ee12fc35e828b03fa317409987bf00d21a6424082b704f203dc100843b0639004e08680070c821e7c07a8079001a00fc500875320f2004c475801516622284438806f0396064e0c98b23166d072e62990a91a1901be003800d00f2043400a866f0ed20a0450c81fb09d601bc20b847b047101be2848078802b1904009817f0cde41e42c984730c821a6400988eb0f3e1da401f8a010f5600540498895085e155c3a4874d0a7e04cc3df81cb00de04540058279093a1202037c6990f3e03d400e806705aa0c6c255830b0d82127484284c90dba075c38b8a42802719bc3b4853b211601bc35e828b0f7e1494034801303421a64123863e834307fc11440138a7641ac25180130f0209420c9c25f15720684550410d800e30da03cc00d000e043403c416198ee31fc5cd8a251e2a31e2086c03f140219041318b2b01ea058408681cf14322cac01f8a010325073e21a882908d608020c9c64101ea00fc0a684330b260606120864103260b7a086c64104c600fc0868a011656190407a81618f221904293869900aa142c699410d8f22190407a810d02c241fc0a64161807e280450c908f0f561d4c595864104c6228443880f508662a743258af8829b31dc2c58c7e821b00fc5008a190502423c3d587531656190413188a110e210bc3228625021a019c034844d083602ca086c449034902c63a988a110e242a403d8b4280f300340038b2b0c82098c01f8797029a483403c81611656280402ac09300aa0f2203cc125026a1db414080b10d2a11ec03c8a4701ca349c51c89071c961524086414d8f2e19040038263001a00fc500814d0302073c0f5c4350a7241fc27a83be839f2cac50085a9004601563a988a110e2024c8548055155a10cc550402398ca008c67b41819656422c2179129012605865228b4d159614ac649410d8f36181401f8a010eda0a04275817505220df415a82b100ce01a4192810d08f6171c0728d2709fe241c06981cf15962d340b0825f05d236ec6ec8f391b9905363b6828109d61a5415a82b100ce1c9c2e341198a7a0532049c7530302443455f405584be190c5859135160d00060008241147d003600680550c820464098866f01260afc25a4119826219bc74481190f2e0cec30f8063084d02ce3b4828108a61a3a02ac00d02623a2432080550ed21e4407a85270a1a1a640f5835d0166156478f844d00ce226a0f5c6410a32003202ac00d1d121904664860503d61e5c19d861f00aa018c1e68e8680ab0cec178861f02623a241c1851905920874162872b00aa1c7c1d186e683d7190419586950f2d00360038641001a07ac3c8879e83d7001c00686d91595008e2c58cce801b001c320800d01ea008c55c8e890343162c5594023801a068400381310cde024c0f5802307fe090a0f5c1310ab219040f587ab026219bc0498417026600fc5dc87691d1210bc74385310e920f3413c9177154608fc18c81f904ba2eb459b8ccb03ea33da12ec03f0b9206020fcc7ab174e2cb46628ce903eb0d4412f875f04b907ae098866f0126105c3df81330ed2422c29d84bf037e14940fa841101a618fc0348279055e0ad419f8698801b00340038aca801b06840038cc9001905363a687490e8a0a0470e8ba10be236ba006c1310cde024c20b800d0046109c13c814c801b024c006818d07990036744800d03d616a401f8bb90262155c2178a130301024e09880670886024a0c6c27922ee2a8c134818c801b3a2401f800d0c0a19043cd86991bc6097c5a641f582ba0a220d0c1f50f2219040fc8699034106063a98181221a2d0a0c9c7af032507d60038acb0262423c003803f15b616a40fa8af8879331942198c8883eb060421781f4858333f42e98c92800f3f9400382c11331001e00382c1007e16ca160c00705823f942c142c1800e0b0488283c90b6243d21e4c9290b22247a160c0071266440c00389330c82030488985a30b1a24a407a841884bb1d4c754422985022a020c9c18115e901ee3a985ae800f001c12e807a83031b640c9407b800e3ccc2cd80079fca001c03d818107c608a4003c00703020f8c3a9846f140211b413985b10f2617642ed879507922284438859f0b3a0b0457444778ede) (q (ReplayFast.packedGroup 6 0x286c2ea8c33194a03dc06b8641022a1e5c18381a1171e05fc4c681c701ea09040fe843308f904560038a1b194a04240f485d50da200040038753114222bc438885b022a096c681807b1c9e42a44c68117085e30a40ab907f211612345ac8e11181d0456000800714dd0426000877a81f729fc2cb8a7881ef0004003864101ee2d2c5298a89064e096407d40f7800e1904000897b01ed003e007924f00f503ee1a180e481ef0d0c05580e58d46377206bc0010761032629c81b3046d02c6058829d05323532058c29f052a0a8c6a940a586ba41140d0906f07f60294225833904dd02be1f08af8814b06f41c0809101490186030866e814304ec196855681371ecc660409999f2174c646406599ee174c644400180021e4c03240798942323a037c537092901b61b58427088604ec2ac4001807e000462a80071836000400385a513650196000803f153d018e09c8bf68003018c01f8001247a449c465406380c60004003924480b705948b284dd00b610e2031c007000201b403289750056009c00c802912a64594414806280cb0004003806480db48fc4ba8281018603040418081007e1d4c320898b12a601946738ab508160e3c884898712da17240848c53064a490c4bf406592ce25d42c5895280c7165c4af40558ea6393c44e836f10de2144259400180021e4c086404985362b8c1f48a068027004c3404035972a0684617402382ca00548328439213a12da00ac63b044900060008007146d004e2158340801b1da42f540038e1e0c52000c0010f2a00040038003001a1e4c024836b082e144c12a843504f21904359803f071a1c1c0b6869908e6380415a80b10aa6008c0fb81b51b8e1584669400d80021e4c0038001000600343dd803f0ea6190435984ed0d3232940098135024a00d410083cd002a1544217842108aa0ac402a81e50b5222bc443910d0482211444a8c651912343c1828d0c80ab09f42a887c9092e185c1ae85ef1e3e034c1cb8234806b00c47cf89cf0045005619286410f761d4c1e68551085e115400a81e50b5244346328c892432343a00ac7c9092e185c2f784c2802700fc3a986410aa6423c2ac853d03ca16a421788cd089a01e48868db500ce350c2418c64801b19042d882810a0e1acc0068013026a057400a81190aa20e9c17b40138aa6156429e80af0899003601f86410d66329428382810b621db43dd8753064a0cd419c800d026a057400a82970232079445085510f8a21c43d2842f1a4e1a3c7f686dd1d1a0ff438c816f1a29003619c8335007e19043598ca50a0e16c42a9908f0ab21d3408c81e5085e112c1208c2e8007000400686410006004c2898279007e03ea009c513086a01b2006c0010f26001c000800d0026000c01f8bb90c821e7c34c80550a761f2440c8497006a185c2f78099056e09f42c7405583ca16a402a4035826a00fc3e4909f092e0d7422685ef1e3e02641cb82a70322068a006c013026a049423d82810b62000c01f8bb90c8200540f2803500c600340fb8e1d150e1544217818080c719042d88281002604d4092847b0006005401a876d007e00340cc81f71c3a2a1c2f68551083a0c5a01ac76d0456401418a8aa30f8a1a3a00ac53b080a241c3e440138f2641e4001803f0c820b0c84785a90ab210bc001803f177219043cf81e50126154c29e87490e8a156483c828109b211342f880670c9e0692001c00304d5003614082ae800301bc00080150026003432087970ed21a641b58023826a00fc100841704f20ad40fb839e802700540008013001a001c01a80630f2243d401f8007194a15ac595875314720cec09a8065013609d43ae80230572189c0998ad70385026e294809b05ed019601f8ca50ad603dc050855480c700fc65280650f22049409a90f50a7a00c4031835d070e035a031c51f019203da01ac641000e00340098001002a018c0c48527007e1d4c07280f5194a2cac34c80b3185e34cc12088a108661e94644803519210396003800d0026000400a80630c821c1c293869902da3814059c77d19f61c3463740a18062032a034d0f30de5018e092813504fe019487a803f0ea6190403480f50342329459587bb0a3e008c03187ab02f501a6034835d208a12241e04069807e1d6428f87bb01ed019609a8201082e095200ac001039e00540328007001a000400a8013007e32940e78641022a01443cb836b014100560098001026a049423d815d039e0a043b680150f221a5408c80e504661a2a00ac00d000e2cac0098001026a049423d815d007e32940e782810ea619043dd81150f5e22843d2814d01ea101c1c9806308660054034819903ee02cc2f6839908d2145a0aec76d06ba1f0c297414d800e2cac3dd8753007e329451c88a110e20e4c68c80630c5244d46394115839e0c82000c00100df1e44086406398ee31fc5128b9b18f2177c0be4001801a00fc003810d194a004c32080010cde41e4024841700de014405086990ada1ebc0a68161022a10bc13c80630aae25c43a49106829b01242db828a8143012420b8769007e1d4c1408a19174213ac3d783ed006607f423d818311d60ae44518817029a18a412080a1038610bc36e848d175e38a4267414d95ea309c5de406f809206843b4841704aa00cc08a83cd02ba41ac3c2839c80030434006803f000e329432080f51656) (ReplayFast.packedGroup 6 0x1a5c17b86310c661e444b0809501d62e440198733192e14040aa401780022ce4009c00d0026019c01e801700ba1e4c64081650462158c011865080cf00f400b8c8100ba10d404f405d9e66004a00bc05d0027005c01e80131902166c1bf8a288027019c00b8001007a2f3c2ce801317dd019e00b8001040d005e006803d00f6320400b843506fe27bc0338ca900d6285c05987970786085404682dd0f5e0bc4192909701fd01ae01e807b001a320400b837f00ce32a44f780b5013602cc03581e30f2e046c3d5807517ca1b4c07f407581fe443c84b86dd064a0aea035c62f0f820dfc10f83550f2e01ac5f286d3186501ae60d806b0166149c65489ef02ca01d488786dd15da41b417e843880eb1dd403b811f1a49019e21a806702ca01d432986551db60aa413e82f105ba0f0c3cb4075886a320421e844509ea00ca033c62f016a23840ad4017807a01ec0338c81002e160405989a518661094617862b0dbe19a4246848f181e406c3cb4067807a01ec6408c55002e26946198c1b0a2210943428c2f194a08643b886c90dbe1754887875715f1008e21a81652132067c03382ad055603841788a97156a008c18640578412053a01ec03d00ae01d402086b1151901d6568807481373294052808d815e2c5457140758172015c01e86b10082300c01e80570d62010460d8057007a1ac40208e0880af015c02ec0010d9d015e0008bcf1826162c5fe403d9e6609b200bc3b51851003e2ef811c801b00040068075013602ac0b2803d00ca0de4020800f049a13d405187930ca6005c054403d801a1e5400680ab013610d40b285b104e6023402b82312132067c06f8067007a03c40708543045a017421c4057811a015c03a408d801a02ac04d85b109ea02dc1bc808c815702dc04d80c900ea003454680ab04d5032603a8057016e01d41268a8c816f0004367800c815704c48c9400f8d22059434e9027088a003c54b82830cea0be2054c14701d9028e0b282da813f0de427a809e80bb3cd402e81ec813f08dc0b282bd23d2019c01982f90836194a046c435046e02348f4909904620af2046c067011a00ca04dcf33001901d6568800d80ea003417f407580ea00345e6407581921e4403a80d7016e02a203ac0ab001a035c05480ef01922f445ea8a930daa31541e1821502ca05d404d84e102d2156c3a8837d110e2254514814b049a158c5b991ff1d1207ac09a81b7040612bc2938bc5013e177425d80750a1e028c07e80d50c3a1b8c3728a0481af2fec05540a9815203260068bd8816f174400680ef18aa43d45e340ab801a2f5a054c00d01e9018e68c8b1d00aa344a006c063001a07642278bfb0019026e21a83c30ad202a409540998c5e0012032ca6907662bc2031c5a300190156315866a801b30dc3c88c33001a0a4443985a3001a0a4443980550ba22fdc006851100aa174c05b853b0002018c9058be480c70a4438986a3157a095c1938de104e2039202ac00d052221cc02a859717ed01560068055052221ca02ac00d05221c4c000851100aa0ec41a180ab17722a7436a80630d62149a031cd310ced015614887130d46214c59f879f157a095c19383e71a56425a009c0c921e900360068873001a004c0ec8bfb0002304c07783608027306c006c5a314de00342d185d30ba2175400080131846018c05b80551902406c24f85f90002308c3b7811b226e08645fb81670e0a1c2a031cca916563a242c0401381361da403d80d70ba2174c03d806301ee09340328099002631da07bcc9f1972004c65a4063813617242ea85d300c502de2e48c0e80c7286c0318c0f037e2f9204dc09b016d035e34985848137026c1608b3d142502de0008d0a801b168c02a807b01de091400640a9815200cc22280b4801b003457c40778ee61dd403b8b2d15c618bc1ae812e801b30a43ab851100f62ee445680b706ba0ffc006826501ae1b7436f89f3185e18bc1bb40b78eae2ee428880b70f5e03dc88740b78eae2ee42888a9d016e07a488740b786fa1b7437286e31fbe0ae407d85f9016d03ee3ab87ab0ef2425c40d8329172a24f44a08c0f12ae309c0d78f1081ef1b7c61740d7a21e1c5c39d8739101d02de31787691fbe34e405a878f225a39e429d8aa480f7000461140558e261e5a01ac4f70361003e21e8445082d001e0048c3680030004004810c8003001c4a180010f260422000c0010602001c57c80f701ae003c02a8035000221cc0038bf702120f0c2524035800221cc0038e89026208bc5ac803500f6174c2e4847d2112303a01ac3bd0002001c439836d0f2e13a45c78035181e069c0a1407b8002001c3cb8307034213a40068b8d131a0a1415c8c530692233c12d84510e210156000800f01ee001c05b8063162a30cc368877b00aa314c4c68b9517ee1dd403d83cb1ca2045c313842f086e30a423e921d058e0e6a02ac25b00aa1dd452e405598661b4412d8054816f000443980f7001e035c09880b70ba6048c23e40b78002001c58a87970ed204c47448c330da2190407d8c53131a2e543ba8e4f079610bc313908b18521a8c05b839080ab1d4c53f8a5d07c20e2402a8895085e10dc0c28a7c801f03dc000800710e6329450d85d5022a003c3bd81a1131a314c07dc25b14dd003e0038c330da207a40008873000e3294007825b01f504560008873000e)))) (q (q (ReplayFast.packedGroup 6 0x4200ec539003a00b401883630aa61adc23c867c8093019c3c987670012000429c87af0092085c475810b0196007403482f100961e4460d832501ea214c0288a351865032e000810b05ea01f43b385390a26039c065907e81cf01f428980ef0ece0024888804501ce08041ac410b8ece002429c808121e6154488885e08213117417083da820b00c407f410182be244401940ff8c7a0b2c01e40fd8066105490840cb8196007403440c187f207b201ec6c1044e1b1200cc01901220b64060803d02b103ee0198ac9028103de3b9866681e3040c1128106804f009c88c40e5807e0392013c02d004e144c7b440ef80fa144c81140ed8b9a1842005c00b0acd017e080805e802b18d400a40eb8bae1532044c5cd0111039600082e481c300040b840dd80022e7205dc001146102de2e58fea80b7000402d40af80023142053c00103510276040835a812b18bc06e40898d9a317a03dc6350d7101ce315833280af00041d74047800232da01dc7670ade008e91c83c48043044c1e0400b80161a1a008c0010421002e0088e5500e6002c03d801d06ba1ad401085bb00750086039800b003a004403d835d05ae1e543c88d9f008e008472a8057099e1354395851d0e62157c3f58515166a39dc1598d5f0046029c1d0855c80471d142a0802314f501ce02380110f2a015c3c88d9f094601cc16886190a82157203dce5500f5008605e80bb0112135a005ce55008e00443ca80570042002a023ce55008d024e0c58066808f0c0400887950f22367c586843b0a761104173809d0886105402b803f04ea0084650804708f21572023c7950f22367c586843b0a761104173803f088600840088057082a10bc04a872b09a6099c04280bd000228041d7840d01260ae41e3804703ba081204acb0d0a761e543c88d9f087611041738443007e008420a82751942004402b8a01013a00cc21780af0abe0b3c59a8094812728e413080931a1502be008879500ae1e441338afd015d0276016860a80431e543c880110076367c251849b093e063c04e8020815f148c53084d2813b15042fd84a3093e063c20a8c0d0ede21d2010c021082a0f62039c7950f22367c251809d06621864169872507ca01ca053d06b244502561d78094813b128c26f810f014e1b0c05781c50dee01cc2af838a812b30bc61188db0481023e1b5852080c31dac34f401b8bc60182008ce5500220cec180401185e200443c887951b3e02dc04a801b038e186404782c9058a00cc2af80d31326407421d80b8803717143a6921105c5004624d80110106006c19d83f10436356403b401b8036127c04182f705e2025416480328037004424f849b0b76020c016801b06ca118c65083dd07ee0fc404782f68023362c00880e50076027407040e59b1648142e185bf0e9a151c3c880b7012a11c480780e5066e000420640e58b8616fc2a38d8b016e025407240b78c32134c68b80b70abd038624d849f01c207141f8813f01cb11c41e982f081c3004401d8357093e244c1ee85c123960b243a287490066185404a837b05ee16b4620407580022daa033c07500cd037e00081788087010c08281e70281035e20e91971c710356384862281933eac84f8e6480f316ac8ad405f96920a1a02ec05f07aa2b0202bc20f00490136587804d019242ac25c810500f201fc2288685082601745be84610ca610f47f680330592015a02ec451061e032425c807f21560414209868501aa013403c81c103760b741dc8b130a8216f47f68ac11a0200fc02e8001159d035602680c9215612e4082807f0e8a1d0c4708b0f08a2104c329830f087a03540dd80d70936130c35084650dc2077a06bcac107a216fa06ac04d161e032425c807f215604143a188e10ca610f401982c908a2104c7f6868500f2015e74c81d100ae00fc0d1805c80f301e431788e11eee173c0194079887a01e2064c0c9046201346058685149d032602680c9007e0d2a064cf33009a0e14033405da15612e40828097028a116c58981c100b903060459225139102ae00080ab0c1d02de16282f2815f071c08540ab8012344a002c707063e384c0024075807e01d2054c00113ed02960008372814700042bf8c02801f14dc007409f803a453a04dc09b15ca00045aa83a917ad026e000803f09ca2f5a046c00100f71e440b840778002077a03ac001029101ae1a18057081e0bd2033c0010f15019636881d480b70eac01f878a80af033405d8348807b0b1c17a4023890a494c391401383e2015c0f7400d8a021ee2000c00d0026008c000908300120bea000c00d00b61e4c4c78a8d004600340008013126e449c7bb803c80b7000400689370b0e008c00691271eee004c01ece91211a444c2b888dc8047004c01e8065001a008c2d880c5018603040158027003200a491e805a80cb0034000893700460594060806505022ea45438f61156901960068065124a250c0064065805647fc5cf88288047160c4a140139fca076c006cfe5001a1e4c035400d801a1e44035400d80460d7c0098b49001a01941d8841f0d41008e011800d00ca21cc11b806705fd01ae006877a80cb003403240678b2e2d3c5fb406585fe21cc5fd858b1805017605a868c804700341d840178eae2d32009c00d00020194611400d802600340268016801b0034009833b007a005c6408ddf0fb6) (ReplayFast.packedGroup 6 0x114400682c5174a00840898009023a003c00a8049008e013c029815907b21d34038815b02ba034c045803d03d9014e3c880530f1e1d940b380aa80a700542ee80e500a318a43a980f10236048c02f834f091e1d8c037404f8f22007c3c990370bba030c026c123014a10dc05b4047801a0ae40078015004218a4365811300120474357888510b6013481b85dd008e030a026c00f002a00843658629001a0ae435788810ee21a940898009023a046c091805f03c21e4c299813100a60292023c11b02461ab407680468093003c00a80210d9618a400682b90dba1abc44288450226002408e87910f261e0402083d90e9a01c4098812f0236048c28786ad0112017c21b801f014901060898793001e005401086cb0c521abc442885b034e056409881231e162adc023400d85e20f5c3a383db037231840208ba5022600347338311054e130c1478b0f05ea1c0c048819703ce016c3c7400d82261e443c9832507ae1d2c3a3834d07b605640dc8ba5001e005401086290d9600243a98051009a130c19c800d0f1e139c27d804f01562b040398122801b069c3c880090bba012427c800d09762b0405580f100e6029c092404d8f2203a2010c11300420422007c00f022500c636e81090c561abc0978131110a048c0398845091e0c9448481d2801f078c72a8031021204743c9800f02c1011e0b680a4801f0134057804701be004464080ab0c561b7c4e3800f015205b600f805e816f123c09780a5016e21640988843112105860f1804d02b205843c283d90e9a1d2c0b290a50ca505860ac80cf020201c4041874908520582039c16d00e621fc44a812f0e3604c20b6c6df01bd059e36f812e82c303f41968652819f05640b34035819e02fc0628034823f11d48a240f18b92173408f402d82c20c6c0b280f1005a446a04dc47f013505a62d584b080e3170403841678b8601c20b2c5c500e10586251807082bf12a4038415d8bfe01c20adc5fd00e105660e0807080d7151c03840598ea60162015c4ef00d5006e015801a829f01d476b4037806e05da024c07f009101963a98064825748ec1fa4051866a0142094c14f024f1e4c08940c38bf201c202dd01100b50216094825f025501061b285b4800f001c04640318082049c042401b8062006a029c109013610cc02980710a7607040614057a3f601c200ac0570029010e02b804280b7015c02d40ab80ae02aa00bc057002d018e02b806282ab015c1f540b380ae02ca06cc05701b1053e02b88da829b015c14b414b80ae098a0a4c05702d9051e02b8bb8828b015c652414380ae255209fc057121904ee02b88e28273015c4a1413380ae3352098c057183504be02b8c328257015c556412980ae2c2a092c05718ed048e02b8be4823f015c63f411d80ae2be208dc05716d1046602b8a84822f015c54e411580ae23da089c057186d044602b8c92821f015c5c0410d80ae2912085c05714dd042602b8c2e820f015c565410580ae2d32080c5f700e103fe29d807080db2c3c164806c81f704b419e40f5837a070422d40f18b7e01c2077d1cb00e1039e10683f307dd03961b480db8f260382053c7730a6e06ac3af8e80802b342c004801480bf039405140078bce001a01bc05f006d01c603880a681af120c04d40cb8916026a061c6a90aa102ee1b1832e807b11640334021859a0bd403e808b012200f40de81b9004102e63c98767017102b678f80da810b00042f440418082449c370869700ed010602086970109029603a8a63007e02a204ac0090151016e0cd805a80eb01d41d68291010b014461b4075810a002403a4085810a00045664085852201441d2800107662e0a038c009182101ae11184ac80a3002403b404989e60baa022c50f0da602d42178fcb054a443a021cb0b13f2021c544400b964a002a01ed06f059a0d941ed8403004100ee0408083018603143ce402f9eee1bac0194023802641e4033801d826e038200cc41b11bd005605280bb167d004e0008793003a00bc01180151d12011401d8c470086004c00c809705da025490e85a70079010e01d80151d121e4c00e8001005e008c004813b0252010c8e680fa807700547448793003a00040178023001214e40508d3d007604a407d85cf01fd00ee74487930ece002401d4045802a3a243c9801d1592000401780230ece002429c80450092028469e8105006604a401dc487137e270c10984bd00761e3a024c0151d120024024804305ed01260228015003a00040178009003202545b9811106ce0b2c178404588a2005603385390ece00747f8802f008a085c02481f30002008c83c80f10029012631e80ac802b008c0048367020200542a540459fe207cc000801d005e008c3b386f922c640a431a82930066041c03385e301ae0d4a011c009004500be00e8309003e0a8400ec001075e007400fce8900cd00764a1800900ce012400f801d0a26061c0178045067201da022c01d0a720144278804480a31d9c29c857b0c0618041f884c300d501163b3816302be00cc02284bb01a6119c2bb404588020b14084402f85ee007e03e80670092007400f876700a20114017828d08bd011603e801d003e00cc230843f0ca5007e03e801f008a0732028c07d00ce012400e851300e20024652818716621e4c59580850012214c3c985390f221544059842f098a)) (q (ReplayFast.packedGroup 6 0x42489285e304fe0c8c8798363243a00b405587730f8d002e00680148013019c7f88e89025200240018015085e002c01f80231caa1a8c030869f02aa090408480110de1002e2178e89025200240018539028a008c0a5800f0ed600442bb800b01860382008c0030689003e00a80ab0d321f1c3c88d29001b3254082400b8296051409480150ee6393c3b9814b028a04a400a8753010a0164262886f0086192c08b40098006005429c8d3300ce3a2483c8ff1031604a400c842f1bfa035c6b4819502d602ac0a281230dae1f1a001d0790006002403381370ac6377c03b40098006002403381371fe2414c1058077087e32045cf400980ce00243c9801c8013000c2b18b730f2d000e00180090006040c0008539001e04d47f8843f00163ddc3178033082a0edc1698b7302a200dc13b8ddf0131002e0008003001e04d402581030212002c319846100fe0032005c0010006003c7f8843f02c604d40ca81370096040c29c801100fe10541818b7302a215cc2ba819d001612b401584fb029203540598dff01ae35aa008c1090002000c0078ff1087e04d40ca804b020614e4006802906c6213c07e8b730ae615d489480ef02d2041c088810d091e021c69d80d71b4100363b88ff1087e14e42f084550102050c09d8165091e00343798114801b00343ab8038801f040c6238f851f06478c066809f0282111c05a909107bd000e000891102063fc4223843f0066000c007801116921a9c350401180063fc4220844706ea008474487590252003c0008911020611845b9843f002e1bcc082802f19020ae43ab85450021005e0018ff10882111c1ba80211d121d6480c8129001e0004488810308c22dcc29c80d9004a02fc32b81510ae61c3c077807920da005a012c00f1fe2111c00183750042065400089110206118421f8033004a094c157830f068d009622080d9088e00847448759203204a40b180011222040c2308b73029a10fc019824904f609dc04c80d302921c1c08286570eae15cc2ba80ef02d2140c282910f00490086081801f0281003e7f880011222040c22384611bbe000c1ba83008007000448881031fe210fc223803308c2092c0188f83032a000c328872d1bbe00f2001c5391fe2110422380011222040c21f80330e8e11840188f831d1201a42f2875902520654125824f01b200843c980750ca2003c21882af00063f7c00bc0170292018a010cff1000224442f28447087e040c23080311f060654019824b0042034405f8077068e0aba010cff108821c740008911088e10fc081846100623e0c744920d032a26dc019824b049e3ac401a80f900820d0c15a86930c120082020c0bd0002102201acff100022444223843f020611840188f83032a00cc12580d3006a0c4c157803d8162042a01acff10e3a00044888447087e040c23080311f0606544db80330496093c3a380350192008201ac5390aee182403a8c81021500c63a3853902c6007c08f4021804200c404d80d71aae358c0a78d5c806300c40658d551ac2053c6ad40319bea37ac0a78dee804300846e880cb1a91008604d8020802302ac0088108804b0da406f402181ae352a008c14900a9003e6408118801b423409f400982261e4c0048131138e0252004c001001a1e4c012879100120044007921d0eca18d40ab86f9004248dc01a84231c960274063853912710086006814710a6047400687cb091a009400880dd0ee61724457885b1c2205b2007c00d022e000408d8793001a00240a3800f0f2200040108015026205cc0068025002217243ab87730d06011409140218156003401280110012051c3c886d904be007c01085c901b9008631387570ee60194451810f01ee04ca008cd2102b203fc0b280bb0142057c213400f80120472006c001001a003c00883d3161d0046008800f0972044c00684010272039a008c00f0972025c0f7800d02261dfc3c980c5143e048409680fd015a0f3c587400f802200f40078e8b00cd003e008801f0226049c0078015004218a4004811d0ea60564018805e807b004400f8127008e044c0068021001204740078015007a18a400487530082056a01ec1131a42100401e4011822600340938047080610040078021001204743c8801102b2056c02481ed00ce04e422c404980fa115a023c11300120474072811300421a94004811d0f22003c023801102b201c4067810100d6020c07e84ad01c61e8c196813d143d004600a80110ee21d4c247812f0262029429a843711223f2c420886f10a232141b880ea808f044c0078015004218a4004811d0ea6007c02b8041814600c60788123091e14dc08d8131069e1d8c2ef8494801b2e9400780150042044c3c8800d05720b14164804705da1e4c0278031009217740288041009a0562020c113001a011c3c98ba505720b1417682c9009e00c402480510bba1e4400780150042013402040518bba00840898009023a003c00a801f00a20564020c15b018100c600682b9058a0b2402382ed009e044c3c88793001e005401086cb0d4a002408e87470eca1d9c1ec80ab02b2010401880528093003415c82c50592011c176804f022601243c7404f82261e441928ba5001e005401086290d961a94004806d0172013c3c786dd0d5e21fc09788950e31013e02784b903e206f41e880fb01e9013e079805c808f) (q (ReplayFast.packedGroup 3 0x3fc400d800d20f213c4013912504fe00040474009885e3fc2002c093000a000c00a8539001e007c0948145000e019c7f884f1085e009c26684c70482002408487930a3600ec03d85e30d8a054c3b590f280133fc421790790252000c00a8c0b0bc6002c17a8009059204243ac82408017302c2f18ff1085e41e40948003002a051c3e58241021209fc36282d3049e2dcc005400f800a036c04685268013449c165827f05ea132c36240058012024c033800d01c100060058001082a04ac1db84790009002e0948015028e05340058e4e801b41e40018ff1004e10bc29c84f11d1204a400a879100261d9c3e581470482) (ReplayFast.packedGroup 1 0x8983950776024c00180150012019c7448129028a0904084802301b6000c00387cb1d12001428285390166)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35077 : (runProg 6 (evenMask 217) (s35077,get4 s35077 0) p35077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h52 h63 h64 h82 h94 h96 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s35077 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3531,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z720 7),Z4972,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1594,(R (R Z5622 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2444,(R Z7832 u52 52),Z2444,Z2444⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3805,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z952,(R Z5156 u63 63),Z952,Z952⟩,⟨Z1825,(R Z5737 u63 63),Z1825,Z1825⟩,Z2658⟩,⟨⟨Z410,(R Z4266 u100 100),Z410,Z410⟩,⟨(R u7 Z1139 7),(R Z5356 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),(R Z5856 u63 63),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2866⟩,⟨⟨(R u44 Z555 44),(R Z4706 u63 63),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u28 Z1347 28),(R Z5506 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2241,Z6895,Z2241,Z2241⟩,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3610,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z769,(R Z4998 u100 100),Z769,Z769⟩,⟨(R u65 Z1695 65),(R (R Z5640 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u128 Z2500 128)⟩,⟨⟨(R u7 Z302 7),Z3839,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z982,(R (R Z5256 u100 100) u124 124),Z982,Z982⟩,⟨Z1903,(R Z5766 u124 124),Z1903,Z1903⟩,(R (R Z2717 u100 100) u124 124)⟩,⟨⟨Z467,(R (R Z4428 u32 32) u96 96),Z467,Z467⟩,⟨(R u71 Z1175 71),Z5384,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2071,(R Z6047 u82 82),Z2071,Z2071⟩,Z2910⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z4812 u63 63),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R Z1392 u92 92),Z5547,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u44 Z2258 44),Z7016,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3674,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z811,(R Z5053 u63 63),Z811,Z811⟩,⟨Z1755,(R Z5666 u100 100),Z1755,Z1755⟩,Z2560⟩,⟨⟨(R u71 Z324 71),Z3979,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1049,Z5307,Z1049,Z1049⟩,⟨Z1948,(R (R Z5788 u63 63) u124 124),Z1948,Z1948⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z487,(R (R (R Z4463 u32 32) u96 96) u124 124),Z487,Z487⟩,⟨(R Z1229 u96 96),(R Z5407 u63 63),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2121 121),Z6733,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2948 57)⟩,⟨⟨Z635,(R (R Z4847 u100 100) u124 124),Z635,Z635⟩,⟨Z1458,(R Z5585 u63 63),Z1458,Z1458⟩,⟨(R (R Z2344 u110 110) u125 125),Z7266,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3422⟩⟩,⟨⟨⟨Z164,Z3754,Z164,Z164⟩,⟨Z885,(R (R Z5116 u32 32) u96 96),Z885,Z885⟩,⟨Z1789,(R Z5695 u100 100),Z1789,Z1789⟩,(R Z2635 u52 52)⟩,⟨⟨(R u7 Z343 7),Z4094,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1077,Z5337,Z1077,Z1077⟩,⟨(R u7 Z1987 7),Z5823,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2829⟩,⟨⟨Z525,(R Z4586 u63 63),Z525,Z525⟩,⟨(R u121 Z1277 121),(R (R Z5437 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2198 44),Z6849,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u57 Z3033 57)⟩,⟨⟨Z677,(R Z4901 u124 124),Z677,Z677⟩,⟨(R u62 Z1507 62),(R (R Z5604 u32 32) u96 96),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2405,(R (R Z7559 u52 52) u82 82),Z2405,Z2405⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3547,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z733 71),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1600 u96 96),(R (R Z5626 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2450⟩,⟨⟨Z286,Z3821,Z286,Z286⟩,⟨Z966,(R Z5206 u124 124),Z966,Z966⟩,⟨(R u44 Z1833 44),(R Z5745 u124 124),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2662⟩,⟨⟨(R u65 Z422 65),Z4298,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1146 7),(R (R Z5362 u63 63) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2038,(R Z5861 u63 63),Z2038,Z2038⟩,Z2873⟩,⟨⟨(R u44 (R u28 Z562 28) 44),(R Z4718 u63 63),(R u44 (R u28 Z562 28) 44),(R u44 (R u28 Z562 28) 44)⟩,⟨Z1359,(R (R Z5513 u32 32) u96 96),Z1359,Z1359⟩,⟨(R u44 Z2246 44),Z6900,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z785,(R Z5020 u63 63),Z785,Z785⟩,⟨(R u65 Z1703 65),(R (R (R Z5645 u32 32) u96 96) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2512 57)⟩,⟨⟨(R u7 Z308 7),Z3866,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1003,Z5264,Z1003,Z1003⟩,⟨Z1914,Z5771,Z1914,Z1914⟩,Z2735⟩,⟨⟨Z473,(R (R Z4436 u32 32) u96 96),Z473,Z473⟩,⟨Z1198,Z5393,Z1198,Z1198⟩,⟨(R Z2078 u100 100),(R Z6383 u82 82),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z2914⟩,⟨⟨Z602,(R (R Z4829 u32 32) u96 96),Z602,Z602⟩,⟨(R u28 Z1398 28),Z5566,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u44 Z2262 44),Z7074,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3352⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3690,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u65 Z849 65),(R Z5061 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1759 u100 100),(R Z5673 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2585⟩,⟨⟨(R u71 Z328 71),(R (R Z3999 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1054,(R Z5311 u63 63),Z1054,Z1054⟩,⟨Z1954,Z5798,Z1954,Z1954⟩,(R u62 Z2774 62)⟩,⟨⟨Z492,(R Z4469 u100 100),Z492,Z492⟩,⟨(R Z1233 u96 96),(R Z5414 u63 63),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2128 121),Z6772,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2961 121)⟩,⟨⟨Z646,Z4861,Z646,Z646⟩,⟨Z1470,(R (R (R Z5589 u32 32) u96 96) u100 100),Z1470,Z1470⟩,⟨(R u62 Z2351 62),Z7299,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3428⟩⟩,⟨⟨⟨Z184,Z3763,Z184,Z184⟩,⟨Z926,(R (R Z5121 u32 32) u96 96),Z926,Z926⟩,⟨Z1803,(R Z5702 u100 100),Z1803,Z1803⟩,Z2643⟩,⟨⟨(R u71 Z363 71),(R (R Z4140 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1098,(R (R Z5342 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u7 Z1995 7),(R Z5830 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2848⟩,⟨⟨Z538,(R Z4619 u63 63),Z538,Z538⟩,⟨Z1288,(R (R (R Z5441 u32 32) u96 96) u124 124),Z1288,Z1288⟩,⟨Z2226,(R Z6876 u52 52),Z2226,Z2226⟩,(R u121 Z3057 121)⟩,⟨⟨(R Z699 u94 94),(R (R Z4939 u32 32) u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 Z1519 62),(R (R Z5608 u32 32) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2426 u63 63),(R Z7610 u52 52),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3583,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z742 71),(R (R Z4984 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,(R (R (R Z5631 u32 32) u63 63) u96 96),Z1659,Z1659⟩,Z2454⟩,⟨⟨Z290,Z3825,Z290,Z290⟩,⟨Z970,Z5227,Z970,Z970⟩,⟨Z1893,(R Z5750 u124 124),Z1893,Z1893⟩,Z2693⟩,⟨⟨(R u65 Z430 65),(R (R Z4320 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1161 71),Z5375,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2047,(R Z5867 u63 63),Z2047,Z2047⟩,Z2877⟩,⟨⟨(R u44 (R u28 Z566 28) 44),(R (R Z4738 u32 32) u96 96),(R u44 (R u28 Z566 28) 44),(R u44 (R u28 Z566 28) 44)⟩,⟨Z1384,(R (R Z5517 u32 32) u96 96),Z1384,Z1384⟩,⟨(R u44 Z2250 44),Z6920,(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z797,Z5038,Z797,Z797⟩,⟨Z1723,(R (R (R Z5649 u32 32) u63 63) u96 96),Z1723,Z1723⟩,(R u121 Z2541 121)⟩,⟨⟨(R u7 Z315 7),Z3875,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1018 u82 82) u92 92),(R Z5275 u124 124),(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨Z1922,(R Z5777 u124 124),Z1922,Z1922⟩,Z2743⟩,⟨⟨Z479,(R (R Z4442 u32 32) u96 96),Z479,Z479⟩,⟨(R Z1207 u32 32),Z5397,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2083,Z6515,Z2083,Z2083⟩,(R u128 Z2924 128)⟩,⟨⟨Z620,(R (R Z4835 u32 32) u96 96),Z620,Z620⟩,⟨(R u28 Z1408 28),Z5572,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2313,Z7106,Z2313,Z2313⟩,Z3359⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3710,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z856 65),(R (R Z5075 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1764 u100 100),(R Z5683 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R (R Z2608 u82 82) u118 118) u122 122)⟩,⟨⟨(R u71 Z332 71),Z4014,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1064,Z5324,Z1064,Z1064⟩,⟨(R Z1973 u118 118),(R Z5810 u63 63),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u62 Z2783 62)⟩,⟨⟨Z514,(R Z4500 u100 100),Z514,Z514⟩,⟨(R u57 Z1242 57),(R Z5429 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R Z6804 u52 52) u82 82),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z651,(R Z4874 u124 124),Z651,Z651⟩,⟨Z1485,(R (R (R Z5593 u32 32) u96 96) u100 100),Z1485,Z1485⟩,⟨(R u62 Z2360 62),Z7378,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3445⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3780,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z941,(R (R (R Z5126 u32 32) u63 63) u96 96),Z941,Z941⟩,⟨(R Z1814 u100 100),(R (R Z5706 u63 63) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2647⟩,⟨⟨(R u71 Z367 71),Z4200,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R Z5346 u32 32) u96 96),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R u71 Z2010 71),(R (R Z5837 u63 63) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2852⟩,⟨⟨Z544,Z4658,Z544,Z544⟩,⟨Z1305,(R (R Z5452 u100 100) u124 124),Z1305,Z1305⟩,⟨Z2233,Z6886,Z2233,Z2233⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4946,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1575 u32 32) u63 63),(R (R Z5612 u32 32) u96 96),(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,⟨Z2432,Z7707,Z2432,Z2432⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z749 71),(R (R Z4988 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1675 1),(R (R Z5635 u32 32) u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2469⟩,⟨⟨Z294,Z3829,Z294,Z294⟩,⟨(R u28 Z975 28),(R (R Z5241 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1898,Z5756,Z1898,Z1898⟩,(R (R Z2713 u100 100) u124 124)⟩,⟨⟨Z452,Z4408,Z452,Z452⟩,⟨(R u71 Z1169 71),Z5379,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2055,(R (R Z5871 u63 63) u124 124),Z2055,Z2055⟩,(R (R Z2900 u52 52) u64 64)⟩,⟨⟨Z583,(R Z4787 u100 100),Z583,Z583⟩,⟨(R Z1388 u92 92),(R Z5528 u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u44 Z2254 44),Z6938,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z807 u96 96),Z5044,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1735,(R Z5655 u100 100),Z1735,Z1735⟩,(R u121 Z2548 121)⟩,⟨⟨(R u71 Z319 71),Z3879,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1023,(R Z5296 u124 124),Z1023,Z1023⟩,⟨Z1928,(R Z5784 u124 124),Z1928,Z1928⟩,Z2758⟩,⟨⟨Z483,(R (R Z4454 u32 32) u96 96),Z483,Z483⟩,⟨Z1220,(R Z5402 u63 63),Z1220,Z1220⟩,⟨(R u121 Z2112 121),Z6716,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2938 57)⟩,⟨⟨Z628,(R Z4840 u100 100),Z628,Z628⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z5579 u124 124),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2332,Z7164,Z2332,Z2332⟩,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3738,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z877,(R (R Z5102 u32 32) u96 96),Z877,Z877⟩,⟨Z1779,(R Z5689 u100 100),Z1779,Z1779⟩,Z2629⟩,⟨⟨(R u7 Z339 7),Z4058,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1073,Z5332,Z1073,Z1073⟩,⟨Z1977,(R (R Z5816 u63 63) u124 124),Z1977,Z1977⟩,(R u62 Z2790 62)⟩,⟨⟨Z519,Z4556,Z519,Z519⟩,⟨(R u121 Z1270 121),(R (R Z5433 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z6816 u52 52),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3018⟩,⟨⟨Z657,(R Z4887 u124 124),Z657,Z657⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R (R Z5597 u32 32) u63 63) u96 96) u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 Z2367 62),(R Z7498 u82 82),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3451⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3787,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z945,(R (R Z5136 u100 100) u124 124),Z945,Z945⟩,⟨Z1819,(R Z5730 u124 124),Z1819,Z1819⟩,Z2652⟩,⟨⟨Z386,Z4254,Z386,Z386⟩,⟨Z1129,(R (R (R Z5350 u32 32) u96 96) u124 124),Z1129,Z1129⟩,⟨(R u71 Z2018 71),(R Z5848 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2862⟩,⟨⟨Z551,Z4674,Z551,Z551⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z5479 u124 124),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨(R Z2237 u108 108),Z6890,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u7 Z713 7),(R Z4950 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1579 u63 63),(R (R (R Z5616 u32 32) u63 63) u96 96),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2439,Z7809,Z2439,Z2439⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3534,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z722 7),Z4973,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1595,(R (R (R Z5623 u32 32) u96 96) u124 124),Z1595,Z1595⟩,⟨Z2446,Z7834,Z2446,Z2446⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3806,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z958,(R Z5170 u124 124),Z958,Z958⟩,⟨(R u44 Z1827 44),Z5739,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2659⟩,⟨⟨(R u65 Z415 65),Z4274,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1141 7),(R Z5357 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2024,Z5857,Z2024,Z2024⟩,Z2868⟩,⟨⟨(R u44 (R u28 Z556 28) 44),Z4710,(R u44 (R u28 Z556 28) 44),(R u44 (R u28 Z556 28) 44)⟩,⟨(R u28 Z1349 28),(R (R Z5508 u63 63) u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u44 Z2243 44),Z6896,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3611,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z771,(R (R Z5001 u63 63) u100 100),Z771,Z771⟩,⟨(R u65 Z1698 65),(R (R (R Z5641 u32 32) u96 96) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2502 u108 108) u110 110)⟩,⟨⟨(R u7 Z304 7),Z3841,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z984 28),(R (R Z5257 u63 63) u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1905,(R Z5767 u63 63),Z1905,Z1905⟩,(R (R Z2718 u100 100) u124 124)⟩,⟨⟨Z469,(R (R Z4430 u32 32) u96 96),Z469,Z469⟩,⟨Z1177,(R Z5388 u124 124),Z1177,Z1177⟩,⟨Z2072,Z6111,Z2072,Z2072⟩,Z2911⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R (R (R Z4826 u32 32) u96 96) u100 100),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1393,(R Z5549 u124 124),Z1393,Z1393⟩,⟨(R u44 Z2259 44),Z7038,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z814 1),(R Z5054 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,(R Z5668 u100 100),Z1756,Z1756⟩,Z2570⟩,⟨⟨(R u71 Z325 71),Z3986,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1050,(R Z5308 u124 124),Z1050,Z1050⟩,⟨Z1949,Z5792,Z1949,Z1949⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z488,(R (R (R Z4464 u32 32) u96 96) u124 124),Z488,Z488⟩,⟨(R Z1230 u96 96),(R Z5410 u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2123 121),(R Z6746 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2955 121)⟩,⟨⟨Z638,(R (R Z4848 u63 63) u100 100),Z638,Z638⟩,⟨Z1461,(R (R Z5586 u63 63) u124 124),Z1461,Z1461⟩,⟨(R (R Z2345 u110 110) u125 125),Z7267,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3424⟩⟩,⟨⟨⟨Z165,Z3756,Z165,Z165⟩,⟨Z887,(R (R Z5117 u32 32) u96 96),Z887,Z887⟩,⟨Z1790,(R (R Z5696 u100 100) u124 124),Z1790,Z1790⟩,(R Z2637 u52 52)⟩,⟨⟨(R u7 Z344 7),(R Z4116 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1078,(R Z5338 u124 124),Z1078,Z1078⟩,⟨(R u7 Z1990 7),Z5825,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2831⟩,⟨⟨Z526,Z4594,Z526,Z526⟩,⟨(R u121 Z1279 121),(R (R Z5438 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2200,Z6851,Z2200,Z2200⟩,(R u57 Z3034 57)⟩,⟨⟨Z679,(R (R Z4908 u32 32) u96 96),Z679,Z679⟩,⟨(R u62 Z1509 62),(R (R Z5605 u32 32) u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2408,(R (R Z7564 u52 52) u82 82),Z2408,Z2408⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3548,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z736 71),(R (R Z4980 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1603 u96 96),(R (R Z5628 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2451⟩,⟨⟨Z287,Z3822,Z287,Z287⟩,⟨Z967,(R (R Z5209 u32 32) u96 96),Z967,Z967⟩,⟨(R u44 Z1836 44),Z5747,(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2663⟩,⟨⟨(R u65 Z424 65),(R Z4306 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1148 7),(R Z5371 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2041,(R (R Z5862 u63 63) u124 124),Z2041,Z2041⟩,Z2874⟩,⟨⟨(R u28 Z563 28),(R Z4724 u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1378,(R (R Z5514 u32 32) u96 96),Z1378,Z1378⟩,⟨(R u44 Z2247 44),Z6909,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3256⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z788,Z5031,Z788,Z788⟩,⟨(R u65 Z1704 65),(R (R (R Z5646 u32 32) u63 63) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2518 57)⟩,⟨⟨(R u7 Z309 7),Z3868,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1006,Z5265,Z1006,Z1006⟩,⟨Z1919,(R Z5772 u124 124),Z1919,Z1919⟩,Z2738⟩,⟨⟨Z476,(R (R Z4438 u32 32) u96 96),Z476,Z476⟩,⟨(R Z1203 u32 32),Z5394,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2079 u100 100),(R (R Z6395 u52 52) u82 82),(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u128 Z2921 128)⟩,⟨⟨Z605,(R (R Z4831 u32 32) u96 96),Z605,Z605⟩,⟨(R u28 Z1402 28),Z5568,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2295,Z7075,Z2295,Z2295⟩,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3691,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z851 65),Z5063,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u100 100),(R Z5676 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2586 u52 52)⟩,⟨⟨(R u71 Z329 71),(R (R Z4000 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1056,(R (R Z5312 u63 63) u124 124),Z1056,Z1056⟩,⟨Z1957,(R Z5800 u124 124),Z1957,Z1957⟩,(R u62 Z2777 62)⟩,⟨⟨Z493,(R Z4474 u100 100),Z493,Z493⟩,⟨(R Z1234 u96 96),(R Z5415 u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u44 Z2151 44),Z6774,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u121 Z2962 121)⟩,⟨⟨Z647,(R Z4866 u124 124),Z647,Z647⟩,⟨Z1471,(R (R (R Z5590 u32 32) u96 96) u100 100),Z1471,Z1471⟩,⟨(R u62 Z2354 62),Z7300,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3430⟩⟩,⟨⟨⟨Z188,Z3775,Z188,Z188⟩,⟨Z935,(R (R Z5123 u32 32) u96 96),Z935,Z935⟩,⟨Z1805,(R (R Z5703 u100 100) u124 124),Z1805,Z1805⟩,Z2644⟩,⟨⟨(R u71 Z364 71),Z4150,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1101,(R (R Z5343 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u7 Z1996 7),(R Z5831 u63 63),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2849 u63 63)⟩,⟨⟨Z540,(R Z4642 u124 124),Z540,Z540⟩,⟨(R u28 Z1290 28),(R (R (R Z5442 u32 32) u63 63) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2228,Z6877,Z2228,Z2228⟩,(R u121 Z3058 121)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4940 u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u62 Z1520 62),(R (R Z5609 u32 32) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2427 u63 63),Z7613,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3585,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z745 71),(R (R Z4985 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),(R (R Z5632 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u44 Z2459 44)⟩,⟨⟨Z291,Z3826,Z291,Z291⟩,⟨Z971,(R (R (R Z5235 u32 32) u96 96) u100 100),Z971,Z971⟩,⟨Z1894,(R (R Z5752 u63 63) u124 124),Z1894,Z1894⟩,Z2696⟩,⟨⟨(R u65 Z431 65),Z4330,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1163 71),Z5376,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2052,(R (R Z5868 u63 63) u124 124),Z2052,Z2052⟩,Z2878⟩,⟨⟨Z573,Z4754,Z573,Z573⟩,⟨Z1385,(R (R Z5518 u32 32) u96 96),Z1385,Z1385⟩,⟨(R u44 Z2251 44),Z6924,(R u44 Z2251 44),(R u44 Z2251 44)⟩,(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z799,(R Z5040 u124 124),Z799,Z799⟩,⟨Z1724,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1724,Z1724⟩,(R u121 Z2542 121)⟩,⟨⟨(R u7 Z316 7),Z3876,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1019 u82 82),(R Z5283 u124 124),(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨Z1923,(R Z5778 u63 63),Z1923,Z1923⟩,Z2744⟩,⟨⟨Z480,(R (R Z4444 u32 32) u96 96),Z480,Z480⟩,⟨(R Z1208 u32 32),Z5399,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2086 57),(R Z6683 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2927 u118 118)⟩,⟨⟨Z621,(R (R (R Z4836 u32 32) u96 96) u124 124),Z621,Z621⟩,⟨(R u28 Z1409 28),Z5574,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2316,Z7147,Z2316,Z2316⟩,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3713,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z859 u82 82),(R Z5086 u124 124),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1765,(R (R Z5685 u100 100) u124 124),Z1765,Z1765⟩,(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,⟨⟨(R u71 Z333 71),Z4021,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1067,(R (R Z5327 u32 32) u96 96),Z1067,Z1067⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5812 u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u62 Z2786 62)⟩,⟨⟨Z515,(R (R Z4508 u100 100) u124 124),Z515,Z515⟩,⟨(R u57 Z1248 57),(R Z5430 u63 63),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6807,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z652,Z4878,Z652,Z652⟩,⟨Z1487,(R (R (R Z5594 u32 32) u96 96) u100 100),Z1487,Z1487⟩,⟨(R u62 Z2362 62),Z7463,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3446⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3783,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z942,(R Z5127 u100 100),Z942,Z942⟩,⟨(R Z1815 u100 100),(R (R (R Z5707 u63 63) u100 100) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2648⟩,⟨⟨(R u71 Z368 71),(R (R Z4204 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5347 u32 32) u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2012 71),(R Z5841 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2853⟩,⟨⟨Z545,Z4662,Z545,Z545⟩,⟨Z1313,(R Z5462 u124 124),Z1313,Z1313⟩,⟨Z2234,(R Z6887 u82 82),Z2234,Z2234⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z705,Z4947,Z705,Z705⟩,⟨(R (R Z1576 u32 32) u63 63),(R (R Z5613 u32 32) u96 96),(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨Z2433,Z7771,Z2433,Z2433⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z751 71),(R (R (R Z4989 u32 32) u96 96) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R (R (R Z5636 u32 32) u96 96) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u44 Z2472 44)⟩,⟨⟨Z295,Z3830,Z295,Z295⟩,⟨Z976,(R (R Z5244 u32 32) u96 96),Z976,Z976⟩,⟨Z1899,Z5757,Z1899,Z1899⟩,(R Z2714 u124 124)⟩,⟨⟨Z453,(R Z4416 u124 124),Z453,Z453⟩,⟨(R u71 Z1171 71),(R Z5380 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2058,(R (R Z5872 u63 63) u124 124),Z2058,Z2058⟩,(R Z2902 u64 64)⟩,⟨⟨(R Z593 u92 92),(R (R Z4800 u32 32) u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1389 u92 92),(R Z5540 u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u44 Z2255 44),Z6939,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z808 u96 96),(R Z5045 u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1743,(R (R Z5661 u100 100) u124 124),Z1743,Z1743⟩,(R u121 Z2550 121)⟩,⟨⟨(R u71 Z320 71),Z3881,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1032,Z5299,Z1032,Z1032⟩,⟨Z1931,(R Z5785 u63 63),Z1931,Z1931⟩,Z2761⟩,⟨⟨Z484,(R (R Z4456 u32 32) u96 96),Z484,Z484⟩,⟨Z1221,Z5404,Z1221,Z1221⟩,⟨(R u121 Z2115 121),Z6725,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2942 57)⟩,⟨⟨Z629,(R Z4842 u100 100),Z629,Z629⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5580 u63 63),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2336,(R Z7212 u82 82),Z2336,Z2336⟩,Z3388⟩⟩,⟨⟨⟨Z141,Z3739,Z141,Z141⟩,⟨Z879,Z5111,Z879,Z879⟩,⟨Z1782,(R (R Z5691 u100 100) u124 124),Z1782,Z1782⟩,Z2632⟩,⟨⟨(R u7 Z340 7),(R (R Z4070 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1074,Z5333,Z1074,Z1074⟩,⟨(R u7 Z1981 7),Z5819,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 Z2792 62)⟩,⟨⟨Z520,Z4562,Z520,Z520⟩,⟨(R u121 Z1271 121),(R (R Z5434 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z6822,Z2189,Z2189⟩,(R u57 Z3020 57)⟩,⟨⟨Z663,(R Z4892 u124 124),Z663,Z663⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5598 u32 32) u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 Z2368 62),(R (R Z7499 u52 52) u82 82),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3456⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3789,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z947,(R (R Z5137 u63 63) u100 100),Z947,Z947⟩,⟨(R u44 Z1820 44),(R Z5731 u63 63),(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2655⟩,⟨⟨Z387,Z4260,Z387,Z387⟩,⟨(R u7 Z1132 7),(R (R (R Z5351 u32 32) u63 63) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),(R Z5850 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2863⟩,⟨⟨(R u28 Z552 28),Z4678,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R Z5486 u124 124),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,⟨(R Z2238 u108 108),Z6892,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u7 Z714 7),(R (R Z4953 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1590,(R (R Z5618 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2440,(R Z7810 u52 52),Z2440,Z2440⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z723 7),Z4975,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1597,(R (R (R Z5624 u32 32) u63 63) u96 96),Z1597,Z1597⟩,⟨Z2448,(R Z7848 u52 52),Z2448,Z2448⟩⟩,⟨⟨Z247,Z3808,Z247,Z247⟩,⟨Z961,(R (R Z5192 u63 63) u124 124),Z961,Z961⟩,⟨(R u44 Z1829 44),Z5740,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2660⟩,⟨⟨(R u65 Z418 65),Z4286,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1143 7),(R Z5359 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,(R Z5858 u124 124),Z2030,Z2030⟩,Z2869⟩,⟨⟨(R u28 Z558 28),(R Z4714 u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1352,(R (R (R Z5509 u32 32) u96 96) u100 100),Z1352,Z1352⟩,⟨(R u44 Z2244 44),Z6898,(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z779 u32 32),(R Z5010 u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1700 65),(R (R (R Z5642 u32 32) u63 63) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2507⟩,⟨⟨(R u7 Z305 7),Z3854,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z987 28),Z5261,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1908,Z5768,Z1908,Z1908⟩,Z2719⟩,⟨⟨Z470,(R (R Z4432 u32 32) u96 96),Z470,Z470⟩,⟨Z1182,Z5391,Z1182,Z1182⟩,⟨Z2076,Z6151,Z2076,Z2076⟩,(R u128 Z2912 128)⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R (R Z4827 u32 32) u96 96),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R u28 Z1396 28),(R Z5550 u63 63),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u44 Z2260 44),Z7060,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z817 1),(R (R Z5056 u63 63) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,(R (R Z5670 u100 100) u124 124),Z1757,Z1757⟩,(R Z2581 u52 52)⟩,⟨⟨(R u71 Z326 71),(R (R Z3997 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1051,(R Z5309 u63 63),Z1051,Z1051⟩,⟨Z1950,(R Z5794 u124 124),Z1950,Z1950⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z490,(R (R (R Z4466 u32 32) u63 63) u96 96),Z490,Z490⟩,⟨Z1231,Z5412,Z1231,Z1231⟩,⟨(R u121 Z2125 121),Z6749,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2956 121)⟩,⟨⟨Z641,(R Z4857 u124 124),Z641,Z641⟩,⟨Z1464,(R (R (R Z5587 u32 32) u96 96) u100 100),Z1464,Z1464⟩,⟨(R (R Z2346 u110 110) u125 125),Z7278,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3425⟩⟩,⟨⟨⟨Z166,Z3757,Z166,Z166⟩,⟨Z917,(R (R Z5118 u32 32) u96 96),Z917,Z917⟩,⟨Z1791,(R (R Z5700 u100 100) u124 124),Z1791,Z1791⟩,Z2640⟩,⟨⟨(R u71 Z361 71),(R (R Z4138 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1081,(R (R (R Z5340 u32 32) u96 96) u100 100),Z1081,Z1081⟩,⟨(R u7 Z1992 7),(R Z5826 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2832⟩,⟨⟨Z529,Z4596,Z529,Z529⟩,⟨(R u121 Z1280 121),(R (R Z5439 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2206,(R Z6861 u52 52),Z2206,Z2206⟩,(R u121 Z3055 121)⟩,⟨⟨Z680,(R (R Z4924 u32 32) u96 96),Z680,Z680⟩,⟨(R u62 Z1510 62),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2423,(R Z7586 u52 52),Z2423,Z2423⟩,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3550,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z739 71),(R (R Z4981 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1604 u96 96),(R (R Z5629 u32 32) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2452⟩,⟨⟨Z288,Z3823,Z288,Z288⟩,⟨Z968,(R Z5220 u124 124),Z968,Z968⟩,⟨Z1871,(R Z5748 u124 124),Z1871,Z1871⟩,Z2664⟩,⟨⟨(R u65 Z427 65),(R Z4308 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1149 7),Z5373,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2042,(R Z5864 u124 124),Z2042,Z2042⟩,Z2875⟩,⟨⟨(R u44 Z564 44),(R Z4726 u63 63),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1379,(R (R Z5515 u32 32) u96 96),Z1379,Z1379⟩,⟨(R u44 Z2248 44),Z6911,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z791,(R Z5034 u124 124),Z791,Z791⟩,⟨Z1706,(R (R Z5647 u32 32) u96 96),Z1706,Z1706⟩,(R u121 Z2535 121)⟩,⟨⟨(R u7 Z312 7),Z3873,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1015,(R Z5266 u124 124),Z1015,Z1015⟩,⟨Z1920,(R Z5773 u63 63),Z1920,Z1920⟩,Z2740⟩,⟨⟨Z477,(R (R Z4440 u32 32) u96 96),Z477,Z477⟩,⟨Z1205,(R Z5395 u124 124),Z1205,Z1205⟩,⟨(R Z2081 u100 100),Z6405,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u128 Z2922 128)⟩,⟨⟨Z609,(R (R Z4832 u32 32) u96 96),Z609,Z609⟩,⟨(R u28 Z1403 28),(R Z5570 u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2304,Z7077,Z2304,Z2304⟩,Z3355⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3696,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z853 65),Z5064,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1761 u100 100),(R (R Z5678 u100 100) u124 124),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2589⟩,⟨⟨(R u71 Z330 71),(R Z4002 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1058,(R (R Z5314 u32 32) u96 96),Z1058,Z1058⟩,⟨Z1963,(R Z5806 u63 63),Z1963,Z1963⟩,(R u62 Z2780 62)⟩,⟨⟨Z499,(R Z4478 u100 100),Z499,Z499⟩,⟨Z1235,(R (R Z5417 u63 63) u124 124),Z1235,Z1235⟩,⟨Z2161,(R Z6793 u82 82),Z2161,Z2161⟩,(R u121 Z2963 121)⟩,⟨⟨Z649,(R Z4867 u63 63),Z649,Z649⟩,⟨Z1472,(R (R (R Z5591 u32 32) u96 96) u100 100),Z1472,Z1472⟩,⟨(R u62 Z2356 62),(R Z7317 u82 82),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3441⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3776,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z938,(R (R Z5124 u32 32) u96 96),Z938,Z938⟩,⟨Z1808,(R (R Z5704 u63 63) u100 100),Z1808,Z1808⟩,Z2645⟩,⟨⟨(R u71 Z365 71),(R Z4187 u63 63),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1105,(R (R Z5344 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R Z5833 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2850 u63 63)⟩,⟨⟨Z541,(R Z4644 u124 124),Z541,Z541⟩,⟨(R u28 Z1299 28),(R Z5444 u100 100),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2230,Z6884,Z2230,Z2230⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4942,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1553,(R (R Z5610 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2428,(R Z7665 u52 52),Z2428,Z2428⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3586,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z746 71),(R (R Z4986 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),(R (R Z5633 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u44 Z2461 44)⟩,⟨⟨Z292,Z3827,Z292,Z292⟩,⟨(R u28 Z972 28),(R (R Z5237 u32 32) u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1895,Z5754,Z1895,Z1895⟩,Z2699⟩,⟨⟨Z436,Z4354,Z436,Z436⟩,⟨(R u71 Z1165 71),Z5377,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2053,(R Z5869 u124 124),Z2053,Z2053⟩,Z2888⟩,⟨⟨Z574,(R (R Z4755 u32 32) u96 96),Z574,Z574⟩,⟨Z1386,(R (R (R Z5519 u32 32) u96 96) u124 124),Z1386,Z1386⟩,⟨(R u44 Z2252 44),Z6925,(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨Z802,(R Z5041 u63 63),Z802,Z802⟩,⟨Z1726,(R (R (R Z5651 u32 32) u63 63) u96 96),Z1726,Z1726⟩,(R u121 Z2544 121)⟩,⟨⟨(R u7 Z317 7),Z3877,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z5290 u124 124),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z1924,(R Z5781 u124 124),Z1924,Z1924⟩,Z2745⟩,⟨⟨Z481,(R (R Z4446 u32 32) u96 96),Z481,Z481⟩,⟨Z1209,Z5400,Z1209,Z1209⟩,⟨(R u57 Z2089 57),Z6713,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2935 57)⟩,⟨⟨Z625,(R (R (R Z4837 u32 32) u63 63) u96 96),Z625,Z625⟩,⟨(R u28 Z1410 28),(R Z5575 u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2318,(R Z7156 u52 52),Z2318,Z2318⟩,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3733,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z869,(R (R Z5089 u32 32) u96 96),Z869,Z869⟩,⟨Z1771,(R (R Z5686 u63 63) u100 100),Z1771,Z1771⟩,(R (R (R Z2612 u82 82) u118 118) u122 122)⟩,⟨⟨Z334,Z4022,Z334,Z334⟩,⟨Z1070,(R Z5328 u100 100),Z1070,Z1070⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5814 u124 124),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u62 Z2787 62)⟩,⟨⟨Z517,(R Z4548 u124 124),Z517,Z517⟩,⟨(R u121 Z1265 121),(R (R (R Z5431 u32 32) u96 96) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6811,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z653,(R Z4881 u124 124),Z653,Z653⟩,⟨Z1490,(R (R (R Z5595 u32 32) u96 96) u100 100),Z1490,Z1490⟩,⟨(R u62 Z2364 62),Z7465,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3447⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3784,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,(R Z5131 u100 100),Z943,Z943⟩,⟨(R Z1816 u100 100),(R Z5715 u124 124),(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2649⟩,⟨⟨(R u71 Z369 71),Z4220,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R Z5348 u32 32) u96 96),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R u71 Z2013 71),(R Z5842 u63 63),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2854⟩,⟨⟨Z546,(R Z4668 u124 124),Z546,Z546⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),Z5466,(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2235,Z6888,Z2235,Z2235⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z707 7),Z4948,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1577 u32 32) u63 63),(R (R Z5614 u32 32) u96 96),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2434,Z7777,Z2434,Z2434⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3606,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z754,(R (R (R Z4990 u32 32) u63 63) u96 96),Z754,Z754⟩,⟨(R u65 Z1692 65),(R (R (R Z5637 u32 32) u63 63) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2478 u64 64)⟩,⟨⟨Z296,Z3833,Z296,Z296⟩,⟨(R u28 Z978 28),(R (R (R Z5245 u32 32) u96 96) u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1900,Z5758,Z1900,Z1900⟩,(R Z2715 u100 100)⟩,⟨⟨Z456,(R (R (R Z4422 u32 32) u96 96) u100 100),Z456,Z456⟩,⟨(R u71 Z1172 71),(R Z5381 u63 63),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2059,Z6029,Z2059,Z2059⟩,(R (R Z2904 u52 52) u64 64)⟩,⟨⟨(R Z594 u108 108),(R Z4801 u100 100),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1390 u92 92),Z5542,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u44 Z2256 44),Z6976,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z809 u96 96),(R Z5046 u63 63),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1744,(R Z5663 u100 100),Z1744,Z1744⟩,(R u121 Z2551 121)⟩,⟨⟨(R u71 Z321 71),(R Z3927 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1044,(R Z5301 u124 124),Z1044,Z1044⟩,⟨Z1937,(R Z5786 u124 124),Z1937,Z1937⟩,Z2764⟩,⟨⟨Z485,(R (R (R Z4461 u32 32) u96 96) u124 124),Z485,Z485⟩,⟨Z1224,Z5405,Z1224,Z1224⟩,⟨(R u121 Z2117 121),Z6731,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2945 57)⟩,⟨⟨Z631,(R Z4843 u100 100),Z631,Z631⟩,⟨Z1447,(R Z5582 u124 124),Z1447,Z1447⟩,⟨Z2339,Z7222,Z2339,Z2339⟩,Z3390⟩⟩,⟨⟨⟨Z162,Z3741,Z162,Z162⟩,⟨Z881,(R Z5113 u124 124),Z881,Z881⟩,⟨Z1787,(R (R Z5692 u63 63) u100 100),Z1787,Z1787⟩,Z2633⟩,⟨⟨(R u7 Z341 7),(R (R Z4072 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1075,Z5334,Z1075,Z1075⟩,⟨(R u7 Z1984 7),(R Z5821 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2825⟩,⟨⟨Z522,Z4564,Z522,Z522⟩,⟨(R u121 Z1274 121),(R (R Z5435 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 Z2194 44),Z6824,(R u44 Z2194 44),(R u44 Z2194 44)⟩,(R u57 Z3021 57)⟩,⟨⟨Z675,(R Z4896 u124 124),Z675,Z675⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5600 u32 32) u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2401,(R (R Z7520 u52 52) u82 82),Z2401,Z2401⟩,Z3458⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3801,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z948,(R Z5146 u124 124),Z948,Z948⟩,⟨Z1822,Z5734,Z1822,Z1822⟩,Z2656⟩,⟨⟨(R u1 Z389 1),(R (R Z4262 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),(R Z5353 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),(R (R Z5852 u63 63) u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2864⟩,⟨⟨(R u44 Z553 44),Z4682,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1341,(R Z5492 u124 124),Z1341,Z1341⟩,⟨(R Z2239 u108 108),Z6893,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u128 Z3243 128)⟩,⟨⟨(R u7 Z716 7),(R (R Z4966 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1591,(R (R Z5619 u32 32) u96 96),Z1591,Z1591⟩,⟨Z2441,(R Z7825 u52 52),Z2441,Z2441⟩,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z725 7),(R Z4977 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1598,(R (R Z5625 u32 32) u96 96),Z1598,Z1598⟩,Z2449⟩,⟨⟨Z267,Z3818,Z267,Z267⟩,⟨Z964,(R (R Z5195 u32 32) u96 96),Z964,Z964⟩,⟨Z1831,(R Z5741 u124 124),Z1831,Z1831⟩,Z2661⟩,⟨⟨(R u65 Z421 65),Z4290,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1145 7),(R (R Z5361 u100 100) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2035,(R Z5860 u124 124),Z2035,Z2035⟩,Z2872⟩,⟨⟨(R u28 Z560 28),(R Z4716 u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1358,(R (R Z5511 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u44 Z2245 44),(R Z6899 u52 52),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3254⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z783 u32 32),(R Z5019 u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1701 65),(R (R Z5643 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2509 57)⟩,⟨⟨(R u7 Z306 7),Z3861,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1002,Z5262,Z1002,Z1002⟩,⟨Z1911,Z5770,Z1911,Z1911⟩,Z2729⟩,⟨⟨Z472,(R (R Z4434 u32 32) u96 96),Z472,Z472⟩,⟨Z1195,Z5392,Z1195,Z1195⟩,⟨(R Z2077 u100 100),Z6159,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u128 Z2913 128)⟩,⟨⟨Z599,(R (R Z4828 u32 32) u96 96),Z599,Z599⟩,⟨(R u28 Z1397 28),(R Z5564 u124 124),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u44 Z2261 44),Z7061,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z823 1),(R (R Z5060 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,(R (R Z5671 u63 63) u100 100),Z1758,Z1758⟩,(R Z2582 u52 52)⟩,⟨⟨(R u71 Z327 71),(R (R Z3998 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1053,(R Z5310 u124 124),Z1053,Z1053⟩,⟨Z1951,(R Z5795 u63 63),Z1951,Z1951⟩,(R Z2771 u125 125)⟩,⟨⟨Z491,(R (R (R Z4468 u32 32) u63 63) u96 96),Z491,Z491⟩,⟨(R Z1232 u96 96),(R Z5413 u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2126 121),Z6764,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2957 121)⟩,⟨⟨Z644,Z4859,Z644,Z644⟩,⟨Z1469,(R (R (R Z5588 u32 32) u96 96) u100 100),Z1469,Z1469⟩,⟨(R Z2347 u125 125),(R Z7292 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3427⟩⟩,⟨⟨⟨Z181,Z3759,Z181,Z181⟩,⟨Z924,(R (R Z5120 u32 32) u96 96),Z924,Z924⟩,⟨Z1802,(R (R Z5701 u63 63) u100 100),Z1802,Z1802⟩,Z2642⟩,⟨⟨(R u71 Z362 71),(R (R Z4139 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1087,(R (R Z5341 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u7 Z1993 7),(R Z5827 u63 63),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2838⟩,⟨⟨Z535,(R Z4616 u124 124),Z535,Z535⟩,⟨Z1282,(R (R Z5440 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2207,(R Z6867 u52 52),Z2207,Z2207⟩,(R u121 Z3056 121)⟩,⟨⟨Z683,(R Z4935 u124 124),Z683,Z683⟩,⟨(R u62 Z1518 62),(R (R (R Z5607 u32 32) u63 63) u96 96),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2425 u63 63),Z7600,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z740 71),(R (R Z4983 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1605,(R (R (R Z5630 u32 32) u96 96) u124 124),Z1605,Z1605⟩,Z2453⟩,⟨⟨Z289,Z3824,Z289,Z289⟩,⟨Z969,(R (R Z5222 u32 32) u96 96),Z969,Z969⟩,⟨Z1879,(R Z5749 u63 63),Z1879,Z1879⟩,Z2665⟩,⟨⟨(R u65 Z428 65),(R (R Z4318 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1158 71),Z5374,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2044,(R Z5866 u124 124),Z2044,Z2044⟩,Z2876⟩,⟨⟨(R u44 (R u28 Z565 28) 44),(R (R Z4732 u63 63) u124 124),(R u44 (R u28 Z565 28) 44),(R u44 (R u28 Z565 28) 44)⟩,⟨Z1381,(R (R Z5516 u32 32) u96 96),Z1381,Z1381⟩,⟨(R u44 Z2249 44),Z6912,(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z795,Z5036,Z795,Z795⟩,⟨Z1712,(R (R (R Z5648 u32 32) u96 96) u124 124),Z1712,Z1712⟩,(R u121 Z2538 121)⟩,⟨⟨(R u7 Z314 7),Z3874,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1017 u82 82) u92 92),(R Z5267 u63 63),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨Z1921,Z5776,Z1921,Z1921⟩,Z2741⟩,⟨⟨Z478,(R (R Z4441 u32 32) u96 96),Z478,Z478⟩,⟨(R Z1206 u32 32),(R Z5396 u63 63),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2082 u100 100),Z6513,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z2923⟩,⟨⟨Z615,(R (R Z4833 u32 32) u96 96),Z615,Z615⟩,⟨(R u28 Z1404 28),(R Z5571 u63 63),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2310,Z7079,Z2310,Z2310⟩,Z3357⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3707,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z854 65),(R Z5071 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u100 100),(R Z5682 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2607 u118 118) u122 122)⟩,⟨⟨(R u71 Z331 71),Z4010,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1060,(R Z5315 u100 100),Z1060,Z1060⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5809 u124 124),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u62 Z2781 62)⟩,⟨⟨Z503,(R Z4486 u100 100),Z503,Z503⟩,⟨(R u57 Z1239 57),(R (R Z5418 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2171,(R Z6795 u82 82),Z2171,Z2171⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z650,Z4869,Z650,Z650⟩,⟨Z1484,(R (R (R Z5592 u32 32) u96 96) u100 100),Z1484,Z1484⟩,⟨(R u62 Z2358 62),(R Z7375 u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3443⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3778,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z940,(R (R (R Z5125 u32 32) u96 96) u124 124),Z940,Z940⟩,⟨(R Z1813 u100 100),(R (R Z5705 u100 100) u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2646⟩,⟨⟨(R u71 Z366 71),Z4192,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z5345 u32 32) u96 96),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u71 Z2007 71),(R Z5834 u63 63),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z2851 u63 63)⟩,⟨⟨Z543,(R Z4645 u63 63),Z543,Z543⟩,⟨(R u28 Z1302 28),(R Z5447 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2232,Z6885,Z2232,Z2232⟩,(R u121 Z3060 121)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4945,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1574 u32 32),(R (R Z5611 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2429,Z7668,Z2429,Z2429⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z748 71),(R (R Z4987 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R (R Z5634 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2463⟩,⟨⟨Z293,Z3828,Z293,Z293⟩,⟨Z973,(R (R Z5240 u32 32) u96 96),Z973,Z973⟩,⟨Z1897,Z5755,Z1897,Z1897⟩,Z2705⟩,⟨⟨Z440,(R (R Z4372 u32 32) u96 96),Z440,Z440⟩,⟨(R u71 Z1167 71),Z5378,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2054,(R Z5870 u63 63),Z2054,Z2054⟩,(R (R Z2899 u52 52) u64 64)⟩,⟨⟨Z577,(R (R Z4786 u32 32) u96 96),Z577,Z577⟩,⟨Z1387,(R (R (R Z5520 u32 32) u63 63) u96 96),Z1387,Z1387⟩,⟨(R u44 Z2253 44),Z6926,(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z805 u96 96),Z5042,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1729,(R (R (R (R Z5652 u32 32) u63 63) u96 96) u124 124),Z1729,Z1729⟩,(R u121 Z2547 121)⟩,⟨⟨(R u71 Z318 71),Z3878,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1022 u82 82) u92 92),Z5294,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨Z1925,(R Z5782 u63 63),Z1925,Z1925⟩,Z2757⟩,⟨⟨Z482,(R (R Z4448 u32 32) u96 96),Z482,Z482⟩,⟨Z1212,(R Z5401 u124 124),Z1212,Z1212⟩,⟨(R u57 Z2095 57),Z6715,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2936 57)⟩,⟨⟨Z626,(R Z4839 u100 100),Z626,Z626⟩,⟨(R u28 Z1414 28),(R Z5576 u63 63),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2320,Z7158,Z2320,Z2320⟩,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3737,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z875,(R Z5090 u100 100),Z875,Z875⟩,⟨Z1773,(R Z5687 u100 100),Z1773,Z1773⟩,Z2613⟩,⟨⟨(R u7 Z335 7),Z4023,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1072,Z5330,Z1072,Z1072⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5815 u63 63),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u62 Z2789 62)⟩,⟨⟨Z518,Z4554,Z518,Z518⟩,⟨(R u121 Z1268 121),(R (R Z5432 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6813,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z654,Z4883,Z654,Z654⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R (R Z5596 u32 32) u96 96) u100 100) u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 Z2365 62),(R Z7490 u82 82),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3449⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3786,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z944,(R Z5134 u100 100),Z944,Z944⟩,⟨Z1817,(R Z5723 u124 124),Z1817,Z1817⟩,Z2651⟩,⟨⟨(R u71 Z370 71),(R Z4248 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R Z5349 u32 32) u96 96),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R u71 Z2016 71),(R Z5845 u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2855⟩,⟨⟨(R u28 Z549 28),(R Z4670 u63 63),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5472 u63 63),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R Z2236 u108 108),Z6889,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u7 Z710 7),Z4949,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R (R Z5615 u32 32) u96 96) u124 124),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2438,(R Z7801 u52 52),Z2438,Z2438⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3609,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z758,(R Z4996 u100 100),Z758,Z758⟩,⟨(R u65 Z1694 65),(R (R Z5639 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2489⟩,⟨⟨Z298,Z3837,Z298,Z298⟩,⟨(R u28 Z981 28),(R (R (R Z5246 u32 32) u63 63) u96 96),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1902,(R Z5759 u124 124),Z1902,Z1902⟩,(R (R Z2716 u100 100) u124 124)⟩,⟨⟨Z459,(R (R (R Z4424 u32 32) u96 96) u100 100),Z459,Z459⟩,⟨(R u71 Z1174 71),Z5383,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2070,Z6031,Z2070,Z2070⟩,(R u128 Z2909 128)⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4806,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R Z1391 u92 92),Z5544,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u44 Z2257 44),Z6987,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3671,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z810 u96 96),(R Z5052 u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1746,(R Z5665 u100 100),Z1746,Z1746⟩,Z2556⟩,⟨⟨(R u71 Z322 71),Z3974,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1046,(R Z5305 u124 124),Z1046,Z1046⟩,⟨Z1945,(R Z5787 u63 63),Z1945,Z1945⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z486,(R (R (R Z4462 u32 32) u96 96) u124 124),Z486,Z486⟩,⟨Z1227,(R Z5406 u124 124),Z1227,Z1227⟩,⟨(R u121 Z2119 121),Z6732,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2946 57)⟩,⟨⟨Z632,(R Z4845 u100 100),Z632,Z632⟩,⟨Z1455,(R Z5583 u63 63),Z1455,Z1455⟩,⟨(R (R Z2342 u110 110) u125 125),Z7260,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3410⟩⟩,⟨⟨⟨Z163,Z3750,Z163,Z163⟩,⟨Z882,(R (R (R Z5115 u32 32) u96 96) u100 100),Z882,Z882⟩,⟨Z1788,(R Z5694 u100 100),Z1788,Z1788⟩,(R Z2634 u52 52)⟩,⟨⟨(R u7 Z342 7),Z4082,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1076,Z5336,Z1076,Z1076⟩,⟨(R u7 Z1986 7),(R Z5822 u63 63),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2826⟩,⟨⟨Z523,(R Z4584 u124 124),Z523,Z523⟩,⟨(R u121 Z1276 121),(R (R Z5436 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2196 44),(R Z6837 u52 52),(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R u57 Z3032 57)⟩,⟨⟨Z676,(R Z4899 u124 124),Z676,Z676⟩,⟨(R Z1499 u125 125),(R (R Z5601 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2402,(R Z7541 u82 82),Z2402,Z2402⟩,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3803,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z950,(R Z5155 u124 124),Z950,Z950⟩,⟨(R u44 Z1823 44),(R Z5736 u124 124),(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2657⟩,⟨⟨(R u1 Z398 1),(R (R Z4264 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1137 7),(R Z5354 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),(R Z5855 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2865⟩,⟨⟨(R u28 Z554 28),(R Z4688 u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1346 28),(R Z5504 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2240 u108 108),Z6894,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u7 Z719 7),Z4969,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1592,(R (R Z5621 u32 32) u96 96),Z1592,Z1592⟩,⟨Z2443,Z7826,Z2443,Z2443⟩,Z3524⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35077 ok35077)
