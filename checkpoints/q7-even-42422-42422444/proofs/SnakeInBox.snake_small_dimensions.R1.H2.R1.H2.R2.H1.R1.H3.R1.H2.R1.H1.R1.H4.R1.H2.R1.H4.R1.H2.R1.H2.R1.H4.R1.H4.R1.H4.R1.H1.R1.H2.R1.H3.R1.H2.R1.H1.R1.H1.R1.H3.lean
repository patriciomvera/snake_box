import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s42537 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16577650871) (lf 7453205266386399789082) (lf 90117)) (node (lf 18143888236565) (lf 117656804573224) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120508441) (lf 112158642372648) (lf 8120508441) (lf 8120508441)) (node (lf 12691900407449987481624) (lf 666609718516678668) (lf 12691900407449987481624) (lf 12691900407449987481624))) (node (node (lf 106507) (lf 3326223) (lf 7674755349754201849888) (lf 106507)) (node (lf 725166411895472272) (lf 1106046) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 15369674949) (lf 819754096684089396) (lf 15369674949) (lf 15369674949)) (node (lf 123160269340878) (lf 6494019600652427411464) (lf 123160269340878) (lf 123160269340878))) (node (node (lf 10805715085) (lf 3195205) (lf 8191327243009885143088) (lf 10805715085)) (node (lf 2751766537) (lf 8265096191712208519192) (lf 2751766537) (lf 2751766537)) (node (lf 112713566560397) (lf 16643981370) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911047) (lf 7969732107153134878732) (lf 16040911047) (lf 16040911047))) (node (node (lf 84023517546408279848181766) (lf 3408241) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11216124826914795126800) (lf 954848891365916700) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1744981) (lf 8486511192379956658252) (lf 1744981) (lf 1744981)) (node (lf 16040911055) (lf 5903651740395191353366) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1204359) (lf 761917) (lf 8781415875692177211418) (lf 1204359)) (node (lf 121506840682645) (lf 94566456066059) (lf 121506840682645) (lf 121506840682645)) (node (lf 4094009373) (lf 123153758814248) (lf 4094009373) (lf 4094009373)) (node (lf 136903762026649) (lf 972881980969123902) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 112710479126669) (lf 3178785) (lf 7231916400593078714404) (lf 112710479126669)) (node (lf 15235080355) (lf 131948912263179) (lf 15235080355) (lf 15235080355)) (node (lf 13893165251) (lf 7822338320538517733428) (lf 13893165251) (lf 13893165251)) (node (lf 12986944728738600517664) (lf 8191291192222633558024) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 82814444134824463330082835) (lf 3211601) (lf 7969930296323065118788) (lf 82814444134824463330082835)) (node (lf 26941055082509) (lf 810733698323644444) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 126457528238156) (lf 6375989319) (lf 6375989319)) (node (lf 16712081639) (lf 7305766414088694906892) (lf 16712081639) (lf 16712081639))) (node (node (lf 18143619768341) (lf 3219847) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282405043) (lf 1116978477951549468) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406036) (lf 1008922871206723668) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175177905) (lf 6493992586751244533782) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 4630618117) (lf 14093884496544365527102) (lf 8191246166121964421146) (lf 4630618117)) (node (lf 4228112411) (lf 1116992772475125814) (lf 4228112411) (lf 4228112411)) (node (lf 12819218590) (lf 94564040261676) (lf 12819218590) (lf 12819218590)) (node (lf 6241869901) (lf 5682263782215928414216) (lf 6241869901) (lf 6241869901))) (node (node (lf 647179) (lf 3244331) (lf 7969885243834116915238) (lf 647179)) (node (lf 125906229436549) (lf 1008889885857480728) (lf 125906229436549) (lf 125906229436549)) (node (lf 14564253833) (lf 98964502954036) (lf 14564253833) (lf 14564253833)) (node (lf 6913040483) (lf 8781316788803793485836) (lf 6913040483) (lf 6913040483))) (node (node (lf 46732801187861) (lf 3342681) (lf 8191327257303536304202) (lf 46732801187861)) (node (lf 103915460010125) (lf 810733700873879580) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192781) (lf 131955757547606) (lf 62128917192781) (lf 62128917192781)) (node (lf 130857723052202) (lf 8781623033578455236620) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 5972959257) (lf 1138695) (lf 5972959257) (lf 5972959257)) (node (lf 1098981675319574676) (lf 1116991671687872552) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 119311441748119) (lf 1117010363385856086) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007267) (lf 7305703369191469744150) (lf 2007267) (lf 2007267)))) (node (node (node (lf 319495) (lf 3211529) (lf 7305703374689027883040) (lf 319495)) (node (lf 18144022470681) (lf 15033171979) (lf 18144022470681) (lf 18144022470681)) (node (lf 15235375299) (lf 918828890439909420) (lf 15235375299) (lf 15235375299)) (node (lf 53332690034775) (lf 7969687068957837836296) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1433759) (lf 3522869) (lf 7969930282029413957674) (lf 1433759)) (node (lf 127005338427555) (lf 112160387203096) (lf 127005338427555) (lf 127005338427555)) (node (lf 12175256455500754599946) (lf 12214845494) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 107598678076771388835266596) (lf 7305604284502109274124) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 117108525670533) (lf 3375461) (lf 117108525670533) (lf 117108525670533)) (node (lf 7449468967) (lf 123155772080156) (lf 7449468967) (lf 7449468967)) (node (lf 15101206673) (lf 136354743648356) (lf 15101206673) (lf 15101206673)) (node (lf 15906676941) (lf 7969714097152671875092) (lf 15906676941) (lf 15906676941))) (node (node (lf 1269787) (lf 83571339624459) (lf 1269787) (lf 1269787)) (node (lf 135801968320663) (lf 14227767336) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 123153758814298) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007221) (lf 7969885235038023893014) (lf 2007221) (lf 2007221))))) (node (node (node (node (lf 155659) (lf 17249018103) (lf 8781370839695903424538) (lf 155659)) (node (lf 18143888187405) (lf 126452897726504) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064422427) (lf 1080980466318344232) (lf 33539064422427) (lf 33539064422427)) (node (lf 119311441764505) (lf 720652914447876108) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 1155211) (lf 3162391) (lf 8191291205416773091360) (lf 1155211)) (node (lf 1008894837821472912) (lf 1026932874555457612) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 117111747289221) (lf 1026919677798334516) (lf 117111747289221) (lf 117111747289221)) (node (lf 1008928926440472734) (lf 7969786148149640167432) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 11879456905) (lf 3260743) (lf 7969885257028256448574) (lf 11879456905)) (node (lf 10994466657705893576714) (lf 963853889181499416) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707800064226900869260) (lf 1117010363385823290) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15503777959) (lf 8191102043237306908684) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615985504407) (lf 3359091) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318457409680) (lf 963856090620674076) (lf 97318457409680) (lf 97318457409680)) (node (lf 51133264076821) (lf 8855464088253328293964) (lf 51133264076821) (lf 51133264076821)) (node (lf 62129856946257) (lf 8781343815899115896854) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1597579) (lf 2105565) (lf 7969786158045244817434) (lf 1597579)) (node (lf 6936696433977169445004) (lf 954862086109429812) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 103915929829532) (lf 1117019159478976552) (lf 103915929829532) (lf 103915929829532)) (node (lf 16711884953) (lf 999913474338046032) (lf 16711884953) (lf 16711884953))) (node (node (lf 112711552966797) (lf 3326241) (lf 8191147092427720228900) (lf 112711552966797)) (node (lf 29140078370853) (lf 123153758814219) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503843527) (lf 7896161325630509187124) (lf 15503843527) (lf 15503843527)) (node (lf 123710025179297) (lf 5903624713299868942348) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 14161191059) (lf 3342673) (lf 8781623064364780814404) (lf 14161191059)) (node (lf 90673421238059478307602444) (lf 85767947091996) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448519) (lf 117661971955796) (lf 14027448519) (lf 14027448519)) (node (lf 1974501) (lf 7453367388276404027404) (lf 1974501) (lf 1974501))) (node (node (lf 18143619768329) (lf 3441021) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282388627) (lf 94564040146984) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 116556688998484) (lf 1761367) (lf 1761367)) (node (lf 9445818464107209818288) (lf 7231871356900223533078) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 9463472261) (lf 141303889133792) (lf 7969930273233320935450) (lf 9463472261)) (node (lf 6375858207) (lf 13690830859) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 117659287601196) (lf 4765294659) (lf 4765294659)) (node (lf 6510321693) (lf 5682272789415183171592) (lf 6510321693) (lf 6510321693))) (node (node (lf 81605370723245044590002182) (lf 3440941) (lf 8781650069469870669862) (lf 81605370723245044590002182)) (node (lf 1026919682161262724) (lf 7822194189957278826520) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14027366537) (lf 8855464075059188760628) (lf 14027366537) (lf 14027366537)) (node (lf 15369789603) (lf 6493929530858903093260) (lf 15369789603) (lf 15369789603))) (node (node (lf 99516071190675) (lf 3473755) (lf 8781650096957661364312) (lf 99516071190675)) (node (lf 8707709976289488486540) (lf 100066027552796) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396716473473078771728) (lf 15301640282) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584194661) (lf 7010438369321756573716) (lf 7584194661) (lf 7584194661))) (node (node (lf 119307280507029) (lf 810731504870522904) (lf 119307280507029) (lf 119307280507029)) (node (lf 1499191) (lf 954863182198259752) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 8855446079352376918102) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023603) (lf 7231979443291280621590) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1368199) (lf 3326217) (lf 7305766425083811184672) (lf 1368199)) (node (lf 53328528777233) (lf 15301959780) (lf 53328528777233) (lf 53328528777233)) (node (lf 55531042086981) (lf 1116987273641672748) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825498701911) (lf 7969714090555602108424) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1187857) (lf 3277113) (lf 7305766433879904206896) (lf 1187857)) (node (lf 1035923583015338118) (lf 123155503644696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 1008906378532306998) (lf 1679437) (lf 1679437)) (node (lf 15369543845) (lf 8191048000041778364428) (lf 15369543845) (lf 15369543845))) (node (node (lf 7822122132367603810436) (lf 3506533) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819243183) (lf 136349911810076) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 15436071014) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574823) (lf 7969759133148945661972) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 50029859659795) (lf 10469212171) (lf 50029859659795) (lf 50029859659795)) (node (lf 1107986125593821334) (lf 15301640232) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287348821) (lf 131949851967578) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147479) (lf 7969903249436533407766) (lf 8121147479) (lf 8121147479))))) (node (node (node (node (lf 548883) (lf 1040507) (lf 7010510430214329516058) (lf 548883)) (node (lf 85837127663781805736230924) (lf 9060728872) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 94905178124558541550665754) (lf 1026938369496236072) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885015) (lf 999876090942701580) (lf 16711885015) (lf 16711885015))) (node (node (lf 1155085) (lf 3293463) (lf 6494001601647080685604) (lf 1155085)) (node (lf 2885984291) (lf 117653784674315) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 117659824472116) (lf 1630279) (lf 1630279)) (node (lf 53332690018385) (lf 7969849198544423469064) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 14027202705) (lf 3195211) (lf 7969930293024530235454) (lf 14027202705)) (node (lf 11745468587) (lf 963853891597418520) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 1117015860944044090) (lf 1695823) (lf 1695823)) (node (lf 135805726941383) (lf 7453250294686092181516) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 118209782145171) (lf 3252619) (lf 118209782145171) (lf 118209782145171)) (node (lf 131953275027600) (lf 85770363420700) (lf 131953275027600) (lf 131953275027600)) (node (lf 102762974726248130400632852) (lf 9150666036628746534988) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792662171696) (lf 7010483406417541988374) (lf 1657386792662171696) (lf 1657386792662171696)))) (node (node (node (lf 7158066364012550996100) (lf 1941725) (lf 8191210137324945391642) (lf 7158066364012550996100)) (node (lf 8117414155484147122316) (lf 12214255623) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 69823216705567) (lf 7527082324569524437036) (lf 69823216705567) (lf 69823216705567)) (node (lf 104576584825608357357961290) (lf 6051162634893771505672) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 7527046286980976582794) (lf 3162407) (lf 7010555472807673069606) (lf 7527046286980976582794)) (node (lf 88253503491431971867082756) (lf 702645108646051864) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027382981) (lf 9150539922645040398388) (lf 14027382981) (lf 14027382981)) (node (lf 141302345441441) (lf 6493920523659648335884) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 12013756563) (lf 3473749) (lf 7969930297422576746566) (lf 12013756563)) (node (lf 103915460059301) (lf 85770363011100) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972619) (lf 126458065109076) (lf 14966972619) (lf 14966972619)) (node (lf 16040960227) (lf 8781541968785162420236) (lf 16040960227) (lf 16040960227))) (node (node (lf 48929945346057) (lf 3359103) (lf 48929945346057) (lf 48929945346057)) (node (lf 3557187605) (lf 1116987273641295912) (lf 3557187605) (lf 3557187605)) (node (lf 48934106488855) (lf 9150593983432754987092) (lf 48934106488855) (lf 48934106488855)) (node (lf 974931) (lf 8191102048734865047574) (lf 974931) (lf 974931)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 8781623041275036631066) (lf 10000375941)) (node (lf 14966595743) (lf 14228217940) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 126455380754476) (lf 13356277955) (lf 13356277955)) (node (lf 15101305045) (lf 7010438362724686807048) (lf 15101305045) (lf 15101305045))) (node (node (lf 1433745) (lf 3178801) (lf 7969786166841337839658) (lf 1433745)) (node (lf 56628540153895) (lf 774702707247513624) (lf 56628540153895) (lf 56628540153895)) (node (lf 1777873) (lf 116560447045686) (lf 1777873) (lf 1777873)) (node (lf 1859779) (lf 7453160222693544607756) (lf 1859779) (lf 1859779))) (node (node (lf 117110136283283) (lf 3318163) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719403) (lf 10469457948) (lf 3288719403) (lf 3288719403)) (node (lf 15101206735) (lf 1032282) (lf 15101206735) (lf 15101206735)) (node (lf 7315693613) (lf 6125012668180596998164) (lf 7315693613) (lf 7315693613))) (node (node (lf 88520954912905) (lf 10201653272) (lf 88520954912905) (lf 88520954912905)) (node (lf 7986405415) (lf 1116992771199516712) (lf 7986405415) (lf 7986405415)) (node (lf 118211661586583) (lf 1035945570495938646) (lf 118211661586583) (lf 118211661586583)) (node (lf 1108019663920054450) (lf 8191210135125922136086) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 9739988966106397196292) (lf 3260685) (lf 8781505950983259668512) (lf 9739988966106397196292)) (node (lf 10625756950164750401552) (lf 16107044871) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14295802051) (lf 1026915281496997932) (lf 14295802051) (lf 14295802051)) (node (lf 69825364451415) (lf 7231862342004387381256) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 5435957261) (lf 3506491) (lf 8191210149419573297200) (lf 5435957261)) (node (lf 26940786663461) (lf 136349643374616) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710733) (lf 13690830906) (lf 59928551710733) (lf 59928551710733)) (node (lf 61029808136231) (lf 7010483400919983849484) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7822230220957885309060) (lf 3457383) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452267) (lf 8265060165114212745244) (lf 16040452267) (lf 16040452267)) (node (lf 5839151171) (lf 954875277229064268) (lf 5839151171) (lf 5839151171)) (node (lf 69826438291503) (lf 7969849205141493235732) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 85232590957989897410068490) (lf 94567328481320) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3691421721) (lf 1032232) (lf 3691421721) (lf 3691421721)) (node (lf 53332287348761) (lf 1035951068054077536) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523800631) (lf 8191327228716233981974) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1138821) (lf 1007677) (lf 7305676349792728727578) (lf 1138821)) (node (lf 121506840682651) (lf 918828887084204043) (lf 121506840682651) (lf 121506840682651)) (node (lf 4094124077) (lf 136347495645224) (lf 4094124077) (lf 4094124077)) (node (lf 136904298930389) (lf 792723702625468452) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 81000833945388945089052676) (lf 3375389) (lf 7010528450110397169700) (lf 81000833945388945089052676)) (node (lf 12013838499) (lf 1080981567373705302) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106338197510) (lf 126455917625396) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 53332555800609) (lf 7674737322161552801800) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1812111379) (lf 3457357) (lf 8781650082664010203198) (lf 1812111379)) (node (lf 1417261) (lf 9150593950447406153752) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 117661435084876) (lf 7449747535) (lf 7449747535)) (node (lf 9076870067985174806694) (lf 7010555458514021908492) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7896026202252887867526) (lf 3449251) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3959857203) (lf 9150593952646429409308) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 8412679184486756958292) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175194321) (lf 8191075027137100775446) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 2483101701) (lf 69826438225983) (lf 8781532969282489057306) (lf 2483101701)) (node (lf 2214846487) (lf 918834388870463542) (lf 2214846487) (lf 2214846487)) (node (lf 96114251522628260181950494) (lf 9150395803058917769260) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 104576584825607806998102042) (lf 7453115184498247565320) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 385041) (lf 3309863) (lf 7305766428382346068006) (lf 385041)) (node (lf 125906229436579) (lf 83566776352792) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564335815) (lf 963869284760207412) (lf 14564335815) (lf 14564335815)) (node (lf 9445746397716005126304) (lf 7453151215494289850380) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 15944596496403) (lf 3408215) (lf 8781623065464292442182) (lf 15944596496403)) (node (lf 103915728511141) (lf 9150359765465805717532) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845519) (lf 14362034262) (lf 16040845519) (lf 16040845519)) (node (lf 16040681643) (lf 7969930265536739541004) (lf 16040681643) (lf 16040681643))) (node (node (lf 48929945329673) (lf 3473791) (lf 48929945329673) (lf 48929945329673)) (node (lf 93091568025196665124454420) (lf 963869282075574312) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151126) (lf 9150666041026793046100) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 811059) (lf 7305676347593705472022) (lf 811059) (lf 811059)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 7969741125347505913888) (lf 13221666949)) (node (lf 12819095703) (lf 737291) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 8265060173910305767468) (lf 13624729795) (lf 13624729795)) (node (lf 14832803997) (lf 5903651732698609958920) (lf 14832803997) (lf 14832803997))) (node (node (lf 1695883) (lf 3309873) (lf 7305793452179133595690) (lf 1695883)) (node (lf 88859811120682653817520134) (lf 9150395792063801491480) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 972891882010476680) (lf 125356540198966) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 59930162274341) (lf 6051225687487578062860) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 99516071190661) (lf 3440993) (lf 99516071190661) (lf 99516071190661)) (node (lf 3154468903) (lf 112160655638556) (lf 3154468903) (lf 3154468903)) (node (lf 14027432081) (lf 136354475212896) (lf 14027432081) (lf 14027432081)) (node (lf 1941709) (lf 7969687075554907602964) (lf 1941709) (lf 1941709))) (node (node (lf 972865490711134356) (lf 954846689523597323) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 100617327796375) (lf 123151745237032) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 1026943867054456922) (lf 135804116066455) (lf 135804116066455)) (node (lf 958517) (lf 7674728322658879438870) (lf 958517) (lf 958517)))) (node (node (node (lf 10268778629) (lf 3211535) (lf 8781532972581023940640) (lf 10268778629)) (node (lf 88521223381137) (lf 16643981319) (lf 88521223381137) (lf 88521223381137)) (node (lf 125908377182403) (lf 8412535051706494795828) (lf 125908377182403) (lf 125908377182403)) (node (lf 105785658228184424395685918) (lf 7010510420318724866056) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 3288604689) (lf 3277119) (lf 8781541988576371720240) (lf 3288604689)) (node (lf 26940786663433) (lf 9150503878454858579992) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939107644646129676) (lf 15033172026) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911075) (lf 7969714092754625363980) (lf 16040911075) (lf 16040911075))) (node (node (lf 47830836371475) (lf 3285391) (lf 47830836371475) (lf 47830836371475)) (node (lf 1450033) (lf 8412670146501176623132) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 1035940071327088716) (lf 14295916691) (lf 14295916691)) (node (lf 13503584176538181550126) (lf 7969903248337021779988) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 86871888846986) (lf 327691) (lf 86871888846986) (lf 86871888846986)) (node (lf 8120623129) (lf 1008918473160097832) (lf 8120623129) (lf 8120623129)) (node (lf 66526426865689) (lf 9150666049822886068324) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130775) (lf 6125039693076896153626) (lf 16712130775) (lf 16712130775)))))) (node (node (node (node (node (lf 155653) (lf 1117028512710705334) (lf 7674566195271317061658) (lf 155653)) (node (lf 18143888236557) (lf 123154362794024) (lf 18143888236557) (lf 18143888236557)) (node (lf 1405152774043533336) (lf 963886874261880872) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 123709622509781) (lf 1103463281961631756) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 221195) (lf 3424531) (lf 7969903254934091546656) (lf 221195)) (node (lf 8264866511433774596240) (lf 1032203) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14295801989) (lf 12080070708) (lf 14295801989) (lf 14295801989)) (node (lf 1008928926440472734) (lf 7969759126551875895304) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 11879456909) (lf 3162439) (lf 8781623053369664536624) (lf 11879456909)) (node (lf 3288670217) (lf 8486457120597125791768) (lf 3288670217) (lf 3288670217)) (node (lf 114912724033677) (lf 1032250) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911015) (lf 7010510422517748121612) (lf 16040911015) (lf 16040911015))) (node (node (lf 84023517546408279781031942) (lf 3441009) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11216124826914795094032) (lf 963856088204754972) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972369477) (lf 9150593979034708475980) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040911023) (lf 7010456384819777716246) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1335431) (lf 14020074998952721350716) (lf 7010555466210603302938) (lf 1335431)) (node (lf 103914654638221) (lf 12080701492) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685058221) (lf 1080989262411497512) (lf 12685058221) (lf 12685058221)) (node (lf 16711950553) (lf 999903578733396030) (lf 16711950553) (lf 16711950553))) (node (node (lf 112711552868493) (lf 3244321) (lf 7453277329477995986980) (lf 112711552868493)) (node (lf 15235113123) (lf 8456454155) (lf 15235113123) (lf 15235113123)) (node (lf 14430036163) (lf 8412634130898297126964) (lf 14430036163) (lf 14430036163)) (node (lf 12986944728738600452128) (lf 8191327221019652587528) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 10134659219) (lf 3244369) (lf 8191291225207982391364) (lf 10134659219)) (node (lf 90673421238059478307651620) (lf 10469310492) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449731143) (lf 131955086458956) (lf 7449731143) (lf 7449731143)) (node (lf 1974503) (lf 7453340366678639755276) (lf 1974503) (lf 1974503))) (node (node (lf 13745439023113) (lf 3375485) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170915) (lf 11543085096) (lf 12148170915) (lf 12148170915)) (node (lf 9002984002601856041108) (lf 1026937269984641108) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248952529) (lf 7010501420816051503126) (lf 17248952529) (lf 17248952529)))) (node (node (node (lf 2483200005) (lf 17249018097) (lf 8781541976481743814682) (lf 2483200005)) (node (lf 6375596059) (lf 1105978) (lf 6375596059) (lf 6375596059)) (node (lf 105015575691422) (lf 1116987273641410604) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241869853) (lf 5903624711100845686792) (lf 6241869853) (lf 6241869853))) (node (node (lf 385055) (lf 3309867) (lf 8191246172719034187814) (lf 385055)) (node (lf 810742502000967812) (lf 1116976278524985368) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630345) (lf 8412724202890844700724) (lf 1630345) (lf 1630345)) (node (lf 15504023779) (lf 5903633720499123699724) (lf 15504023779) (lf 15504023779))) (node (node (lf 83418980732527781374738436) (lf 3359067) (lf 8781623067663315697738) (lf 83418980732527781374738436)) (node (lf 6936768500368374268044) (lf 8264952078723155656732) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843418129) (lf 136353804124246) (lf 62127843418129) (lf 62127843418129)) (node (lf 129757540335786) (lf 8781650055176219508748) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 5972893705) (lf 702645113813434392) (lf 5972893705) (lf 5972893705)) (node (lf 1098977826827436180) (lf 98964502642728) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610110881991) (lf 117656200626262) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007251) (lf 7674638250666331865110) (lf 2007251) (lf 2007251)))) (node (node (node (lf 581639) (lf 3227913) (lf 7969786161343779700768) (lf 581639)) (node (lf 53328528793629) (lf 15033524320) (lf 53328528793629) (lf 53328528793629)) (node (lf 8338874188302428700867) (lf 8265096202707324796972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690034767) (lf 8191047997842755108872) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1695903) (lf 3424567) (lf 8191291210914331230250) (lf 1695903)) (node (lf 127005875298467) (lf 116558433779736) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893214411) (lf 8265060179407863906358) (lf 13893214411) (lf 13893214411)) (node (lf 13134604257418382180388) (lf 7453178237092054122508) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 117110136348821) (lf 3391845) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449600047) (lf 125354795368476) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353681) (lf 15301853284) (lf 132506252353681) (lf 132506252353681)) (node (lf 15906676909) (lf 7969732111551181389844) (lf 15906676909) (lf 15906676909))) (node (node (lf 32437673631771) (lf 810733703893778460) (lf 32437673631771) (lf 32437673631771)) (node (lf 855784546461073558) (lf 14362001448) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002144061472918) (lf 1117018059967332442) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 8191246163922941165590) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 286731) (lf 141303956299993) (lf 6272631660065350516762) (lf 286731)) (node (lf 85837127663781805736280084) (lf 126453166161960) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 34638576115739) (lf 1117009263874179112) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101272279) (lf 747674511809495052) (lf 15101272279) (lf 15101272279))) (node (node (lf 1269899) (lf 3211543) (lf 8781587015776552484896) (lf 1269899)) (node (lf 1008894837687255184) (lf 116554273030151) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 125907840311429) (lf 1116991671687921716) (lf 125907840311429) (lf 125907840311429)) (node (lf 122609909481630) (lf 8191147077034557440008) (lf 122609909481630) (lf 122609909481630))) (node (node (lf 14026940553) (lf 3293511) (lf 8191246185913173721150) (lf 14026940553)) (node (lf 10994520702001000833034) (lf 8265105198911463276568) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 8707854109071898132620) (lf 117656200593466) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407143526599) (lf 7010528436916257636364) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 118208171548823) (lf 3391859) (lf 118208171548823) (lf 118208171548823)) (node (lf 131953275027628) (lf 1008892084881145884) (lf 131953275027628) (lf 131953275027628)) (node (lf 48933972254741) (lf 9150611993433217990732) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856716849) (lf 6125039690877872898070) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1335443) (lf 2105533) (lf 8191147086930162090010) (lf 1335443)) (node (lf 8117288054694580748428) (lf 954862086377865268) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564735) (lf 126452293746728) (lf 1564735) (lf 1564735)) (node (lf 9150593986187843240088) (lf 5460866824533992112136) (lf 9150593986187843240088) (lf 9150593986187843240088))) (node (node (lf 6346382602072256233604) (lf 3195173) (lf 7969849213937586257956) (lf 6346382602072256233604)) (node (lf 55528357437477) (lf 1080989262411497483) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503909063) (lf 954862083089530932) (lf 15503909063) (lf 15503909063)) (node (lf 123710025113761) (lf 6051198665889813790732) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 10403111059) (lf 3375445) (lf 7674755370644922777670) (lf 10403111059)) (node (lf 97318390292645) (lf 1008892084880736284) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 14227816532) (lf 14966989007) (lf 14966989007)) (node (lf 2040037) (lf 7453376395475658784780) (lf 2040037) (lf 2040037))) (node (node (lf 2214797335) (lf 3473789) (lf 2214797335) (lf 2214797335)) (node (lf 1482805) (lf 1008900880973791272) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 8412724220483030745172) (lf 48934106587207) (lf 48934106587207)) (node (lf 974965) (lf 7305658333195195957270) (lf 974965) (lf 974965)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 8191291202118238208026) (lf 10000343173)) (node (lf 10805829787) (lf 13691347020) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 11543461932) (lf 5033730115) (lf 5033730115)) (node (lf 6241820749) (lf 5903633718300100444168) (lf 6241820749) (lf 6241820749))) (node (node (lf 1187979) (lf 3457325) (lf 7010555475006696325162) (lf 1187979)) (node (lf 1026919682631049348) (lf 7895981166252251250712) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1777861) (lf 9150666023434607001652) (lf 1777861) (lf 1777861)) (node (lf 1892579) (lf 7010438364923710062604) (lf 1892579) (lf 1892579))) (node (node (lf 117108257235091) (lf 3490139) (lf 117108257235091) (lf 117108257235091)) (node (lf 8707709974640019669132) (lf 7527091322972686172188) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448525) (lf 15435874394) (lf 14027448525) (lf 14027448525)) (node (lf 7584194637) (lf 7674521155976508391444) (lf 7584194637) (lf 7584194637))) (node (node (lf 88520954929289) (lf 810731505138958360) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228309031) (lf 963870381587218472) (lf 4228309031) (lf 4228309031)) (node (lf 135804250415255) (lf 9150593984532266614870) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859795) (lf 7305766419586253045782) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1630343) (lf 3178765) (lf 7674701306558673305632) (lf 1630343)) (node (lf 10625473221738958618640) (lf 15436144742) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 55531042021381) (lf 8412724198492798189612) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332690001951) (lf 6125057697579801018376) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1140957193) (lf 3359035) (lf 7453340386469849055280) (lf 1140957193)) (node (lf 1035927981061849222) (lf 125354526933016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921925) (lf 1116992771199811638) (lf 44535388921925) (lf 44535388921925)) (node (lf 9003074083391570215076) (lf 8781343810401557757964) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7822230220957885309074) (lf 3359079) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16040468655) (lf 10470015004) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 136355548954736) (lf 6107603027) (lf 6107603027)) (node (lf 69826572574799) (lf 7010555462912068419604) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 50031738740763) (lf 10470121500) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107989974220062870) (lf 15435874344) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526426882133) (lf 136347898544218) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147447) (lf 7969930271034297679894) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 548899) (lf 1007707) (lf 7969741122048971030554) (lf 548899)) (node (lf 88521223397525) (lf 819749699509993516) (lf 88521223397525) (lf 88521223397525)) (node (lf 94905178115550791936065562) (lf 1117010363385823272) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564384921) (lf 999883787524096026) (lf 14564384921) (lf 14564384921))) (node (node (lf 42333143932933) (lf 3326231) (lf 7010510435711887654948) (lf 42333143932933)) (node (lf 2886000675) (lf 1008923970718318603) (lf 2886000675) (lf 2886000675)) (node (lf 56630687883331) (lf 12080332852) (lf 56630687883331) (lf 56630687883331)) (node (lf 53332690018337) (lf 8781505937789120135176) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 7674638256168252833928) (lf 3244363) (lf 8191291221909447508030) (lf 7674638256168252833928)) (node (lf 11611234467) (lf 1008889885857890328) (lf 11611234467) (lf 11611234467)) (node (lf 5436465227) (lf 125352782102586) (lf 5436465227) (lf 5436465227)) (node (lf 135805726941351) (lf 7969759128750899150860) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 118209782210711) (lf 3375481) (lf 118209782210711) (lf 118209782210711)) (node (lf 131953275011216) (lf 8412724189696705167388) (lf 131953275011216) (lf 131953275011216)) (node (lf 102762974726246480931749908) (lf 1117004866230616140) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1657386792527724592) (lf 7305631311597431685142) (lf 1657386792527724592) (lf 1657386792527724592)))) (node (node (node (lf 1089541) (lf 1941693) (lf 7305793443383040573466) (lf 1089541)) (node (lf 8117414157133615890572) (lf 12214919222) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 69823216672815) (lf 810742496966901804) (lf 69823216672815) (lf 69823216672815)) (node (lf 104576584825608357357961242) (lf 6272523563778688778248) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 7527046286980775231620) (lf 3211559) (lf 7969786164642314584102) (lf 7527046286980775231620)) (node (lf 88255274378863047984037892) (lf 85772107743256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564253893) (lf 963869282344288308) (lf 14564253893) (lf 14564253893)) (node (lf 9445746397716005191888) (lf 7010429357724455305228) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 14161240211) (lf 3490133) (lf 8191291226307494019142) (lf 14161240211)) (node (lf 95119232770189) (lf 94568469331996) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 131955623329876) (lf 16040714443) (lf 16040714443)) (node (lf 15906463915) (lf 7969903243938975268876) (lf 15906463915) (lf 15906463915))) (node (node (lf 5972893719) (lf 3383707) (lf 5972893719) (lf 5972893719)) (node (lf 4094074917) (lf 12080021544) (lf 4094074917) (lf 4094074917)) (node (lf 47834326425623) (lf 1008922873220038740) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007715) (lf 8781397859094644441110) (lf 1007715) (lf 1007715)))) (node (node (node (lf 11074117765) (lf 3260675) (lf 6493992592248802672672) (lf 11074117765)) (node (lf 10671579287) (lf 14362402902) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 131952938975276) (lf 13624713411) (lf 13624713411)) (node (lf 15101305037) (lf 7674521149379438624776) (lf 15101305037) (lf 15101305037))) (node (node (lf 1695889) (lf 3211569) (lf 8191147095726255112234) (lf 1695889)) (node (lf 56628540203047) (lf 810731499703140376) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564335753) (lf 117659958689846) (lf 14564335753) (lf 14564335753)) (node (lf 1859747) (lf 7674521151578461880332) (lf 1859747) (lf 1859747))) (node (node (lf 86321931657349) (lf 3342687) (lf 86321931657349) (lf 86321931657349)) (node (lf 3288719399) (lf 954848888547131420) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353743) (lf 125359358771296) (lf 132506252353743) (lf 132506252353743)) (node (lf 7315497005) (lf 6272586620770541846548) (lf 7315497005) (lf 7315497005))) (node (node (lf 119307817394325) (lf 10200743947) (lf 119307817394325) (lf 119307817394325)) (node (lf 34638307581975) (lf 100064014286888) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 9150666042126304673878) (lf 135804653068487) (lf 135804653068487)) (node (lf 991349) (lf 8781505945485701529622) (lf 991349) (lf 991349)))) (node (node (node (lf 9740061023700435124228) (lf 3293453) (lf 7453367399271520305184) (lf 9740061023700435124228)) (node (lf 88521357631641) (lf 16107233392) (lf 88521357631641) (lf 88521357631641)) (node (lf 15369543875) (lf 9150666019036560490540) (lf 15369543875) (lf 15369543875)) (node (lf 69825364451407) (lf 7674584199774221926408) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 2214731785) (lf 3522875) (lf 7674737344151785357360) (lf 2214731785)) (node (lf 2751782949) (lf 10201579544) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 14227767354) (lf 44535388872717) (lf 44535388872717)) (node (lf 13208400242012121219142) (lf 7231844329804901122060) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1237015) (lf 3162479) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 9150503880653881835548) (lf 12819226791) (lf 12819226791)) (node (lf 5839151123) (lf 8265096220299510841420) (lf 5839151123) (lf 5839151123)) (node (lf 13503521126143398363182) (lf 7969876226739257507860) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 87421711769747) (lf 98965375057960) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120623157) (lf 954875276826345512) (lf 8120623157) (lf 8120623157)) (node (lf 66526426882073) (lf 9150666047623862812768) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986798679) (lf 8781623039076013375510) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 1204357) (lf 958525) (lf 7674611231267590848538) (lf 1204357)) (node (lf 103914386186389) (lf 94564040146955) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094124061) (lf 1026943867054456872) (lf 4094124061) (lf 4094124061)) (node (lf 123709622493337) (lf 792724801734443046) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 81000834017446539126980612) (lf 3440925) (lf 7453250307880231714852) (lf 81000834017446539126980612)) (node (lf 15235063971) (lf 117656804900950) (lf 15235063971) (lf 15235063971)) (node (lf 12027736550504384708614) (lf 131953475846196) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 53332555735073) (lf 8191246156226359771144) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1812127763) (lf 3490125) (lf 7674737355146901635140) (lf 1812127763)) (node (lf 26941055131685) (lf 1008889887871205400) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 13690945612) (lf 5302214727) (lf 5302214727)) (node (lf 16175128805) (lf 7305703363693911605260) (lf 16175128805) (lf 16175128805))) (node (node (lf 7896026205551489900678) (lf 3473785) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3959873587) (lf 1008892086894460956) (lf 3959873587) (lf 3959873587)) (node (lf 121510599237781) (lf 8486466160781729382484) (lf 121510599237781) (lf 121510599237781)) (node (lf 16175194289) (lf 8781370837496880168982) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 4630585349) (lf 14093884496544902529118) (lf 7453376403172240179226) (lf 4630585349)) (node (lf 4228128799) (lf 963870384875814966) (lf 4228128799) (lf 4228128799)) (node (lf 105015575691422) (lf 100067101294636) (lf 105015575691422) (lf 105015575691422)) (node (lf 1810525) (lf 7674476113383164837896) (lf 1810525) (lf 1810525))) (node (node (lf 647185) (lf 3326247) (lf 7969849215037097885734) (lf 647185)) (node (lf 99517413499013) (lf 10200875032) (lf 99517413499013) (lf 99517413499013)) (node (lf 1712327) (lf 1008905279020679220) (lf 1712327) (lf 1712327)) (node (lf 9445746397715736690848) (lf 7674512144379207122956) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 29139004497941) (lf 3424599) (lf 8781650087062056714310) (lf 29139004497941)) (node (lf 97318390243469) (lf 98966515908636) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125297862) (lf 123159664394326) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15235375275) (lf 8191291194421656813580) (lf 15235375275) (lf 15235375275))) (node (node (lf 5972893717) (lf 3506559) (lf 5972893717) (lf 5972893717)) (node (lf 99517816152213) (lf 98962086723624) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038389123694614) (lf 1026938369496268886) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 679987) (lf 7674611229068567592982) (lf 679987) (lf 679987)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 7674611234566125731872) (lf 13221798021)) (node (lf 14966579351) (lf 1138778) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 8412634126500250615852) (lf 14161600707) (lf 14161600707)) (node (lf 14832738461) (lf 6272586614173472079880) (lf 14832738461) (lf 14832738461))) (node (node (lf 1302663) (lf 3391797) (lf 7674737340853250474026) (lf 1302663)) (node (lf 88859811120685952419553286) (lf 100065759117336) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 126456051843126) (lf 1663051) (lf 1663051)) (node (lf 13134604257418382426180) (lf 6125012663782550487052) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 117108257235077) (lf 3490145) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228243499) (lf 116558702215196) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353741) (lf 15033417824) (lf 132506252353741) (lf 132506252353741)) (node (lf 1941677) (lf 6051252713483388846100) (lf 1941677) (lf 1941677))) (node (node (lf 972861642219094152) (lf 954846693215076376) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015642742935) (lf 136347495383080) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 1035951066443415642) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2040053) (lf 7969876227838769135638) (lf 2040053) (lf 2040053)))) (node (node (node (lf 10268844169) (lf 3244303) (lf 7674737335355692335136) (lf 10268844169)) (node (lf 123705863938201) (lf 16644104312) (lf 123705863938201) (lf 123705863938201)) (node (lf 14295867589) (lf 8486322028001467220020) (lf 14295867589) (lf 14295867589)) (node (lf 105785658223678075989245982) (lf 7674593206973476683784) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 5436088337) (lf 3309887) (lf 7969930285327948841008) (lf 5436088337)) (node (lf 2751782921) (lf 918817895323631640) (lf 2751782921) (lf 2751782921)) (node (lf 100344827939109294114897932) (lf 15301640250) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15504007367) (lf 8781370831999322030092) (lf 15504007367) (lf 15504007367))) (node (node (lf 84022336846697872777953286) (lf 3309935) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695672361) (lf 8486457122796149047324) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134467) (lf 1080976068271882316) (lf 14430134467) (lf 14430134467)) (node (lf 16175194343) (lf 7969930269934786052116) (lf 16175194343) (lf 16175194343))) (node (node (lf 85772310036618) (lf 1138728) (lf 85772310036618) (lf 85772310036618)) (node (lf 3557105689) (lf 1026932871938015272) (lf 3557105689) (lf 3557105689)) (node (lf 66526963769369) (lf 1117018060370149476) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130743) (lf 6493974574551758274586) (lf 16712130743) (lf 16712130743)))))) (node (node (node (node (node (lf 286725) (lf 2039929) (lf 7969714100451206758426) (lf 286725)) (node (lf 33537319477275) (lf 125353386082344) (lf 33537319477275) (lf 33537319477275)) (node (lf 1405189058061565976) (lf 1008922871206674472) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 14564384981) (lf 666609718919331852) (lf 14564384981) (lf 14564384981))) (node (node (lf 352267) (lf 3195157) (lf 8781559994178788212768) (lf 352267)) (node (lf 1008894837821505688) (lf 1138814) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 15369543813) (lf 954862082686664756) (lf 15369543813) (lf 15369543813)) (node (lf 123160269340830) (lf 7010555456314998652936) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 14026940557) (lf 3211591) (lf 7969876249829001691198) (lf 14026940557)) (node (lf 1400875) (lf 9150539907251877609496) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 116554273030202) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577781959) (lf 7453232280287582666764) (lf 16577781959) (lf 16577781959))) (node (node (lf 100615582834835) (lf 3457393) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849709) (lf 8265105201110486532124) (lf 132503030849709) (lf 132503030849709)) (node (lf 48933972369429) (lf 1008918475173527628) (lf 48933972369429) (lf 48933972369429)) (node (lf 1080995317645164718) (lf 7674539171474529533974) (lf 1080995317645164718) (lf 1080995317645164718)))) (node (node (node (lf 1204363) (lf 2105589) (lf 7305703371390492999706) (lf 1204363)) (node (lf 121506840682637) (lf 12080021515) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685058205) (lf 1117018059967332392) (lf 12685058205) (lf 12685058205)) (node (lf 15101272217) (lf 999907976779907142) (lf 15101272217) (lf 15101272217))) (node (node (lf 112710479093893) (lf 3277089) (lf 7674638258362913259556) (lf 112710479093893)) (node (lf 8338730055520019054755) (lf 1026943867054456843) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503777987) (lf 8855355988668131672116) (lf 15503777987) (lf 15503777987)) (node (lf 12986944727638820388896) (lf 5534689831825006821388) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 10403094675) (lf 3260753) (lf 8781587035567761784900) (lf 10403094675)) (node (lf 90673421238059478307651596) (lf 918820090991149084) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449862223) (lf 136353133035596) (lf 7449862223) (lf 7449862223)) (node (lf 2040039) (lf 7969849200743446724620) (lf 2040039) (lf 2040039))) (node (node (lf 1677910037) (lf 3391869) (lf 1677910037) (lf 1677910037)) (node (lf 12148170899) (lf 918828887084204072) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 1080980466318393428) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248952497) (lf 6494001593950499291158) (lf 17248952497) (lf 17248952497)))) (node (node (node (lf 4630683653) (lf 17249018081) (lf 7674755346455666966554) (lf 4630683653)) (node (lf 4228112407) (lf 475147) (lf 4228112407) (lf 4228112407)) (node (lf 105015575691422) (lf 112161729380396) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510321749) (lf 7010429355525432049672) (lf 6510321749) (lf 6510321749))) (node (node (lf 647199) (lf 3326251) (lf 7969930279830390702118) (lf 647199)) (node (lf 1026919682631049378) (lf 83571339755544) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14564335813) (lf 9150593965840568942644) (lf 14564335813) (lf 14564335813)) (node (lf 1876195) (lf 6051207673089068548108) (lf 1876195) (lf 1876195))) (node (node (lf 83418980840616371656237060) (lf 3391835) (lf 8191327260602071187536) (lf 83418980840616371656237060)) (node (lf 8707709976289488486564) (lf 8412526031313100505116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632502292496) (lf 14362329174) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 130857051963562) (lf 5903633724897170210836) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 88520954929301) (lf 702645114081869848) (lf 88520954929301) (lf 88520954929301)) (node (lf 9002857884217955877012) (lf 100059450884136) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 8412724221582542372950) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023651) (lf 7969786155846221561878) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1122439) (lf 3260681) (lf 8191147090228696973344) (lf 1122439)) (node (lf 18143888220177) (lf 15301927012) (lf 18143888220177) (lf 18143888220177)) (node (lf 1613893) (lf 954857687458938924) (lf 1613893) (lf 1613893)) (node (lf 69825498701915) (lf 7010483398720960593928) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1695919) (lf 3178809) (lf 8781623050071129653290) (lf 1695919)) (node (lf 127005875364007) (lf 117657945423896) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980291) (lf 8265105215404137693238) (lf 13758980291) (lf 13758980291)) (node (lf 15369789637) (lf 7674539165976971395084) (lf 15369789637) (lf 15369789637))) (node (node (lf 117110136283269) (lf 3424613) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879702699) (lf 126454307012636) (lf 11879702699) (lf 11879702699)) (node (lf 8855446076609906966672) (lf 131956831289446) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 15906480301) (lf 7010510426915794632724) (lf 15906480301) (lf 15906480301))) (node (node (lf 32437539397651) (lf 810733704162213916) (lf 32437539397651) (lf 32437539397651)) (node (lf 1107989974220161190) (lf 737320) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798001593970114710) (lf 125352782102618) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523817079) (lf 8781541974282720559126) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 548875) (lf 17249018073) (lf 6493992588950267789338) (lf 548875)) (node (lf 85837127663781805736280076) (lf 131950455947304) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 34638576050203) (lf 116556688949288) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930391) (lf 792710508083281932) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 1400971) (lf 3227927) (lf 8191327234213792120864) (lf 1400971)) (node (lf 1335331) (lf 116554273030155) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 112162266251316) (lf 125908377182341) (lf 125908377182341)) (node (lf 1843297) (lf 7231979435594699227144) (lf 1843297) (lf 1843297))) (node (node (lf 11879587985) (lf 3342663) (lf 7969903271426765963326) (lf 11879587985)) (node (lf 10994520702000933650442) (lf 8486466127796380549144) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8707854107422429315212) (lf 125351037190202) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407143526567) (lf 7231889365801174908940) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 118209782161559) (lf 3424627) (lf 118209782161559) (lf 118209782161559)) (node (lf 1080961229026328720) (lf 1026906483659063324) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 51132995510293) (lf 1026932873683042380) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129722499121) (lf 6272613643467817746454) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1597587) (lf 2007261) (lf 7453340374375221149722) (lf 1597587)) (node (lf 8117414157133615939732) (lf 1026919680415924276) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 69823216705591) (lf 136347898544168) (lf 69823216705591) (lf 69823216705591)) (node (lf 51133398212635) (lf 5682227753418909384712) (lf 51133398212635) (lf 51133398212635))) (node (node (lf 7526974222789667537028) (lf 3227941) (lf 7969930278730879074340) (lf 7526974222789667537028)) (node (lf 55528894308389) (lf 1117018059967332363) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023044291) (lf 8265096207105371308084) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709890961569) (lf 6124985642184786214924) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 12013723795) (lf 3391829) (lf 8191264204709729747014) (lf 12013723795)) (node (lf 103915728511147) (lf 1026906483658653724) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040730831) (lf 123159530176596) (lf 16040730831) (lf 16040730831)) (node (lf 2040049) (lf 7674737324360576057356) (lf 2040049) (lf 2040049))) (node (node (lf 48930482233367) (lf 3506557) (lf 48930482233367) (lf 48930482233367)) (node (lf 4094074931) (lf 1026915279751708712) (lf 4094074931) (lf 4094074931)) (node (lf 52232775721031) (lf 8486511196778003169364) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007735) (lf 7674593214670058078230) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11074084997) (lf 3195139) (lf 8781587012478017601562) (lf 11074084997)) (node (lf 10805829783) (lf 14228185172) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 123156845821996) (lf 5033746499) (lf 5033746499)) (node (lf 6241820701) (lf 6124994647185017716744) (lf 6241820701) (lf 6241820701))) (node (node (lf 1187975) (lf 3506477) (lf 7305703380186586021930) (lf 1187975)) (node (lf 1368103) (lf 8264916047727113371672) (lf 1368103) (lf 1368103)) (node (lf 14564237449) (lf 12214288438) (lf 14564237449) (lf 14564237449)) (node (lf 15504007363) (lf 7231799293808627335180) (lf 15504007363) (lf 15504007363))) (node (node (lf 99516339626131) (lf 3539291) (lf 99516339626131) (lf 99516339626131)) (node (lf 8707709976289488437388) (lf 819740900128636956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085573325) (lf 16107044954) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584194605) (lf 7969669061156398088212) (lf 7584194605) (lf 7584194605))) (node (node (lf 119307817394327) (lf 819738704125280280) (lf 119307817394327) (lf 119307817394327)) (node (lf 4228309015) (lf 1008906378532012072) (lf 4228309015) (lf 4228309015)) (node (lf 122609976631495) (lf 1026938371241181270) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 7674701301061115166742) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1122313) (lf 3195149) (lf 7969849211738563002400) (lf 1122313)) (node (lf 87046200935750735069642768) (lf 15435874315) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11953940561512599404548) (lf 8855464070661142249516) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 69825498701903) (lf 6272631650169745866760) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 2214731789) (lf 3391803) (lf 7674701315354766327856) (lf 2214731789)) (node (lf 1035927981531652230) (lf 126454038577176) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921869) (lf 9150611981338590085174) (lf 44535388921869) (lf 44535388921869)) (node (lf 1892455) (lf 6051252709085342334988) (lf 1892455) (lf 1892455))) (node (node (lf 7822230218758660702340) (lf 3408231) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11745452199) (lf 7822338307344378200092) (lf 11745452199) (lf 11745452199)) (node (lf 5704933395) (lf 16107159664) (lf 5704933395) (lf 5704933395)) (node (lf 69826572574767) (lf 7969786154746709934100) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 85231410240267290920763402) (lf 954848891969896476) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653868811560468630) (lf 16107044904) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 1026943868799320160) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523800679) (lf 8191291199919214952470) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1007675) (lf 7010528444612839030810) (lf 77978150488493595035746308)) (node (lf 88521223397517) (lf 11543085067) (lf 88521223397517) (lf 88521223397517)) (node (lf 1548349) (lf 117656200593448) (lf 1548349) (lf 1548349)) (node (lf 136903762043033) (lf 999887086058979360) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 42334217805837) (lf 3195163) (lf 7674593222366639472676) (lf 42334217805837)) (node (lf 11208532131) (lf 1026938371845161046) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 123157382692916) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332689952801) (lf 7453367386077380771848) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1204243) (lf 3342667) (lf 8191327250706466537534) (lf 1204243)) (node (lf 11745452195) (lf 1116976278525394968) (lf 11745452195) (lf 11745452195)) (node (lf 5436465223) (lf 136347898544186) (lf 5436465223) (lf 5436465223)) (node (lf 131407143297191) (lf 8191120057635816423436) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 6715326495144419672198) (lf 3408249) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466419) (lf 8486511165991677591580) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400518164) (lf 963886874530332756) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16175194349) (lf 7674566193072293806102) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 872488965) (lf 1810621) (lf 7453367395972985421850) (lf 872488965)) (node (lf 1302559) (lf 12214255627) (lf 1302559) (lf 1302559)) (node (lf 11732412989545260630046) (lf 8264952087519248678956) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 104576584825608357357895706) (lf 6493884492663606050824) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 139275) (lf 3227943) (lf 8191147093527231856678) (lf 139275)) (node (lf 99517413499043) (lf 9150287705672744402968) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630405) (lf 8265105214304626065460) (lf 1630405) (lf 1630405)) (node (lf 8302034753247350751392) (lf 7231790286609372577804) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7748434236364146507923) (lf 3539285) (lf 8781587036667273412678) (lf 7748434236364146507923)) (node (lf 130303739125925) (lf 7822194192156302082076) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966972615) (lf 136353669906516) (lf 14966972615) (lf 14966972615)) (node (lf 16040878283) (lf 8191264172823892541452) (lf 16040878283) (lf 16040878283))) (node (node (lf 2214797333) (lf 3408255) (lf 2214797333) (lf 2214797333)) (node (lf 4094074901) (lf 918833285130780712) (lf 4094074901) (lf 4094074901)) (node (lf 52232641372183) (lf 9150611997831264501844) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007699) (lf 6494019608349008805910) (lf 1007699) (lf 1007699)))) (node (node (node (lf 13221601413) (lf 3293443) (lf 7969732118148251156512) (lf 13221601413)) (node (lf 12819095707) (lf 14362001419) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 136350985551916) (lf 14161584323) (lf 14161584323)) (node (lf 15101304989) (lf 7969669054559328321544) (lf 15101304989) (lf 15101304989))) (node (node (lf 1302667) (lf 3244337) (lf 7969849217236121141290) (lf 1302667)) (node (lf 88858040197222780681601030) (lf 98966247473176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1712265) (lf 12214550582) (lf 1712265) (lf 1712265)) (node (lf 1876069) (lf 7969669056758351577100) (lf 1876069) (lf 1876069))) (node (node (lf 99516339658901) (lf 3375457) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 85767947239452) (lf 4228259887) (lf 4228259887)) (node (lf 15101206733) (lf 126458870415456) (lf 15101206733) (lf 15101206733)) (node (lf 1974509) (lf 7010456383720266088468) (lf 1974509) (lf 1974509))) (node (node (lf 720660063086346376) (lf 10201686040) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 93696104730988573316399126) (lf 475176) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122609976533143) (lf 1080981566769725526) (lf 122609976533143) (lf 122609976533143)) (node (lf 958565) (lf 7305793441184017317910) (lf 958565) (lf 958565)))) (node (node (node (lf 9740061028098481635332) (lf 3326221) (lf 7674728328156437577760) (lf 9740061028098481635332)) (node (lf 123705863954589) (lf 16107044875) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289283) (lf 1116987274044571692) (lf 117111747289283) (lf 117111747289283)) (node (lf 69825364451359) (lf 7969732104954111623176) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 3288473609) (lf 3162431) (lf 7969885249331675054128) (lf 3288473609)) (node (lf 22542605918217) (lf 7822338305145354944536) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947140) (lf 14362001466) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13208400242012121219110) (lf 7453205258689818394636) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 30238650343447) (lf 3244399) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452263) (lf 954848888949997596) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 9150539935839179931724) (lf 14430150867) (lf 14430150867)) (node (lf 13503584177088541343790) (lf 7969885233938512265236) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 711654513434574986) (lf 327687) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 3691323417) (lf 963882476215304232) (lf 3691323417) (lf 3691323417)) (node (lf 66526963769429) (lf 1080987064327864416) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798647) (lf 8781650060673777647638) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 1335429) (lf 893021) (lf 7969759136447480545306) (lf 1335429)) (node (lf 121506572230805) (lf 1008900880973791243) (lf 121506572230805) (lf 121506572230805)) (node (lf 4094074925) (lf 1035951066443415592) (lf 4094074925) (lf 4094074925)) (node (lf 16711885013) (lf 936845487368699952) (lf 16711885013) (lf 16711885013))) (node (node (lf 81000834017453136398098442) (lf 3490077) (lf 7969759141945038684196) (lf 81000834017453136398098442)) (node (lf 11476983971) (lf 117656200593419) (lf 11476983971) (lf 11476983971)) (node (lf 12027736550504854511622) (lf 136351522422836) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 53332287299617) (lf 7674755336560062316552) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 3422740499) (lf 3539277) (lf 8781541999571487998020) (lf 3422740499)) (node (lf 26941055131661) (lf 9150620972045170425880) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 123158993305676) (lf 6375989323) (lf 6375989323)) (node (lf 16711999717) (lf 7453277316283856453644) (lf 16711999717) (lf 16711999717))) (node (node (lf 7896026205551422750854) (lf 3506553) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959840803) (lf 1026906485403975708) (lf 3959840803) (lf 3959840803)) (node (lf 121510330671253) (lf 8855401042256591503444) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507191877809) (lf 6125057705276382412822) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1409392645) (lf 14093884496544902529086) (lf 7674737332057157451802) (lf 1409392645)) (node (lf 6375612447) (lf 100064886997046) (lf 6375612447) (lf 6375612447)) (node (lf 12819284142) (lf 9150404810258172526636) (lf 12819284142) (lf 12819284142)) (node (lf 6510321755) (lf 7969624018563054534664) (lf 6510321755) (lf 6510321755))) (node (node (lf 253963) (lf 3162411) (lf 8191210143922015158310) (lf 253963)) (node (lf 125906229502117) (lf 954846689523728408) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027382921) (lf 1026919677798596660) (lf 14027382921) (lf 14027382921)) (node (lf 9445746396616225063072) (lf 7969660049559096819724) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 46731190542357) (lf 3490135) (lf 8191291228506517274698) (lf 46731190542357)) (node (lf 130304007577765) (lf 7527082315773431414812) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 125358687682646) (lf 1712209) (lf 1712209)) (node (lf 130857723248842) (lf 8781587004781436207116) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 2214797321) (lf 3539327) (lf 2214797321) (lf 2214797321)) (node (lf 103915996881045) (lf 1008905279020367912) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110882003) (lf 1035945568885227606) (lf 122610110882003) (lf 122610110882003)) (node (lf 111830139851395718072385586) (lf 8781415873493153955862) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 73735) (lf 3514795) (lf 7010555469509138186272) (lf 73735)) (node (lf 14966841503) (lf 15033171975) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 8855355984270085161004) (lf 15235342531) (lf 15235342531)) (node (lf 1008927826794610844) (lf 7010456377123196321800) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 1433735) (lf 3424565) (lf 7969885246033140170794) (lf 1433735)) (node (lf 88859811120685952352403462) (lf 10201022488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 131953610063926) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13134604257418382426148) (lf 6272586616372495335436) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 117110136316053) (lf 3514795) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 117658213859356) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 126459138850916) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175177933) (lf 6125039689778361270292) (lf 16175177933) (lf 16175177933))) (node (node (lf 972865490711134344) (lf 1008889885857349643) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 135802505322663) (lf 8456192040) (lf 135802505322663) (lf 135802505322663)) (node (lf 8191327264458147414166) (lf 1080987063388209242) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007269) (lf 7453376400973216923670) (lf 2007269) (lf 2007269)))) (node (node (node (lf 684626317392527492) (lf 3260687) (lf 7969885240535582031904) (lf 684626317392527492)) (node (lf 123705863938193) (lf 16643981323) (lf 123705863938193) (lf 123705863938193)) (node (lf 15369609413) (lf 8855256909476329340980) (lf 15369609413) (lf 15369609413)) (node (lf 123710025162959) (lf 7969741112153366380552) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 5436219409) (lf 3350935) (lf 8191291214212866113584) (lf 5436219409)) (node (lf 3288670245) (lf 7896161310237346398232) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082885) (lf 15435874362) (lf 114912724082885) (lf 114912724082885)) (node (lf 15504007335) (lf 7010501415318493364236) (lf 15504007335) (lf 15504007335))) (node (node (lf 84023517438318590189256710) (lf 3342703) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11215841098488869093392) (lf 8855392004271011168284) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134419) (lf 1117004865827717196) (lf 14430134419) (lf 14430134419)) (node (lf 16175194319) (lf 8191327227616722354196) (lf 16175194319) (lf 16175194319))) (node (node (lf 86871821664394) (lf 112159246352424) (lf 86871821664394) (lf 86871821664394)) (node (lf 8120606761) (lf 1080976068271767592) (lf 8120606761) (lf 8120606761)) (node (lf 12691792317210438565912) (lf 1117019159881777254) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16577781975) (lf 7010483408616565243930) (lf 16577781975) (lf 16577781975)))))) (node (node (node (node (node (lf 548869) (lf 1693419988264583256) (lf 8191075029336124031002) (lf 548869)) (node (lf 15944730714125) (lf 125353654517800) (lf 15944730714125) (lf 15944730714125)) (node (lf 11511308763640348606488) (lf 1026937269984591912) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 136903762043093) (lf 720652914045222924) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 614411) (lf 3326229) (lf 7969930276531855818784) (lf 614411)) (node (lf 1008894837821505680) (lf 954875276826345483) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125908377247941) (lf 98962086772788) (lf 125908377247941) (lf 125908377247941)) (node (lf 123160269275294) (lf 7305703361494888349704) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 10805715081) (lf 3227975) (lf 7674737351848366751806) (lf 10805715081)) (node (lf 90067113590792198824411146) (lf 954846692342661144) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8117504253868195217548) (lf 1117009263874179130) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577781927) (lf 7969741114352389636108) (lf 16577781927) (lf 16577781927))) (node (node (lf 118207768879251) (lf 3482023) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030833297) (lf 9150548916650155622428) (lf 132503030833297) (lf 132503030833297)) (node (lf 46734814781461) (lf 8486529206778466173004) (lf 46734814781461) (lf 46734814781461)) (node (lf 1974385) (lf 7969687076654419230742) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1335435) (lf 2105581) (lf 7674638252865355120666) (lf 1335435)) (node (lf 103914386137229) (lf 12080734260) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 125352782102568) (lf 12684992669) (lf 12684992669)) (node (lf 136904298930329) (lf 999910175803162698) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 112711552835717) (lf 3293473) (lf 7969786163542802956324) (lf 112711552835717)) (node (lf 1351717) (lf 1117015860944044043) (lf 1351717) (lf 1351717)) (node (lf 14430101703) (lf 9150503893848021368884) (lf 14430101703) (lf 14430101703)) (node (lf 123710025179345) (lf 5682263784414951669772) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 12013707411) (lf 3293521) (lf 8191327254005001420868) (lf 12013707411)) (node (lf 90673421238057828838834188) (lf 954848888546983964) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027448523) (lf 13691240524) (lf 14027448523) (lf 14027448523)) (node (lf 16712081637) (lf 8191210129628363997196) (lf 16712081637) (lf 16712081637))) (node (node (lf 48929945346069) (lf 3416479) (lf 48929945346069) (lf 48929945346069)) (node (lf 12282388643) (lf 963864884028997672) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834291348) (lf 1117009263874228308) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16174948529) (lf 7010510428015306260502) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 4630814725) (lf 17248952545) (lf 7969903251635556663322) (lf 4630814725)) (node (lf 6375596055) (lf 1138746) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 116559775957036) (lf 1597507) (lf 1597507)) (node (lf 6510321741) (lf 7969660047360073564168) (lf 6510321741) (lf 6510321741))) (node (node (lf 647215) (lf 3375405) (lf 8191327237512327004198) (lf 647215)) (node (lf 1026915284114751620) (lf 94568200896536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1712325) (lf 1008905281033994292) (lf 1712325) (lf 1712325)) (node (lf 15369789635) (lf 6272568601973985820684) (lf 15369789635) (lf 15369789635))) (node (node (lf 86321931657363) (lf 3440987) (lf 8781623070961850581072) (lf 86321931657363)) (node (lf 8707655931444491223180) (lf 9150395794262824747036) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716465226540220432) (lf 15033172058) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1941613) (lf 6124994653782087483412) (lf 1941613) (lf 1941613))) (node (node (lf 84122774184073) (lf 83565568262155) (lf 84122774184073) (lf 84122774184073)) (node (lf 1098981675319459988) (lf 12214255656) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804250415303) (lf 8486511197877514797142) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023635) (lf 8191147084731138834454) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1237127) (lf 3293449) (lf 8781442900588476366880) (lf 1237127)) (node (lf 53328528777241) (lf 15301640203) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042021443) (lf 963864884297777196) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690034719) (lf 7674566185375712411656) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 7600842271574581133446) (lf 3227961) (lf 7231979457584931782704) (lf 7600842271574581133446)) (node (lf 819750800901554310) (lf 10201284632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 927853687049044106) (lf 9150548930943806783542) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15369789605) (lf 7969687071156861091852) (lf 15369789605) (lf 15369789605))) (node (node (lf 6641530511650192507012) (lf 3457381) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702695) (lf 131951865233436) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 136354877866086) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 7969741118750436147220) (lf 1957999) (lf 1957999))) (node (node (lf 50031738724379) (lf 819740903416971292) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107989974220161174) (lf 15033172008) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777753) (lf 126452293746778) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 7674755344256643710998) (lf 8121147495) (lf 8121147495))))) (node (node (node (node (lf 286739) (lf 1153058410315284696) (lf 7969732114849716273178) (lf 286739)) (node (lf 85837127663780156267462668) (lf 136348770959400) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558541550665770) (lf 1008923970718318632) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709622509721) (lf 792710508485935116) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 1663115) (lf 3277079) (lf 8781623044573571514400) (lf 1663115)) (node (lf 2617548835) (lf 1008922871206674443) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 116560312827956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332690051161) (lf 7674701293364533772296) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 14027071633) (lf 3162443) (lf 8191264200311683235902) (lf 14027071633)) (node (lf 96218878664867) (lf 9150548914451132366872) (lf 96218878664867) (lf 96218878664867)) (node (lf 8707854109071898083468) (lf 8456454202) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 127008828350631) (lf 7305676342096147333132) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 100615985488019) (lf 3539315) (lf 100615985488019) (lf 100615985488019)) (node (lf 1080961229026328720) (lf 1116978477548650524) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762974726248130400632900) (lf 9150621000632472748108) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657386792662171728) (lf 6493974572352735019030) (lf 1657386792662171728) (lf 1657386792662171728)))) (node (node (node (lf 1597603) (lf 2007229) (lf 7969849208440028119066) (lf 1597603)) (node (lf 8117414157133615939724) (lf 1116991672963498036) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 69823216705583) (lf 98967589650476) (lf 69823216705583) (lf 69823216705583)) (node (lf 52232909840411) (lf 5903588682303826657288) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 7527046280383705464964) (lf 3309861) (lf 8781623046772594769956) (lf 7527046280383705464964)) (node (lf 55528894341157) (lf 125352782102539) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489704943750) (lf 8412670159695316156468) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123709622460577) (lf 6272559594774731063308) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 14161207443) (lf 3424597) (lf 8781560015069509140550) (lf 14161207443)) (node (lf 130304007577771) (lf 1116978477548240924) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893198023) (lf 125358553464916) (lf 13893198023) (lf 13893198023)) (node (lf 136355549855972) (lf 8191246158425383026700) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1677910025) (lf 3539325) (lf 1677910025) (lf 1677910025)) (node (lf 3557187621) (lf 1080958476085461032) (lf 3557187621) (lf 3557187621)) (node (lf 52232775720983) (lf 8855446078252865290324) (lf 52232775720983) (lf 52232775720983)) (node (lf 974947) (lf 7969741119849947774998) (lf 974947) (lf 974947)))) (node (node (node (lf 13221568645) (lf 3227907) (lf 8191327230915257237530) (lf 13221568645)) (node (lf 12819112095) (lf 14227767307) (lf 12819112095) (lf 12819112095)) (node (lf 6644359235) (lf 125355869110316) (lf 6644359235) (lf 6644359235)) (node (lf 6241755165) (lf 6493929528659879837704) (lf 6241755165) (lf 6241755165))) (node (node (lf 1302673) (lf 3522861) (lf 7674638261661448142890) (lf 1302673)) (node (lf 56628003282983) (lf 8855211858086892765208) (lf 56628003282983) (lf 56628003282983)) (node (lf 1613961) (lf 112162400469046) (lf 1613961) (lf 1613961)) (node (lf 15504007331) (lf 7305586270103599759372) (lf 15504007331) (lf 15504007331))) (node (node (lf 117108525670547) (lf 3277151) (lf 117108525670547) (lf 117108525670547)) (node (lf 1433647) (lf 8264961085922410414108) (lf 1433647) (lf 1433647)) (node (lf 132505178595533) (lf 16643981402) (lf 132505178595533) (lf 132505178595533)) (node (lf 7315693645) (lf 6051225691885624573972) (lf 7315693645) (lf 7315693645))) (node (node (lf 119307280507017) (lf 10200743943) (lf 119307280507017) (lf 119307280507017)) (node (lf 3691307031) (lf 1035927976698888232) (lf 3691307031) (lf 3691307031)) (node (lf 122609976631447) (lf 9150621006130030886998) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 7969849206241004863510) (lf 1728691) (lf 1728691)))) (node (node (node (lf 79790579942186610048679940) (lf 3244301) (lf 8191210140623480274976) (lf 79790579942186610048679940)) (node (lf 10625756950164884619280) (lf 15436177510) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13758931139) (lf 9150611975841031946284) (lf 13758931139) (lf 13758931139)) (node (lf 69825498701855) (lf 6493992579054663139336) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 3288473613) (lf 3440955) (lf 7969849220534656024624) (lf 3288473613)) (node (lf 8486322024707295297670) (lf 131951596797976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 1035927978309894198) (lf 42336231399437) (lf 42336231399437)) (node (lf 61029808365639) (lf 6125039685380314759180) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7822230220957683957892) (lf 3424615) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 918820091930968092) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 16644030584) (lf 6107619411) (lf 6107619411)) (node (lf 69826438291535) (lf 7453340371076686266388) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 85232590831888008332066826) (lf 954848892238331932) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3691421737) (lf 16643981352) (lf 3691421737) (lf 3691421737)) (node (lf 66526963769431) (lf 9150621011627589025888) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800663) (lf 8781587010278994346006) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 1106053) (lf 1007709) (lf 7231889373497756303386) (lf 1106053)) (node (lf 103914654638235) (lf 11543863340) (lf 103914654638235) (lf 103914654638235)) (node (lf 4094124085) (lf 123151745499176) (lf 4094124085) (lf 4094124085)) (node (lf 15101272277) (lf 1103478676735262756) (lf 15101272277) (lf 15101272277))) (node (node (lf 80999653353768227677749252) (lf 3277083) (lf 7969741127546529169444) (lf 80999653353768227677749252)) (node (lf 11476967587) (lf 1035945571099918422) (lf 11476967587) (lf 11476967587)) (node (lf 12027664488512300269574) (lf 125356405981236) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 53332555800657) (lf 7674728314962298044424) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1543675923) (lf 3375437) (lf 8781623061066245931070) (lf 1543675923)) (node (lf 783720904639398026) (lf 83571340165144) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 116561923440716) (lf 6376005711) (lf 6376005711)) (node (lf 135805189808295) (lf 8781415867995595816972) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7895918115861830975622) (lf 3424633) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3691421747) (lf 8855446047466539712540) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530389) (lf 8265105231896812109908) (lf 119311307530389) (lf 119311307530389)) (node (lf 17248952559) (lf 7969714098252183502870) (lf 17248952559) (lf 17248952559)))) (node (node (node (lf 1409359877) (lf 1153055660864929980) (lf 7674728324857902694426) (lf 1409359877)) (node (lf 2214846491) (lf 12214951990) (lf 2214846491) (lf 2214846491)) (node (lf 11732696719070564040734) (lf 8855247897879028072492) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 104576584816600607743361050) (lf 7231754255613330292744) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 253969) (lf 3260711) (lf 7231979452087373643814) (lf 253969)) (node (lf 125905692565667) (lf 819738698689347608) (lf 125905692565667) (lf 125905692565667)) (node (lf 13356277897) (lf 9150548929844295155764) (lf 13356277897) (lf 13356277897)) (node (lf 9445746397716005191840) (lf 7305577262904345001996) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1220629) (lf 3359063) (lf 8191327255104513048646) (lf 1220629)) (node (lf 103915460059277) (lf 8264916049926136627228) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714439) (lf 14228111444) (lf 16040714439) (lf 16040714439)) (node (lf 16040878251) (lf 8781559983183671934988) (lf 16040878251) (lf 16040878251))) (node (node (lf 1677893641) (lf 3441023) (lf 1677893641) (lf 1677893641)) (node (lf 3557072917) (lf 954862082686615592) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215151174) (lf 9150621005030519259220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 811091) (lf 7010528442413815775254) (lf 811091) (lf 811091)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 7010510433512864399392) (lf 11074183301)) (node (lf 14966579355) (lf 737287) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 11543756844) (lf 15235326147) (lf 15235326147)) (node (lf 14832804045) (lf 8191029983444245594120) (lf 14832804045) (lf 14832804045))) (node (node (lf 1433739) (lf 3260721) (lf 8781505956480817807402) (lf 1433739)) (node (lf 88859811084653856798556166) (lf 810731501850624024) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1777801) (lf 123157516910646) (lf 1777801) (lf 1777801)) (node (lf 59930162520101) (lf 8781325796003048243212) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 117108525703317) (lf 3408225) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 1116978477548388380) (lf 7449485359) (lf 7449485359)) (node (lf 16174948557) (lf 131956428636256) (lf 16174948557) (lf 16174948557)) (node (lf 1941733) (lf 7453178241490100633620) (lf 1941733) (lf 1941733))) (node (node (lf 7969714099905612644488) (lf 954846692946640920) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015642841255) (lf 117653516009512) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653068439) (lf 1117010363788755030) (lf 135804653068439) (lf 135804653068439)) (node (lf 958549) (lf 7453367393773962166294) (lf 958549) (lf 958549)))) (node (node (node (lf 9740061028098951421958) (lf 3162383) (lf 7969876233336327274528) (lf 9740061028098951421958)) (node (lf 123705863954585) (lf 16107266160) (lf 123705863954585) (lf 123705863954585)) (node (lf 125907840311491) (lf 100067638165556) (lf 125907840311491) (lf 125907840311491)) (node (lf 105785658228184424664121374) (lf 6494001586253917896712) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 5435957257) (lf 3244351) (lf 8191246178216592326704) (lf 5435957257)) (node (lf 3288670247) (lf 8265060162915189489688) (lf 3288670247) (lf 3288670247)) (node (lf 100344827939109294114947084) (lf 737338) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13208400238163494748198) (lf 7674566187574735667212) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 47832447000599) (lf 3260783) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040583343) (lf 8265096193911231774748) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 1008918473160212556) (lf 14295916739) (lf 14295916739)) (node (lf 110621361578709332299202606) (lf 7674755343157132083220) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 711654513434574986) (lf 1105960) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8120623145) (lf 112156226453544) (lf 8120623145) (lf 8120623145)) (node (lf 53332287332377) (lf 1117015861346893920) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712130791) (lf 6051252716781923729434) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 1597573) (lf 892989) (lf 8191120065332397817882) (lf 1597573)) (node (lf 88521223348365) (lf 1080958476085461003) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094074909) (lf 1117015860944044072) (lf 4094074909) (lf 4094074909)) (node (lf 14564368537) (lf 999895882152001584) (lf 14564368537) (lf 14564368537))) (node (node (lf 95118293082253) (lf 3522845) (lf 7010555471708161441828) (lf 95118293082253)) (node (lf 12013854883) (lf 123151745499147) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 12080627764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 12986944728738600517712) (lf 7969930263337716285448) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 5570224147) (lf 3178833) (lf 7969903274725300846660) (lf 5570224147)) (node (lf 24741897609229) (lf 1116976278928293912) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 125358016593996) (lf 7449731147) (lf 7449731147)) (node (lf 1892581) (lf 7969786150348663422988) (lf 1892581) (lf 1892581))) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (node (lf 3959840787) (lf 9150666010240467468316) (lf 3959840787) (lf 3959840787)) (node (lf 9003002018649834406084) (lf 9150548947436481200212) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175177937) (lf 6272631657866327261206) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 2483134469) (lf 14093884496544902398014) (lf 7969885237237047148570) (lf 2483134469)) (node (lf 2080595991) (lf 1026920779927552054) (lf 2080595991) (lf 2080595991)) (node (lf 12819284126) (lf 11543199788) (lf 12819284126) (lf 12819284126)) (node (lf 6241869909) (lf 5534689829625983565832) (lf 6241869909) (lf 6241869909))) (node (node (lf 385035) (lf 3195179) (lf 8781505954281794551846) (lf 385035)) (node (lf 125905692565637) (lf 963853888912687128) (lf 125905692565637) (lf 125905692565637)) (node (lf 1777863) (lf 1116991671688183860) (lf 1777863) (lf 1777863)) (node (lf 1859683) (lf 8191020978444014092300) (lf 1859683) (lf 1859683))) (node (node (lf 46732801155093) (lf 3277145) (lf 8781587038866296668234) (lf 46732801155093)) (node (lf 103915728511117) (lf 7822230220953321111580) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192783) (lf 126458199326806) (lf 62128917192783) (lf 62128917192783)) (node (lf 130857723248810) (lf 8191327223218675843084) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 48930482233353) (lf 9060024331) (lf 48930482233353) (lf 48930482233353)) (node (lf 1098981675319574692) (lf 1026919677798285352) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 119311441748167) (lf 1080981565830021206) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023669) (lf 7010555464011580047382) (lf 2023669) (lf 2023669)))) (node (node (node (lf 188423) (lf 3178761) (lf 7231916398394055458848) (lf 188423)) (node (lf 1318945) (lf 15033491552) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 9150503889449974857772) (lf 14161633475) (lf 14161633475)) (node (lf 1826911) (lf 7453178234893030866952) (lf 1826911) (lf 1826911))) (node (node (lf 1695879) (lf 3473717) (lf 8781541985277836836906) (lf 1695879)) (node (lf 100617059360931) (lf 954846689523875864) (lf 100617059360931) (lf 100617059360931)) (node (lf 12175202411205714526218) (lf 136351656640566) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13134604253569890156580) (lf 7010456379322219577356) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 99516339626117) (lf 3539297) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228243495) (lf 10469720092) (lf 4228243495) (lf 4228243495)) (node (lf 16175079633) (lf 131956697071716) (lf 16175079633) (lf 16175079633)) (node (lf 16175177901) (lf 7010483405318030360596) (lf 16175177901) (lf 16175177901))) (node (node (lf 972865490711117960) (lf 1026904284635267083) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 135802505322647) (lf 13690830888) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571222) (lf 1117015860944044122) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007253) (lf 7674737329858134196246) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1138699) (lf 3293455) (lf 8781541979780278698016) (lf 1138699)) (node (lf 123705863905425) (lf 16644137080) (lf 123705863905425) (lf 123705863905425)) (node (lf 13758931077) (lf 9150404814656219037748) (lf 13758931077) (lf 13758931077)) (node (lf 123710025162911) (lf 8191102041038283653128) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 9731940489) (lf 3547567) (lf 8781587024572645507120) (lf 9731940489)) (node (lf 26940786647049) (lf 954846689926742040) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082829) (lf 16107044922) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577847527) (lf 7453223273088327909388) (lf 16577847527) (lf 16577847527))) (node (node (lf 84023517546404981246148614) (lf 3375473) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 91882494582086001678942224) (lf 9150539909450900865052) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 963886882651390098) (lf 112158642487372) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16175194287) (lf 8781623037976501747732) (lf 16175194287) (lf 16175194287))) (node (node (lf 1286173) (lf 116557292929064) (lf 1286173) (lf 1286173)) (node (lf 8120606745) (lf 1117004865827602472) (lf 8120606745) (lf 8120606745)) (node (lf 12691900407449987498008) (lf 999873891919446024) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16577781943) (lf 7305631313796454940698) (lf 16577781943) (lf 16577781943)))))))
set_option maxRecDepth 524288 in
private def p42537 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x254445c82d5001e0014908524d80ba219c448924ca46f48dc16d48f992f223e2959c7a707194866064921904dd4ac618c8388a44b005406492251099230e4a888c2a55f019c12d85c5032d243647e890ca55b1e6c1c8486b90d6032243cc879019145f6064854922fa21da955d27304d54aa602b92a7852a0b0a952c86310dd0c1e2068306a54718f42b786610c654a863308deca3eb01a48fa529f84aa488294ec085060d4a6e4da88ed934e23b294cc05d01e608e4135817b252f490c45152958aa21af2439c8c312a221ca92bc08902060cec92b485592a22152949c36705cd4a464118995134e2692924c0cf01b64922947c7670e31217642e8932a3eb0d9c8fa528d936a25164d38944932f26644cb487f90fe0322496c93d12ba26ea468c9a7125922f646888bc907f1fbc334883ea517094c0fe528986ee1102943c39b085a10428fdc10123f526c64d989b123bd221644289a110c148ae083922aa50b14b407352838a721a1a42cc0ff10b14a060929214a4ff0c2493ec0c9244a22fa93dc99f117949e635385e0a4ef0a4c37882dca4eb264445a52739146218e4c88862a4e306a4135526f80be0324920818291d726cc47546af821e1abc144526d81c61112436c9a110d947fe8ff837ea2d71ef4411916b131149ae933883ea4d31f4c8ef9267904645ac4d85265a2ae2582931c6dd24171ef49058960a4af014c055523f934222fa91bd23f116922c60309256813308dc10180c9013221ae43b899f10d5216604480490155215e48680c910b22202425c8b11172212c42b885f121648da930c87b01912146064887710f6212c428885f120e48de91b8072a4bf112492ec0c9093221ec92dc991120d496645c89511215495e14982d6a4ab113424c5253889a16d424f5251835e48ca927c11b2479223602f80f5060606bc064887710f6212c428885f111a4936037800302f548ee07e8519247548e691c80c891a72684469524b849e1102924c04b00f9491e047852701cd491692080c8a47b48f4064524393222232920c88d247f264443d523d90fa46ac0bd523b81921e2c91cc87f0702236642b88d8a46f001c24c51fb8112087c8fd4889933e222291ac05f007203cc0d4923380de47f606491fd10bd225e4bc8896a4630954220522f86de1102906d20d116148b611f817aa457072c03e5229933e22c2913c06500f922564d08894a3e7033c8f94903933e240a912c9a110f1488e127922186d2110290fc08506a203e490d5209a41221fa90ec06105ee0b5413588b1133e228290dc26b019248668fe88a0a42f0dcc22041f9811607e290ac25523d5484e0918194911f223c4bc88b6a42305ec037920f911248364cf885ea41726cc4c4520985aa481e42b88b8a40b0dcc1f442cb9172032442b887e858b0b1400e82ca83fb022c0fe520385260b52468c84b11a20df20fec12b03f948061be91ff819223448fec99f10ed47ee02880aaa3f3033c0688444a3ef01a41b991f5852a0b9a4c2c06906e60a54174485b90b626128f9c0d1088147c63f2883d23df456440351ed803e00bc16151eb811607f221fc5350d1510f621f80e1087947a63ef847b0cae167a407c7df0c0e203a8f3c29f05421f4242ec85d1339479632482670d41478e0c683e88143028428751e183ce082a8efc7e52339236e4d388daa3bb10940aa91db8fc20e841e051d981ca1a228e7c8230d46473c4d251d78ff647228eac2990061474e02982c6a3a31fc441f51cf934e255a8e6c27902ae08b28e5c7df0aea182432c81570b414676408883e91bb208c8ce88dca3931f6c407498d931a1ef244dc89b125f266449751c79296257447849439366250a8e2c9431366264a8e1c10d071124de4d98936a383266446e51bf86de0c5a8dec81110761e3c4d889b312fd46ee40391b98d3e25664cb899912b10cc614b8331062d46de2ea85cd026946d6032810900f9178e22c85e2a36707140918166a363033c0698686a35f14d412d85d50d0523d64cf88f48507034c0718282a35b24248d5c979111d46a637d87050fa1469e1288686a34b036406f8030a3471d248d0c7d50dc6467e4118965233b26644d4429985320a6c3e8519b8ff21a028ccc107049a072c14051978a72039a8cac1290afd464e329850aa3231f143e585dea31f14ac8c6c2510d05462e016845508ae05bc1dd87d0a31307148c3c12302d14616329850e8517033406d8286850b0a2c0678284a3070e448c0c0e1050d45fe481917d933e247a8bdc149056a00c28bcc36b0f09178e047852f09cd17762f187c70bb91a1625885dc89fb023c22984fc8d031a140718680a2ef094435591758a561a1a27ec4fd0a4e139a8b9c2c1057200c22dec5cf0b7a07628b8c65b084e20da8b7c65b106d45b63188823128645ae4d989a2a2d30a7418b4963934e258a191c32322cf208c4658987135545963e1876522c7194c41b51618f9e1f1c129825507cd19ce40986730c72147c41d515f8e2a453a8aec63d0c65456e2a8856101cd45664c99157936626c20fbc13303ed36766ce8daf0bd637226cec5ef0bea36728aacb67083633fa8a9c42118a545462bb85790061446688c910b0de242f28a7c29d06da0bba8a6c63d102619842b7863089eb1d2c32384f4a297452c1fb8cd30bde335a8a5cbe30bde2f9a403c7d3100d) (q (ReplayFast.packedGroup 6 0x4af60d4922ca56f0b54903886700e54ad610f9338a50f067c96543eb832e20041f243e387c61f241f55259a4b2126293bc86300e549ae29292b4a43b03e490e407780ba01da45ec351117921ae040886a85970184165523780c248da934c81124d502660768098a31701648c552538a364c02425c063109548d611c9234a2f705648bd4307810a0c1a8f8c0f70a89474628b92b6a3070d541c1515d810e4bea33dc5250cf5454e1af92e69367018c93b49af8a3a494a4d6c81124d126ae0869182935308e499549a780d64c4a4d1c23925ad268611c92bc933f145496e499981024b7a4c8c815250d263640891f0930f20448e8407380ba01ca037c05d00dd01d602e80748c73204c31c4635902618d2318c8130c611b7e3ea86de8dc31f5437041ed810607b216ac06105a9026e040809a8613021418441ef810607ba0f8c08303e1126e031849a8933018c24c40978102025a26fc08709bd125e0318496893f018c24f449d80c6127216cc06105b10b7603082dc85af018416b42db80c20b6a0c1c05f030505f602f817c82ff017c0bf418180be06020bdc05f02f5137604384dc813b020404e44f58a8213d21dcc7d9077116563eb85948b271f5c2c945918fae1642186c0850619138604384e09077204441d440f902a103a31bc8130c6d18ce409863292fb204c8ae4413902a104a208c8150821163e3eb858e907b204441e484190222102185c085061525ee8a98b668dc71f5437146db8faa1b6a36ec7d50db901f6033807c92f326644c64121933204824b7c99912dd24ee4cc893a91c726644714965933225924b9c9a71345213e4c8884e91cf264447348ad932222b24aec99f2599243e4cf897291ff267c48748f391fe23ca470c8ff11c1233e47f88ce913f23fc44f495b92ba256a4a5c95d129524f64ae893c92672574499491b92ba246a44ec95d113925c64c389709233261c48c4967930e259a429c9b310a525ae4d9896a91fb23f44be495391fa254a4a0c8fd128124a647e892892a325444bd48af92a222ba4a7c979129d24fe4bc893e91d325e447448a592f22292426c9a1109924064d08900915726844554823935e208a4d2c9ad1045268e4d28822931f268c41149899356208a441c9a910451ef64c787bc90a726243de41219106048200ac8530029213e4278014909b213400a52ab81e601749555343881a09041ad8434a5f3018497c522d8236017c91651cd8cb247329a0c0ff0092489a949c06925254a8e40992a2907f204441f522b80ca48aa407c7f9101d46fe04691be8663023419844e7811e139a059c089016502be04480ae87871f841e143c58fc20f128afc06922bd0b9e03482e685df01a417742eb80d20baa174c06905d10bb603482ec862f023418b5169811a45a22d0c7df0b41065603381948337019c0cd419d80ce0672056c089015902ae04480aa81630224058419980ce06620cbc067032d1bae3ee86ea8b4f1f7c2d345a38fbe168a2cfc7df0b3d16963ef85a487831f841e043c78fc20f1a1dfc7e1077d07de04581f683eb022c0fa41fb811607ea8a7c069229d4cfe1bb9284917b22f4184533d837e09b2955d2ab00dd484e1268067038a484a03bc69d00ed4cee36880309197261c465533982020a02115c067049a072c0ca4229845620d4114533788461d941a248d386aa03e41be48bf91a622fa99ac7650a094b1e3548284895f01ac25752c184a21a2a901c2f9240523de92188f691f7254447d520381ea4b1a45ac35f00c2090496088b524054cce11f9211879e484245ac8b5132223da633c66918cd245647e8914a36b01348da407d809601f2998c5570a094cbe1e782f7178d22e626b81d890ab005442a88b8a65b095c0fc532b822e06840bd53298116095c988532780d20dd438182eca64b09340735323852a0b1a990c4ab0bc14c7e084931d86ce0e4293ed27d06194c6e9758288a63333fc6b6842d19b94bc629a871890fb018497840c990fa032298bc3f71a014c5631286bca627044429480e6a6230444987c52b01cd21ae435809aa61b157c35e407d838e01f2985c36b25594c263c58546a60f1aa42f05305810a49ba981c90310bd4c0602e808710ae495297fc5a90d154bf694b826ea5f711342705237a46e032297cc35924054bde08892f2a5eb2414488c9a112214bce046836501cd4bc61e582dca4830bec43bc05d019221dc4cf885f00e600141654907870e039a33dc8390cf521ee064924102f901c6064887710f6267c4c8885f120e01c40038496a2ff45fc2a452ef80d20d9c073407780ee49cc13752e78482020c97352ed81a603941c452eb8d1a1522974c3d324214b9e08d83d324dd4b962ac80e6a5c7034c1c852e18792111296fc03501354956289805d24a94b7602e8498a5b7032443b899f123e151a904d20901914b6602e800700e1220644080c8a5af01740d4817ca5ab1c8c1c852d3819e03841c4517d8d2a45f2968c8631245214602e8850a59f215c24e529983524a62966c87701914b2e02e8076a593032443b899f10be01ca165c2cb05ad4b1e0d792109317269c4c587bca58b1e9c1c852c380ba0bd401c806ea583103421a52bf90c6235295ec1a901e60be41a99210a577017403852b980ba00ec03852b78d2a152295ac0cf01c220e43bb924d8f0e0e42908c05d249a) (ReplayFast.packedGroup 6 0x3232405c8210cb2196c6478c8d287e324a377c7c9082a509c1e08d0319061bbc67c884528511bbe20e8c3f083e2d443fd8ccd072e1fe467a87f719fa207c20a87e30f7e1f1c33486ef107626d44dd88d1128a256c40c881b106e202c2d08cf3076a513240dc75f0eca33fca228cf090332084a2146ef8ff233d4334881b103210543f187c50f7e1d9c3b48cff10861d7c39e883709b619646798cf70ad217a48a6894712761bbc4bc54438cb2196c6798cf119ee50fe2b485e90b1e4534275869ea8531f2420a94270782320c20e8c3f083e2d4468187f719fa1efc32a88370ebe33fc3b488452851509e3fc87e3026e509ca218d03288e50fc20f8b5119ea33fc0ab876919e6513467c88452891513641094390cd224aca25d15710755126a1394431a06511ca1f8cff0ed250a620f8b51103e1f8c313865504f650a435e865f0a7a46f2a1fd43f2886320aa23d43f2886320c42194431a06509c09b87fb0ff2208440d8819082a1f8c3df841f083a2d4461f8ccd19ea055c3af839719e620dc2b4865519ee33e433094390bd224ac8ab893710a620ec377c6ef0b6d51163b49444a88750fca219426a88b15048de54438832105c20d81370ff61fe4410881f082a1f8c3df8c2f18ee2cec64f8c91085a055c647942b192a189c422865504f620dc35b86bd0ebe197c29e8c9b28831da48de543fa84e1fec3fc84150fc61f24a12815d077e0a9ca1f841b08322d6c5a48b5d16660e6c2b482bd285a2d8aa1fcb51054e207c2108ccd1a0630fc15e8bd519f60b44360943b12c225ac37a87690e5a4552498c93112ce50eaa1ec3cd1f5d50ee36086dca87315a42f48590a86f1bd44b58960a85715a4a155435936a1b044b186dca85b207c40d881924c71b0493154278fee10543e49427083650b4a128b64a86719a441f94318d4250be4ad89baa85b105c64c542b8bd220fc2c8892f136d50a631386550d6d509e3fb8cfca84b05541e054238ca220daa10c6510b3d05c609281f482d705c400d816aa83f11ec2d354058e9e5012a0ec3710661506e3aa8836a8331f1c8e45417908620daa0ac98910b61e4aa09c105015d50463e686eaa81f24cc4d2540d8ff24722a05c91909f15026332863d0d41501e46889630db61edc2c7540588d213e231cc6710c71500e15e83c6a803121c2d253ff900217929fec3a127d54fee40083e6a7f312049fbc5750b454fd624085a6a61b211c98653f38aea16829f8c3a107854fbe30b859ea7db121c37553eb900206341f353e98d8a1cf29f3c89d13494f96400818d0c26177a9f1c801031a18242ef53e18cca18d29efc92f0b214f762a0874b09ed4f6e23286da82c305842d253d98d921b1c01846a58bea16442c7813708ca08cc287825f0a7a1a92483c385120d4f1631f93c4a7af09f413a80e6a7ab055c2d053d38282083a9e8c6170d6522664758898a79f263c1cc88eb08254a469488806a79b0e6420953c9810e02049e453cb82c60f1a9e4c54109ed4f1e295856301cd4f162b58636a7870184485925b240e498400582d6a783022408080e6a77f006c16153bd80aa02b221cc40d08714eee4368904a60712649818072a77314d412585cd03ee09f434153b784a2043c98749af80be16d44d791ad03054ed63f087dd05914ece365873c886b0d5443f88fb0869026e07784ef0082026a9d8c0ef09de010443553af8caa08ca9d6c03b093241ce98192ba9edf40b47b782071e453bd677a84f320e54eae79b86f11e554ea602480aca74f04ac11553a584a604ac0fa53a38eca14329d0c3cd02f51aee31286b58d7620a435a539f826207d29cec24507a605ea9cdc195033a17140ef5399824a092c10981f4a72f0b142129395858a0b1c1d183c0a6bb03c402084f301354cee3ab935ca413020c030835f0482482289ec24d051144b6369933a8e231c4428b852122551c4689e851522591c2e38587110fa14e4e32c883688bb117422d87d0a723243424b538f82d24e3621283bea4fb02141ad840d24f94e2e3298504a41b483416b538987a6045c97c888f02f54e1e17d92f889a7134c0ec52c3851e4b0c90682d4a70b0e841df52c582224b129a5c35926954e0e29a84aea70323741dc537f80ce0964073537d90d224a42a4537b84b606529bcc7590e854dde00d9226a6eb146496d537387964be2992c067264909ae13588a310c64aea9b8c0eb006a4aea0f6c40d048207b2438c09710e22294135519786d2097498848ad84ba465a159c291061222b4159536f8f0a4db63658742a6d718142ba91e8a6d31a742a253678892125a9b2c77d01cd4d8e091819ca67f0964033933ea6c300d410192aaa6bf004c24c534f8a724d3a8cbc377232d4d763628742a6b71d543a152d1a5a215129acc52b0d114d5e1e7922c8f4718fc318479f8f461e7c41b535392ba220442f890d26a54d5614c82c6a6a701cc0038496a52f1a4c2d7826d252e05f29a8c5b503054d3e1bb8784a69b1144257534b852648a497082d4a69316a437684aea68f481c43392caa68b112424c4347824606521a1c34710660d0a99cc74912e54cae11180aa8dc3467c370531390c64b2a980c1050a0602ba97dc75b069122f6042831b052222f2973c45708aa1f4296fc06f241e48b2456c8ad11814b7608381d10096489a96bc9a512b61a7a966c91b1349))) (q (ReplayFast.packedGroup 6 0x9407354eb80d20ba401380e6a9d326544b186daa9cf1f9c40354e58aea538e40087d0a9c318748f454df8fca201aa15c645285553764198831045e08b402880aea83b1b1499d941d0e79536e36283110e7d536640085daa9770e940a883c4a59b18f4332863089eb191c96684f4a6db109c3b280a9069129062398485006128be047808d26d9283ea5d8a41145e283aa6bc965130528be1f78a2ea9ab02240468763057a0d2aa69c621239148369068072a1270f3484954d1925624dc2dc4fb39fa60f2c7d954cf8c9a04f480650158ca64052a66c5552325532e15586e2a2d71b043ea916aa99318a48e44ecda9923b4c2758ecca99313b42778fd8a98f3f441e790bca98b113491254c38a824b5aa28d4510d415306308940ca97f188c8e4460d8c1a5032a5ec5550d7952e68ab883ca02b023c0448759202952d63db83c7026e164aa54c9330b1d529e32d850aa6c304dc12f81d8a4cf1d0c3a287550f09427e30f85a0a05b1d9c41e50158aaa142a46fc96711bd28b63fe93209457194430193f293e73d6c1018eaa93df0c7c18d8f1893cb3bf418e909e93b7276c15482af140d276e4f982ab1459272e2b58590938b27144f289cb0282276a4f2c13d027628aa4e2c9c513ca04fc4f7500d8ad217b42c8500b811202340458ed920160c748064f55806a01ba01ec03d004a03540ca8f5503393dbe37c87d09eab29fc06c80d7011e023430a940d1427209c4218a129de3262442d878e95131d7c1a44a638c2a503251cc98912ce1b6a01ec03d148e28e451b4a17a4ce20f24e0c08f011a1d2c3a4933b151100f651b94b513d6035406b843b138252d4523803d14b5279e4f39360807b106c1cd863b004a03540ca808f0112022c0f38edf205a1044477892f2976285c3288653007a294452581370ad613bc2c94a178112022c76f80d501960a1c5318ffd04123d540e4815d142e29424e0c02501aa06544e08613033927064e08a5a9cbb3dc41038f2493cf529c7af82071de1270606a8025033a279c9f994b5148e035c21d8a37007b009406a8195033e28e40b989eb03ce190c20d87eb0736023c044807f011a022c7b784111eaa405476f88ef11e200f410488e312963ff41ea8a51138246641ac856b1cba18cc54280eb2576147433a91fca6c352a47fe4a178c7a0224045856b0bea164480282091dcd279e06a80d70876279c047808d26c252ec2118a170ea24cec534536181aa00940ca89e7105652e24f3d361104e279a9b0d4b526c2009406a8195106e1d1ca5cd4b902ba52eaa5cca5b242604dca5a8a47146e27ac3e988150836190c528856b297a52e49ef54bd8d6e2a1432f842d13594d8601280190fc21f7c0b749e793ce036406b808f011a298c4238a13a6de1d024f3c02501aa06540e39213296a291c4f3815d142628da51fc6650c65284e5098a5a947b40bc83682031e49284e0cf8a13147310b45424a138112284c0f581e713de17d48368f251d220fdc9b04a138d1a022ca5c902e93cf289c06a8025033a52d400c816f0aea167c09b8a4713ce0fcc51e49e78fa618f41f98399082e2054044808d13ce079c23d8481147228fc3a789a5110622748e0820f07720254153834b142552d601280d5032a52d4a5e8089011620c4419822f242608c2a5ec08f011a52ec212815507821f343a154bb946e0fcc51354b994c617d452854b5804a03540ca94b5033a52ec41594b8a977009406a8195296a0674044808b297a484ca5d8230a97b009406a8195296a0674044808b045e52ee41494b9a81a29faa5bc7670e81217642e8590a96b022404581c9039a08a2a59c979136d52c642d8988a7bf4f7c44154afa81e163aa56c7d3100e2654a55c96312e61ecc36e54a99eaa082476f54a78402080c75954a5840e3be2a51c36d053a0ba2a50d20f02f5527e1b39490a93b0154057549b8f5e1edc2db5499831a15d42cf84b50bc1525e475840ea92b25144ab86a0a92702141a8887ea9230a54174548fa826109c056548d8d12033c2b252f5a5ea1382a45c6a90d1152260888564a90f147c22686f1093d5216378849ca907021c28e895ca9030d7c1249260a8ff0bd414782b0a8fb05641e3547b8ba2116c257547983620602a3bc6910cf151d63f6883ca8e7043412780e6a8e30434a37c25101cd51b61b2832b28d70a5c18b5469805a510c8a88168a8cf041ca32c04d244d518e3a4943a936326c44c95461894600c2a2cc06728b1517e27684eb1d69266e42d899aa0e741cc24b545d9d7a06c4752528da51a18caa2dc7450eb2139aa2cc06b0bb9515e08781011d75515647e88c4a8a71c5417752a5a54a025aa28c95b1349513e046836f01cd51362f194498eb21cfa0a1c58b02864aea442c11702363a9a0a1c8850285511e09891ea90f7017c43d544580b600c2a21c6cd287f1ffc3e848bf86a20df445f929ca8530d44148831b0611509e3c58382a48b094c095819ca2b308e4922818087270e8421283c087170e4c068838a903745648ce48198cb602a411948098c4a1ada377d4270dde202420c841708361f2420a83c10f7e2cec6178c950caa2114405c75b106d202620a87fb284e1f241e086ef0836105c20c8c9f0ff21fdc40f87e30f7e32646488b3b18ee30bc334842d107e26d44dd88d1128a256c4058809106e1d7c3b28c9b288a) (q (ReplayFast.packedGroup 6 0xc9a4eec6230c4a2ab41ff89de919b23244188747010e0204042875b0eae2874552841d055e0c9c46388cd1286246c27c846508d22a3cac7859f1432187c55383ff13b9563e04180870ace18dc54f558b9062209c53086b30c2e293aac4c63514b128663118aa508d2187454744f7923213da464c8c90ec22922464ca67119228643b28a4891931f643a38081010a0abc20e8327119e562c3a3808501020abc20e83272b12232250cc7591431563615686dcab171ecc41146198c324722ac4c9650db9561e302859eab0b184c2ee558385561d44a1d558186ce0bb2abfc02b00360b22038c07100020034839551f86ce040ca8f532b82024caaabec29505d555ee3a486da85b3284416c545ba8b61cfaab8c44900760bec1e7957110be240c9148499018e0b6aabcd20f257555de3e783e8a54f0134953557583364d8c0ef5573820a02c2469c31b11a5542e508950aaae306bc03a556f851e0bcc16a556d8a7255ae12e8686a9e70a4ca795569882e2b52ab3c05702dd5596679841b16b5558e20d8b5c96df18fc326864b16dd529620f84211871397672e902e9dcf3b9ca529004aac33d1472a81a51c8d557e32885a09bfb1fcc3f487ef1bf955767a281b31c7f06ec71f555b82120e426c7cdb708d2363a952c035254910fe2e6843eaab3535c3c855578d3a1522aaac28f06be0b529d4c0ff2751554e0258123038e05a2aa8c32b0dd2553e14b82c6aa9b03c428c886aa3c3190c8f0554b8d9e00c28f7c7e523de20eaaa4c6450bea52b226ec44b09d61372aa3c35f079648da952c0eb254a01baaa2c13323d5550e0de80f300dd550638182ecaa7f14c4343551188465442a9ec7590da2139439e50c3821a0a04144838907221954213884721851186047806707c20f648f387d108c200c2a9dc29505dd50de36094630ed250da3e0c7c50f821f2c8f3953986ce0ba2a9bc055015554d672381af1e9954ce2f685f10be636c242bc08300c616b4121885726cd54c63a786daaa0f1bc4a83552f8cb608caa96c78d12e554ae32b85a4aa5318fc2b5858eaa4f1a9c3415493847203e443d529da53a230ca494871841203b443855258afe1f42773c20904023b9aa91c2472a4316d40be4223844620daa8fc33f0711547619980aaaa370214149884caa2f20041f655138cb24fcaa65c0db0042085c0fa549b8f961692a4cc3d313411bce3b486f2a8031f3c3e485e4a75b0a4c16548b186b222c2961c2f525854c0e4009498a193004424f50c38ebe20da74ec03f10d538ee74e84ef1c7542d6a4d86f2939718fc4e54e9b9212496c8d59261001205f2745c7cb0f8a17824f1c7e113c53a1e1ab80998106026273fc6c10db5399e1af92e89cb3003424f4e43911205ea720c5750cae5002717c7e5107538b63b280a90a1d280e5018e431c56080c7204a03940638bc1038e58940708241008e2c93a30abc3a886e28b6716cc4e885b301b603340108017033e0a245018e671ca618740b64e6794660fd44fb4a9b8c8a1a82508c013000a4c0a506c1371413097c0ea4a058ea2532a501c06700ca544a500c63d24d127fe3b188368b6716cca8b94588b67545c2d949fd8ad2163a2d9ca9b142201ac034806700ca3a8c7f890c7226e0bec29e806b00ca280c50085b309b21cb4395872508ca28345028a090a821d2436089fd0db611ec4b489ff126619142c74a9b942214f4035806700ca2a6c50195170bba28042f489ff09b21cb423d8a0d0a8227f2729c7fb1ccd2a6e06e80cd00d20194a8b8e531cfe0c0c54d4e5381ba033403282fb05ee3a2c396839095371cb41c890b4953311249d64a9785e20bd47444a3b80d6019c2ba85e09423394c06e80db00d601a403380652a2e17745088ea31cae39fc74d83cf0b6228ec54ac44107c528460338e5300d6545c2ee80df01ba033403490c92392210c392872b07221e1454a8a971422282417d83032169284603580691532430c7438a110ed2283254cc06900ce1bc486385b11f612a5e0358067229244ec2d88ff4952b2a5c54d8a99152a54663f69518a193394ca8b87f700ce01ac2ee80df01ba01a4396951b0f0a0bec86390c31f6243242d88a9715361da454c551b8fee1f8c396872b142228345048a052a331da43a491bcaa2f037c06d86869c9706cc72555139e8a544c0da9515835638faa89c0671e8a0194a25ce4b034a390a7a2c1bd036e06bc7a2516f85ba223c0c149d18c5227424aad44b12a92066213881893c710948b749c393c6270a729c62909a2036c06682891ca62742a88c763057a50441df4e6780d2019c1d083e89ca7019c03295111ca606ac7335511837a06bc7ca550f80d2543c18183012121543e03480651cee0bf4735550d88460b1a743c06b00ca0bdc17d8e86a5b3219448492d9092d48460d79210aa17212c16b5509851e541e1b082d6aa0b19642cf5277a4ee248aa81c6cb0e8954063849490865f0db419787550719140628094ff88a6139a90dc23b243503be1ab80ef24c153f68f382e683e318bc0f854fb847e046c0c154f988c21f42a7bc0cd0196114c02c8030a9eb07140cb54f386b20b72a78c12f0ba20672a77c245030528a630586b328b2456a4f6c427045e4ebc4ebc12523d5272617183e49387270c4eb81411391278e51489e3027e27b2514c13d027628a2a76c067032e) (ReplayFast.packedGroup 6 0xabc62a5683883a3152b40c7ff0d9e1f42b3fc051020602aab3ec6710cca372a936c0e524d936166c28b430c8632ea6c2c63d0c922d026bfcd850c7a191c6bf4de187e60ffc56d4d859b0a19046f04d4787fa0ffc55d4d1dacfa34743208d46acfb18f43238d1a97530abc5d4567b96be18f45b052918fa64a426e2c6711b8959e632186491a8d59c6b388d58acef0ffc57556758ffa1f42b39c3f918ed59c63248b68acdf59bc5b98647173159be32786491b0559aeb358d1d2cdb193c5b0566b8c8e19245ac51b9a372537ab34c3fd17c1599e3a88972a95352a44b456658ad6598e2b48dc0acc30abc1568ba2ac5b58b459d5641883e5902b1fc64d2c7d028632d80a0acbf107415791a0acbb1d3c23494aeacb718fc3228d46acb315aca57565788d2501a6bbc63f0c9619146bb55f7993e57dc6b75655820202aab29c3fd174559461fe8be8ac73194cb1c564f8abe1aeab26c9891106259c8e0964b87721ee436e45958b2a25a2b24c6691075591e1cb87f510a559163ff83e8953719a454d564381c20a02a57c7d7295d590620e8b32ac7f19145b055d5abaa0ee2b1ec801031a177ab1dc3fb158d1ae62ad86b8ac73156c35956378ffa12ac2ed56358e5a3582b19c053016553e622f94f8ac6317ac2fa8dc4ac5f11a4a98562d884230bab15c88312ca54c2b14c41d188d589e47083b8ac4b227c1084327a2ce0c9a5bbc095134a246c27c4b719a5a19245ad4b6d96e258945b6864716ed5896324864f1ae52dc632586450c9a2dc2b10c05301592dbe5b79620ac472dfc3278d74ac43345c3278b5aabeb34d4afa8c8eac3f0ab45f7559bab362ceab0ec3fd17cd586e08280ac8b2b24cc2ca561987e63382b0bc53d0d65585663b83f71765584e1fe8bdeac23149c29987a8ac1f157c359540fa81e1652b06c66928a1467e8cf86dcac170ddc3d45609923a2912b03c83915055816268859eac071fbc3389268ac0350bc34f54f5a9ea2d8a4acc6a112b2201a6ddc6691b75058632b848902c157fe53d83f3146557f620b8cfeabf7105c68055f987fa2f92afbc3fd17e157d61f98cd0abe70fcc66a55f188fa2ab2af7c7db108a20daaf4d5e90d4157b62bd8030abd70634ac255e984be04dc40c55e78a7a2ab2352c65b132a2674468895b0d4953969cd94e4abcb1ff42ed55e38ff2176aaf0c2f30de9482e90586deabbf164caeec93312d1574eae98c9cabb715f401855d98f961f142ed55d78ed22632aeac7bb0b21574e20f8b68aba34f9c10855cf8d821d2451c55cd8fda1da441d55cba8c61e4417886f4ab931fe430885daab8f04441c855c5883e2d9aae1c35f13dd365633286691b2957062b592cca38b15ac96685f5238a537aadfc57d0fa156f626586b29b8f19c46e355bb82460fa2adcc5570a1d56de07e92daab6b47044a354178fb6505aad9c01f059156c642386b88f7f1efc41b55af97aa0fdc66655adaaea07729e6c417279956ae0708288953720fca178a9aab5317ac2c895a792662674a6f55a582e616e2ad1c5550c461acaad0d37f03b1567e4ce8806ab3b016c287559b87e62d22245c48b2b330afc37555978fa61f5c65855958ed251d2ac9c24b0501564612580e6ab1f11f4375515980be4562ac6c76923dd562e4088973132a537aac4c749104555461fe8b22aa37265440354f584ce2baaa72cc8308362ceaa6dc1d9099a075257ec5ef15f9535623f850ea91f10b44c8929b10794f3e20b8815279d4e6e20b841f16a127b632a89eca667096c9cd5297847a4a5a93ec24124f94b6617d933280ef03dc03b48578a42215a379c7ed0de5484607b92d893df0bec90849e593de2792077c08101dd509e07e9426a9030184a40533d81e64cf2a46c52b291951de28b9476a607182498149af848e26ba21cc35b08714e261229388a4070d4c901525381ee494aa45c7492b19478620d91e0a27b043489e548580c2546aa0ec833283907c612181f0a8ff1f7ca725473807251faa29c523290950e61b49472a84b0944a4552b382224aca9d0c245274118e62b78638a7c318f49f053c98e964f22183c35b060d474607d91d0a30703e48c153ef8a36457233dc2490cf526ce1ae89b2a7d319449f7516980b6554226ec51309b938b612b953e955f095c0fa4aad8cb638b2555c75b29b52a9e12694f4954b1094a124aa186ea514a547c64528712886082948e9353017c4d4499981d6266248ec4171239287e3ab93e8943b095caa247c18dfa1f0250dc42329a91836422860c83ef095c0fb49df86da45a227bc75509ee1d5c5558a250eb6287c15780810e8e021450f841d064e233c3ec8aa11026208a141c1cd05052776378950a923b020c04293cc919b20c441393d0918f14e41b880e689ef289446384f69193150434f48c7919a197c3a38083010e1d6c3ab88c9118e250cac448cd8eb6277a27bc4f71449232604080851436285227bc8c90fb21d1c0438081123a1d6c3ab89dd13be262427b89df0fb21d1c466898893bf107450a49dd9022204c55148cd919a20c4413853d0d6623243a380870102246427c958b08d2277248ec8c90e8e4f2448b891d1232250c467875b13bd286e19382af14cd277e3a38a1b083a1d5c4ef4a1b8106021c51093e11435277e3ec89891022277a50cc7d9102a105c4c449df810202145108aaf055e)))) (q (q (ReplayFast.packedGroup 6 0x478ab54c3a1288556fe3bf97b90f51343e40988151a1d432e23c85770b49428e3bd873ea13b1ff4adf509b905608ca84cd0991b62191c6ba50998c8a192c6c14eff9dfe428c18e909a93cb27948658f0b0642426278fc0cb01aa5aa2229c08f08a53c0678090d11e3e0c7c8534f019e020c6c1908f129e033c0418e909caf77311c3228c4caf730d941b5873eaf6f094c0cb57b5a3e60da41c45535aa6a06dc0d28e54af67094c0958194a77f00ac9df445388a600c2388c51d0e215ec622f84e6af5f1f3c1e057ad87d20f9412c8196adc31f74a7187dd2f225b82b99c0cf2e65565e3ec9596ae8737f4ba15793884a5e4abd5c18d23c64fecbd4c37305d1351e6a38ad508022ecab93d1dd07420faaa71c3a129c52ae62068ab8a5b306bc96c43eb87d60f8ab31d7272cc6369abc9d1732f165e4abd3c7ff2f0e1f42bd2c75306515e8e228978aaf435e145e3579f99225e761fe8be2af3759a46475799a1de42ac18d90d4af2f0fa409787d0af2b5e1c1f25793829a0f02bc8c8012b7d5e3e3a1877f062d5e360a68030af170e8c1d2803090371f94a6f842b1035485e12e9216af0f0e9cbc34a9580d2037454a530180aa4c02bc4c25b03b9172e2e585c10fa15e1e1d48030af0b10b45ea578386ea0ba2bc0cd01085a337a6cac6691b812c2e6ca8b0aa97752ec1e283a300615dfeb0e8c94ae935d34ba4577d900215f41d487d0829f19648a88031029e1682bbdc233046209cc8f557798152529abbbc18d07c55dd60aa83c6a79f1f3c1f24da195e635bc1ff8c9e962f1f649e74b1384f61ad2585cd970ce23682584cb09162619c45854b11962e1984588407180c601c2bb9cc9d17de0fec578577199be2fbc1fa8af0aedf33cc2168cd0aedb353c3328d58aed7238c4db576987e22ecabb3c6552bdd5d9609381290fa1339e3f28ce6aec7034c0718288aec30fec57953a38cb64e8abafd161045d5d76667842d19e15d6e1448228aeb30fdc519575787fa2fb2b0ed61d1ab15d56149927caea71904b014a9580ce036c54a49eda7ae039c04f89ecaea31d2c948574f8fce3742b0ac42d19055586aae956119395576aae9614ae9b5d342f5974d0bf22b92b29d653185d5d3669485f315c55d2e2b5863f2d8d5d2669a8d430bda2bc2ba3c9290a8d4dee2f0937b0bb5475e42291d6ae8b4b7426c57438fda373aba0c27b0d795cfe3e491c8ae7b2bcc2008bf0ae77189498657398c164c32b9bc2ab23415b1eb63898eae6b1fbc496883a99cf1fbc3f88ce6a51b1fbc338856f251a20eaa5ec8450c4652f2b99c0d30d155cc6422862723915cbe3fd94bf908a52fab96c9b510795caeb95863f0c8235d2b95cda70c9635f2b94c55526295c9e2b5856f1b3d5c9632c85a0a3a70a5c8e957238c7a35226ccc5ef1b31427e0ab909eae4318f46a7571f8ffa1f44aa5c6cd2a954cc63ae847b26615a06b408030ae3b1004574571b88ea1692496c92d0b715c663dd8632ae1b04dcb865717925222a2b39d67315a95c560b983e2ae2757e464957119bc23272b87c5e72e1b11942d35689adda5a22b85c60527e55c2623296a2ac33586464f51e39002478ab83c57b288557ceaf98c92a53b0d4494e57058bf217ac58554b9926e264a4bfd4b912fd5c0e3f7856f0ce24a348ce5701928a18cab7fcbf90c82305ab7ec96528c52ea61568ba89b53191431e8da8adf7181c9f95431a8624672b79c65b2de55be63968d5eadef1ec44be56a5ad4a327a4aac9550d4136fe33286691b7d319e3328c66adeb055c31085a0961319943348b08ad3b1994b4e56f38eba505ab78c41d189d3696322863d1b49368e322863d1b455bbe16886f4addb11ecb5152e58a964b92b75c02f0afd5ba622e84aeaa5311a4a9495dd0dc55b9e2ef85e10a6a1a1aa05d40b12915b960698688adc71d84ac756e18af645cab6fc40115c15b761fb8adaadb704bc0cc56d981c61592b6bc37b17c15b562fc8ae8ada7260c3c856d18af6128c23156cf86f62f92b66c37b0f215b2e2bd87d0ad9325fc3c756c7928618cab62c947125e54a2b61c6692b995b06a8b805504615afe30a8ae6ad7b3134b5dc37b17cd5a6623e8504a9cf25cc4da883a93375a644cd94e69aef1c7c6b34d719aee35c2b5cc56b12f9545e1168231020202ba6b9c18d2a2d35c66b986470c7a35c26b9cd730c823682b5bc7b1295d50fe3ee86c3287d28fe2b58a3ead6b11dc3755683ad063272b59d2130d095ac6322863f1bbd5abeaae956199be0fbc5f7555d87fa0fcc5e351cdaaba5582677c63d1b4d33063f287eb0fce33ba65cc65902ae4734a4e8230996732cc6608661197132ce33486651965444eb5791130d3a41bab57c6930d2241aab56d06d22221a5488a56ab8116022411843f1ad560fc41fd8bc6ad572b6c1f78abaad530a2411756a7845a08c408082889bc3378466f83f115e1530e32394c2ad231964b4855878aea561ab52c41d18ad493e02f924ead4719640ab96a18c3e169ab4fc7e528815a763348d38ad3715d4303859ead331da43c756978cd217bc8f7569583c218dab48c6212d2159664099658a3cb19a48f255e38aea578ab49c05101555a460ab85a6ad1f15bc318568d883a31426ddc6651b755a2e15782ad1755578e30395e2ad135a24320863d1b055a266ef86471af95a1e20e8b38ad0b) (q (ReplayFast.packedGroup 6 0x1fc4408842d0836285ac62c75b31871b2c39f56ef8fea5bba9c9c7df084e4e4ac5fc719317e0f5c3e858c186e610eac5fc37329f962f6bb28030b1771f7c1f283e904b25e5ca3f8196a80f501ca8d40b380a202cac5cc3a3077d62de32b84870b3d5f6ebed8030afcb14e4bf258b58a7214c49d958b398ae3144aca8c52b16320c4419822eb15f61b417f9872b15b15d4c55c801031a17828ddc7e90cc246ea496c7ef125a4672c54c5690fde20fc33485e91259629e30d85a6b14b20c441a8348b04b1964c125673809259cac51c05328254f8e2ba93e2b14328ac3288603313f01642cf589d885a0e6c20750a38d96428ac4dc6590b494e2e2ad938ab1331dec9d9589187966242bf5c08d06e25faac4bc20904023b6ac4ac7e10fa1624e6e78b1d0bda36dac48c35f05b54f3e3e393ceb11f35a467e842d19b5623614a83db06e60b9a4eec52313b9622e0758072b11308ec07d8880adef19948ab89432dee20eac43c6570b4d6216359810f0d6d620e3eb864d12e53d467a88eac9ebb3af47ac82031ec13d467a882031eb9620675a8ead1d6e148c147844920e561b601c986cb0ff00e495d4e55835606f40e08e54b0fb61f40df81a91f8961f672781ad1d1161ee08d817cb0f35d940b358778a6253fac3ac70305d161ce95f837c9c93392473081a91f0d61c61aa9218b0df08ec7c1586d85fe01bac35c44d0a361262724c1bf035a3922c34c6172abd619e097819cb0cb0e6c208586384b6066aa8ac1b504be3d14a8a5861810a020c76e585f8a32148c79648bf85220c6c45f48bd9d623aac45e8eaeb0bb08e497e817aa40302141a8831b24013e761e58f9c9f630f3c7d8585b884e1d6cbb3585987de3252b56c8450d7945d612d9174a227444cb56422b8456006c9155857853a0db41735855824649240ca5853b01a01340689226ad4f5a9c126822caf6f04acbdb58518a5e1164257584fa7861264c26c00d00260b2ac25cae504ce2d72c24cd5b15e6099c5b5584786d64b8c8bc58458a4a146434f4a4d8eae2932c21c5250ef161060918198b07f0dd4176583d8ffa12ac38c583b831a0772c1cc15d078d60de2898546b06b5e2c0188149078160ce328855f108e4f42ad4c5692b515ef61d097bd2f5552b63ea94ad0f5e1eb48cf583182ba187c2d1582f82c60e4aa59d4b3233960b629884e6b0571f3c3e485dead531f84b545829a86e0f2cc0e58278cae143ac12d1510b3d5846b08877d0e79608e3be873eb04320d42d0581f88560b341f2497192e226e2c0ed59524ca518ac0dc6251625606620d8972b02f03f428b9200b02b016c2295813a38e18cac08cbf1044b327c1f78ce084470894111530981fa4c2200ac44b008e0052964c05d2591603e8f382ea93e30234044834313e1603614a82e6a70f0f3c9c3580b8a424d9ac04c515300f16c49b3530f8216019412e930eb00b041c35e580388b2513436584aeabff02341b680e6a6a3146c226849685470c5c151873c94bf04ac5574143806e050a529c24726a113fe082852709fe02b400f84e6949b1b1439f481b81ea01ca36bc865257516ce36b82b289eb1d2c27a40df9036297c2d985ef0bea288c5298a4d1002037a506ca0d08560f8a506ca9b141a50aa40dc81b0b67297c53d85b30ff2600a40dca231036297c40295ff3007294c3348a80abff2004aff481b80d2019c51183f314660f8c40d8a80b0031cfc18293ccafff148c1479072affb136c39e53d58cb24f52464c647119151660f392a2a13f196484f411f823e045c2c850b98732105c2084fb1879a42e2135c0f304d527361e683cb1f61037e06f806700ca0fcc1ff89cd0c1207748d39458ac571b043a7962aaff71f343e283e890bb217440357f991a227f2ae5c6c10e9226d44db89b912c625bc42d95caafef526c37557758e2a5e0ab7ac2c9058e590621191da90ab0a3c42a9554ab47194cad154378fda50daa13c357284d10e61208438a4070f3c90147118cbe1c42851c75521454e8e05493a2ac7f1094bba54bd8ca652f2b16c6592de94cc632b933096e358fc5b85469ac8258b2245c76509154fb63b093eca793191c9e44d0f9022343a553c123154d49ae3fd9730a47b00bca34521d86c649aa908c05f247910d611d84349d370d4c90e450980be3a6a283c5091062141a839c6f124b2541a4d1c1a9242246ac4d18011000641cabfac04d23a9599e3ea9666afe71a7ca17919ca9571f54a5557f18c82220abf7c7e90be6201abf6c423106d5fae0879284ae0326540f39700afd3186caaf57e78abe1ea244dc6430ad604f42c8889b23c15f961b59470936326c4a6f57e38cca261abf0c73f13be1c6278fc08b01123c7abefc089011e1432beec19107d15f6ebc39790afb320046f057d7830a0fa2beac3f3146d58f60c6963d0f9e4feab88c7c70f9204d2b39c0ff015d3786b888de12ce5596631f9658afa71f343e283e6afa30f940c48440ae871f94ba157cf8e261f42be6c65f0d6d5f2e12e8440af93492c0ea57c788a25e1abe2c57923d55d3e917824f04aa08baad5c0d12b5559f612591ea9b2b59f46ca8ddead972004b654dfd9bfa5d3abb9cd472ee55f0e33492d6af83055c13d861b0d6e08a450e85a0af270b04bc956ddad8a2f1c1fc8abaad8b1004b6e5613ac263232ae0d6c52b815efe16197bd852a) (ReplayFast.packedGroup 6 0x3af475a835303660bdc1e784d51d766024484890b2356481c0bf800f05a948ae1bc90c91d82041c032849106ea1c0ca5182e905da524426b8eaf003a009c1d38eab06863af4913922b06363a9417e85b1174e177445693eaa19365443b392591d4a6554758931b033e43247568523020e133c75a93671212496c8d58923318201940bf8181110a08d4122824701163acc75f8373261e039c75d853132324c22864c3570a46652c37883cf05b622dc45d91ab121a43240bf5955b2a2148c2678eb526ce2424485925b2356481c4919955033e655c75683610de20f3c16e800f02fd655e2678eb532ae63061e483cd1d66093cc605957820e53ec0c08ea7046a02dc123808b25de3afc298852b263e3ae475d8787306d65562678107236a489c755801d32aa0d9c96a82e8b2ab124475682f331014c6e0839227020e133c75a99510a4601940268eab26363ab426b8ebd09aa4d9c75d890524b61e2c07e923f1246151c2a48f770d223afc12885312bfe654ea148eaea6370bc4c9d86f11216481ca845259a84e3b0408381cb099e09342488e0326363ac48da922b1d56006492c80e52185496603292ef25e63ab4c4092591d5d4c6e760852332a2041c0e584cf1d6a112424b925b124609343c580fd263565462d499531d4a0934ca859538b62653aca8c10703964ddc0cb594f89ae3af24bac0f700e51dd614a96f48cd7148c4cf9255093a1dd475c866b12ea3afaa2ac35d061251543b9594d835648b29d6c0852759635616d923724520004c6a594b85f238acca4c8d5284f135475d48d585ee651c46a9426b28f1bc4291925b24ea12640099506b28b03f41b082f913b947fe28d85151d723aec047930e85970d4c03082cb23fe0a341498319237e3aba906c00100164832ca1d2031d4965060ce94f1025a1c2a974cea528ba4ba2c9fc1fd1d4d297ec9f8eb3048209147538ea514be09f4716593f846a11024bac515327e25d4487925b123e1264984844909d261dc75a593f86ae1e2c28a87728eeb113475c84491d6a001c00683570f1603f428a806311024b6c49488fd09d21dcc3ba86ed0de23ab4c9f98771d7d64fe07e878b0a920d5c34888391d7a3acc26683731c56524496482ff1d5564f648f80fb236a073c75e95570f0e556a92cc4cf1d6a130c26a8eb730be1bc42249259010a0d8437889b30a460f241158ea9099e3ad4224806107ea135426b8ebb1d7a126434e80fb1212496c452926104e208f411b81ff1d7e297c753593b8de21124291849ea60f146407b83030f164df49654f6fa60e179237fc6ff1edd027e213809f046564e61df91db326f015c0b4593595c232341ff8d2498c31d443a78c60b26334dc6818d5111362daac8ed91d326230bac64c575319164ce6a985f51a5d64c6c8e84191905171e66c842d19f516fe2e385bf0fa164be61d8c3f085a315a2e9c5cd0ba6479ac96cf950d223e62725ce4b1cd206bc7cb4e4b8386392ac95d7811add64a6bc0976f0bea49c666b842d19f11bde36086f69f4334dc6ad85f51add3b2607992709d8b3b1418f831b1d913b16762831d1f41649e69a8b6902823272c92cc47189a17d462a59238bb21f42c90d78727f5647e0c985df9002177ac8ec41d082e30fac8dc65b0a0955a6ab48adc9eef64647bb84ef1d75646627984eb1d71645e1aa92c8a4ef03dc93b9836b22b06a40c059138e4663f2acfc5372b3d5dd63ee87e1052a0b22acfd7750e2a00bc257493d8b7224f4acf59118bd234d2c87c2390b620602aabc5152aad643608b9210b21701440b7590989d660dc490c921320f244426f5905879226cac81c05902dd60de2759836b2030224a62834ab1ff06140ed58fda946527c1a552358a4a48d2a63c87b0a12004424b49cd939a531ac7dc2770d6963e613b86b6b1ef545455d409980820262c7ac6450c922c9aa8acbe704ce2c8aa25cbb32cc22fa27a2cf452a2a512ab3ac5752ce963ce32a827b2e7563c60b184250cb25aaac77c1552d5563b6047808d26b563ae06a80cb050d63a62b485eb0b2163963b098e49ebb15ac09e85909dcf3b9c7ae4a07b1b6281ac73c6172619639632b84872fbd638e2409586b1c3194430b93f4aa0711ecbef54c58032009c164522593aa0ffc5135171832e0f9a7fbc089011a4bea7adc76522e13d3e047808d2a052a26044808d151127ce4f98f4e9ddb3bb47fb82071eb53bbe06b80d50881079628d94c483c7078c0f292249c6b081c7774e3381ae032c1c84e319c666384718831b1c69638618e831f1cdd499e06c80d7011e023493358df8aea180c2f0426d840609b2740d25b093139b647590b89c6738cc73683211d01507e30e941eacf71d7ca0b549b8cae121ca4d93ec9a0b2dfc3228b9896f319243228b7896ab2d54321863f16a52d565aa864d1a0959e6b3c967ab1bb14cc27358db811a023c99d55998ec61234acc58d98696040c05658d78d920adc9f6579da9461f0439f568b884219244b952bf831a184c0ec4cc3a57e509a635d79d1a8530d625385e09837045c0bf4bbd977a330c1558c3494535a2c63582a9183520b60c69560904b20b44128a2901cd635642f806eb1a7140c9de58d18d8228e2c67c2770cfe1ada514c67d145163365bf813f168d632e0ca802b05dd2c462b0827f0d792c265848b111635632630285deb18f))) (q (ReplayFast.packedGroup 6 0x1264484925b11f2498421b808310723a9c50e8ebeb347527ccd0c3011d55667e0869324b33b1d9c3c58eb10e121f04a51944cb103432475480fb0922135c2678ebd1d6a6204ccd95570f0e1e2c98f8eb0b337011c22480fb0a2a018c491892924b660249b384991d4a16a42d686ed1d7e528c12d8eaf010a0a441ae884f11020454cc1819cb333133c75a844907920dcc8ff810921923aa4cb181ab047201949b48eb9093224248d5818102f616d4442931f07123afc12b8531120d65462268498aadf4da475c5259879a3a92915c4c11d6d432608384c31d6e4324760922b26163ac2915d22b0a2a509a915c4cf1d6a48ac756931b32a24d9c92c890b1d4a481cab75997899e3ad2ab7c22b03960f24a33956f1d5512e625c8ebab32b16c40d98180b327130475e599181ca038441c8ebf0d121a3435586a71d523af40d6826e91fb0db4757808506ce3ac41ba8ec100be0d3c07280e101fa14643c5888111fa1ddc41c998f8d163afacc6c24500be0f4c8b7926124de49d400782dca2df0024005916eb3170dcc46a8eacb30b661407e8085069e4b3e2d486ed09563adc03192ceb3130d3c1b383691d5a3acc14983d3330f0b7444794faab6f1e2cadb59859d82148c2558eb6b30708e411d99819d4a0f6c759594185220d6417a82d6a56f0424715803902223aec07480cf1c06031c28985150a2e146475c8eb71d7e3b042ea985132821c541e48301256e3ab2cbec1091c56043475481111d7603a4068997d1d5a6604cbf82e8b30303a40848e2b021a3aa4cbe8ead01a2660c75b998105d1660e0868ea9021238ac0d48239010a01740888ebb01d2034c06789a30b6a61fc2d48ebf10be21a4431895d12524d1c1ae8eb31d824d3c3c392eba5d61a22cc0c0e9021238ac0868ea9005e06a411c805d01a612bc2d4987f10be218c444934703023acc1e491f8b2ff380c28985150a2e3ae475b8ebf0ba66142cbec23906b227ba9d3c19f03520654752530f8b5216d4987428f848e090c11e8ea51d4e3aa49d3828f1c5565ee1b98e03005604c4cbd87d12f221ff4177597b80560dcc38682e8b2f3135c715597792062224cba83c907b63a940d78180b2eb457c8a78eb732e71bb424e597187920f6ca7d8ea4b2df175475f517d8a2e45f2cb6c9ef1d59658e0478eb909aa3aecca6c4c326d23ada989c6ed0f361e1297bc0650212039a3bac3c907b6653475244c59d7e13142d68ebd039a3aa411e92291d360f240cf805d01d21dd475983db1d5a0bec9658865114a4bdc4ae800b05a94bde11e80e901a6033c06692f732da3aea3bac23d1d3606340c2819f00ba03a4067826b32c22574758835f06c604447568ec11d7622f434a8eb904de658c4518775262509ae04180011d4e09accb5c1ff03e9131675f818d1d36240ccb58ea900da077c0cf80e9092e001c22492bb1d6a2194452996f098a3aeacb7c23d033e65b634a826eb2d7515c13f81cd1d7a1a44cb4c5ad1a751dd61808eab00b61dd2cb3c0e9019a4b2cc3f92bb05f63aac0198ead052a114acb2c06d021a075474d818d03be067c0888ebb01d2658c2598eb724aa243443492cb30fe4aec17d8eab00663ab43bac6e90ee9658e0888ebb021a3aa407480d3019e3ad4a2f92b910d224a42a2868d0d2a1a0c75f596184760d544ae48bd87b63acc1ba8e9b030a0624033819f0792023c29980e701d222f475e81cd1d52656ccaec7391d5d656e11d808506b6032490d88f903fe4d0c0fa8ea6a68f02141ad9260917b03a403683750bce077c0868eb106061c0c39c949111793a6e0c48067033e0f2428888b51c566574cad93471d6e146c2918e9b1d723b04756808f06ea039a9a3c18d268e657e25d8ebab2bb22d471580bb018e06340cf83c932ba3aec28a85130a323adc75c8ec10966614475a86ed0e2a4ae4756885f05f648a416d595d8a2206340c484b91d6e1484a938ebe916b073c45a595989763ada97bc35306b23ac497b8eaeaf2b14b4a9348b583965e5475d88b51d6612f475b852323fe0ddc7605795831a019c28a85130a323adc75c8ec1011e1164c2899590ffe1c5403c9794b2b70634cad807b03bd656ea2b93478a2a144c28c8eb71d723b043809850916b22d408581de916b22d40ef4e9b8176031c288851b0a463ae4760808f01ce0dc41b58eaf1d620a4c17c934705a922d675481850312019c0cf83c9018a144425e8eb70a3614842918eb91d7e3b0404780e706ea0dc41b58ead1d5e3ac414982f71d3622d40ff8aaf1d4d656604785170a323afc760807b1159655e0e692aea88b4b9ca22595580d2380cc36806f1d5600cc14a803b00624b9c75a5919833e070c9578ebcb22f3af40e792aea6d3133ca2f994f01f61134289892126d1632e12d8196a6370d3c1a8835306ae3abc7568ec1053a61d2147c0631d6203f417f803900e6217c481922926363ab41a9828f328a0b5476083c90a7214cc75f8eb929064d4412382430b523a949228ea6a6373ac407e82ff007201cc434892910ce236442f89030a224c6c37698c11d8214e42998ebf1d72021c9a885a90b6a16b47528ebd039a632cbdb83db1d4e3acc1209916b1833ac417f80fd06ae1e2ca51837f06363aba98dc51101fa495475c85331d821e2c335c66b0a914c3e0ce8ea4a3ff14848ff8ebea4b348ac75684d7099e) (q (ReplayFast.packedGroup 6 0x481c17d80231d5a0f4c11a80e11cce555497c80f51d563abc758954186564acaa90c24f04b23aa40d48ea4a59f66e40118ead00c208d491980831d4e094c12a92e91d652f5e1e98eb2957303e407a88d39d524324715479d846a096412a825d1d4a2214a908ebe8eef03d4c3645bd849a092c752922d1d4d063e127825904aa3aa49678ea481b703d41aa98af06320c6c4ef8eae80471ddc011824d1d52036c7158bd70312672c55d40db8046093475481bd01b6008c1268ea901e6017412d8ebf04a63a9c12c8eb30eee08d406780e100de217c433886324f623640c782e730ae0a3414a8eaf1d56234c9a383071d62149428b8319071a3b043ce8eba831f008c3bb81891575036e01180e101b60354701803900763aac75a829505d20b9c3ff83d9031e5112011c7771d4a2ae47609541004616f2aa0cea521923aa4ce38bd70792568475254798e120ba22decea50eee08d471599b70b7a03cccd38ebd2a8251e4cd8d1ab10ca4b2ac3ad5011d552ae655c9874b35f06bc71559ad83563aa255ccea5019e007455c99c117ad2ae67528e2b335a38ac752825f0352669c75e81d7157166b60d785bca43b145c96445bd9d52093c75982511d7e092c75380e1335a0ba417398750dda0f24760922d0a4a0d8c44885bd12a203d490e59ad9d52093c759824b1d4e1ddc14e8eaf081a2f52cd3ce2b0eee03cc0d499a71d8261d414a829d1d563abc01c806f10be219c44488d9335a66bc75959ad846a0954cd6888502f9669e71581a901e61ddc11a99b10046669c000800300724844755835706ba3ac4a368eaeb34f06a43bb802301e608d4cd3806f00125282cd3d9b700ba1ddc11a80f300464b7c9198ea706c6095475955419c5616a43bb80e11d7a66e42d785b11d7e3adc12b82512b3e3a9c7548ec101e6540401192df00723aaa5ebc777019e03841739857003a130c9138eb717ae432445c4bd79d5e0964129825b0316073c7598ea71d7e3af420685ad17ad1dde11a80cf01c2669c752825904b609347598ebf1d5267143bb99cd05da0b9c00e9227039e3af4aa086931d82149441c84cf0e123ad433c8eb6b39b67143bb99a71d4a033c0c49227009a3aac17e88f91d616716cd38ea5049a3aa4ce28e2b33970704ca759c5b366669ece299a71c5606bc3bb59c99126243424e59c5819e0384173801d338a067c91399b71c5567163bb84c301c20bb43818eb70eee615c7578085046a3b04291835d21923aa426b84d51d7a3aec2d880fb298d669ece286ed21923aa438187091d823adccd399c7835a653acd3c4cf1d6a0f248648ea9284e148c22480fb334e1264759890904aa09748d5888514a63aface2c0cf01c20ba4176801d33830f24913819f2b43432475484d7099e130c26a8ebd1d6a3adc75d990f235a60223bbc0e11c561ddca4899a08eef38ac02e8235019e038437687030e121c1c7608eb70a465684752825904a6096c1268eb31d4e3afc75483631072020c0798a9910f221fc75a923f12a21ddc3c399c105ce615c1468eaf060e0c641bd838d1d61670606d80d51c060b8c18083d9031e511475555a18e063b043848eb70a466714ce08ebf04ba0944ad059c59c560384173829533415686ad08ea8b3833adc2da86ed046a0f24ce0587581c261d2ce1d1ad03012ae67158235052a3aac01c99c315723acc127825904aa09747548ea5110a3afc07985af00de483c0be4ab99c560a54ce1829d1d5e6714754824b15723a9ace2c29d1d5e38ac14a99c31d5600e4079806f10ce2364cd7c8d3335d670e75582ff335f66bc75859c1830266fe449890d09a5550607099bf03125502cdfc0cf01c2489c00e9874b37b09340e08ea88cf316b4c0586793377253c48459b99d7a51740df824d1d5166de0de8ea9049a66d60d78ea4b3673a9412681bd1d5166c6291851909723ada90ed21d1d61134e2da849c80471d9c1e480cf01c20b9cc2b82ed052a3abc755808506ba66c426980231c5566c61e68eb2ab4338acad099a0b35f033c07092acb34f08d41b18523334e16d475f82571d4e22140419210b34f14248ac8085001a3abc24f86ed2945568671580f301c20a54426950129223adc37687031d82148c54c8eb500b61ba4b7a52cfa57a3a9a91ac32b0719213612f81731d6607541e68ada8b7b046c0418235079a4842269c24f04ba3aa491a8ebe80470dcc013801d2192489c0118eb7098212a4ad04023803a43247549227053a3abc760835d010a0b8c14a837300561bb47018523004612742698ea5334e1c1c26a91e71d7616f407d8ebf047a4b3a269c19f21923aa40b982390a1203ec2698eba804700ac2d499a71d4a008c2da825d1d7d05e675285b51d7e0b8c1b9825d0885008e7558ea50b623af42da8ebf051a009c01180e70a5614c475d8eb932f21134031803924aa494c4828179109966b6381829d1d5e0a5475585a9005e009c01199ab1d6e16d42d88ebf1d7a14e4456825d32fa5094bca8112b35714dc25759a986ba3b041a88eb10e0665f2cd3c25903396696494889291f3509c2678eb507c20f6470187c10fa2432475483db1d66660c1e480fb11f2432475480fb07c20f6470187c10fa204bc1ed8eb3079204241b394a305d23abc00e84c332fe489c75b819f0312018ccad48f98dda1c243818eb71d82018c28a844906c6) (ReplayFast.packedGroup 6 0x494c7548eb71d6a38ac92f86ed0de23ab41b387c129460ba4017945aa4bf145416981bd1531494e75b851505a6008c864810d1c564bbc75686f106c24bf237cc5311d6e3ad429e802306d64bdc71584d90f361be4754810d333e4bbc3ce8ea52ae23ab237cc79b004614c41b592f71c5614541698e0324a61bb454c819f03523a9403385c5255e618c00d802d025e1be4bd352538076112428a806305a61ce49a78eaf1d66021411d835b2592498443c88632572067c0d48ea533464abc756811529094906169853d1d723ddc2898544a4570dac942517f81e606fc95d50c3a19238ac75682fb1d5a1bb48648e2b0a46070c86198912a1222c47598eab1d5e0da4aa050c3917648a4486885f0932001c03a46af839a1aba4a9c52312a60924123823d1d663a94754836922fe1bb4861517f86d2148c91590c3821a0b4c0118e0321860e440e687871d7a16b4348917f093948ae3788ead07b656024a9c2d30a46018c1ae808512ba217c4a9922b0de23ab4a4f8eab0072668c039522b810a0d74291895300c60b4c43f9207110224344ae885f004621444cf84d3093a001c75285a92576668c0cf8ead320a066a4a9c06305a62204486895d10be008c3768851133e134c24e80071d4a16a495d819f032e066c015801b075204bc180943f1d560b1cabf833923b50e3616980632192133c7548eb5047a497a185c367071a0c643b387c10a2a124470185310f3a3ae492a8905121648fc488895117ae1c1c4a98eaf06ba4fbc9298779061610c40f58eb31d4e2874c5f49538a623ae492a890d10d20b4c1958eab0072254a5ebd4a305d23abc146888586ba0c223cec2d300461bb43ce8e2b110a3ab41b3949f294653ac174838d1d563abc29c828d063200e4760835d061223044318953860201ca442c79d1c561bb428a82d300c6008c3788ec10a720dac9a78eb3110a4bcc0738eaf01160a4c93e8ea6910b0d7c0338ea5048a27ba3cec02321923aa4cb193691d7214c497792f71d5a0dac3788ec08a13142424b45bd8b62531a102c023069e0d5c97b8eb0817f481ca7940238b7a3aec169879d1d6e008c75680bf0a2e3afc12d825d04ae09447528eb31d4e3aa41e982051c5606a495e85fda35621947334235a5723ad2102c79d1d6e664c0118ead0b7a3aec05f85171d7e0974759825b1d4a0f4c1288ea904ae2214169818f8d3a06b4c2e40bf8b7a3aec16980231d5a08d4702818f17ae3aa49208e2b017e4d5c759825904aa09747528ea7110a3afc34a81ab24563af42d7929710f605f41028361112624a44a0895323a215142ff85fd28ee1d2cc4187e52e5948ae9208e2b0f3a48aa9abc5bd1d760b4c0c792411c5602fc5eb8ea90f3a3adc0118ead00c208d41af80c9114a4d5c752825b1d7e1a5413784c1337a3af29abc0231d5a01842de8ebb05a602fc11a835f24c249d43ce8eb707a60b7400784c12422094e0d68ebc817f16f475d82d30f3a3adc0118ead010602fc753825304aa095c7528eb31d7e66342d79992a4832f5c75485bd1d760b4c0118ead2482020c00080091d4e094c12a8ea51d6606a4abc939ca5a34b2c42f888926ad49065eb8ea90b7a3aec169879d1d6e008c75695231d8212d475a924106be0d647598eaf04ba548439c8ebf25723ddc34a92d0a48316f475d82d3031e008c75682352481548e2de8ebb05a61e7475b80231d5a018411a99b706c249844318e67a5724b3a5ebc5bd1d760b4c0118ead046a4324126824f1c563a94ae18eb285a703dc07d88d2831f1e7475b818f059f130c715418f97ae008c756835f05a60b3c75995213362063a5ebc79d1d6e2f5c73392cf896a3ad2733d9b900463ab4030823500764ae4967885f05a222244ae808300123a9c0bd82531d492f5e3ce84bf1d6d1e762de8ebb00463ab4030823501c6038428a879d1d4a0964129825b049a3acc7538ebf1d520d7c04180fb24c2496c8be878717ae16b475e8e671d82548cad0c6ed0f09548e24c844909963ad2733c5bd1d76399c71580231d5a01843ce8ea5049a3aa407d851504a63a9c041823504b23acc1af926110c6496ccdb86f12576001c24c52fd85f6542a5ebc0231d5a1e7475282591d660d7c11a82531d4e020c2de8ebb049a3aa407d825b1d7e01848be87870a2a498492d80e301c22f5a733c5bd1d7614543ce8ea504a63a9c041823500463ab4030824d1d5203ec12c8eb306be498492d825b1d7e038c070917d0f0e135c75e85ad17af1274a2986ed0f0a3b023cec5bd1d7614540118ead046a1e7475e8bd71d5203ec73385b51d7e097412b8eb31d4e22141af83d3010648440d499789ccf16f475d8bd71d52145407d89a31c561e74ca74bd78b7a3aec28a80231d5a43241258251049e38ac7538ebf1d6603dc2da91528f3b16f475d851500463ab42d8879d1d524324125824f1c563a9c75980f722a51e762de8ebb046a03ec34e81ad25fa06b40118ead321e1e745eb45bd8b7a135471545bd8b7a3acc12e8ebf2a4209647528255110a093c75480f3098e12ec75a8eb7007655e4a9145bd80463ab411a835f0b7a3a94129825b049a3a9c75f8ea9010603cc73398af11425682c57c0231d5a018411a895d0a426562ad0c26f0d26134475e4e67b36616f6cdb80231d5a0f4c1af82351cce16f475480f313dd399e0118ead1122))))) (q (q (q (ReplayFast.packedGroup 6 0x14e429a90c91d823adc71586f125f921f628880d30e1a3ab4030812b1d4e020c102887f24c22204903895124b6245433d8ec110fa14bc75b86f1112e004ca83994b1d6249343b948978a22126243ec12b1d4e020c10285110e1a3ab40308881122a19ec75c8ec10a22020c102806111022454930925b10fa18bc75f85351d6e1bc4ca8487d8a221384226844b259e3ada33dc5110a6e14e42998eb71d7e21f475c41ef8e1a3ab4030812b1d4e020c102824103de0a0c33d85110a6e14e429988811d6e3afc75c891510fb18bc8ae467b83de04bc0968e030dfe00b40f7867b050604ac753870d1d5a04b409780250042008c07387c100c2008c70188970fa21cdc43e48978bae1a2a33dc1ef050604ac7538083040a09043868ead00c200b4096812f004a008401180e70f82220448a867b112e04547018ebf116e3ae431781f1081a3abc39b87d109c2113475b85d9335522de75380610e7221f6baa8eae8f83380c3e08ebf0a42147475b8eb933561cd4c9147c18046380c3e08eb70a2a3aec43e851b1d7121f63c285630e6a1f442eb86888f831754cd5467b83de0a0c0958ea704821c347568061010604bc09682051c06032433b8ebf0cf614542898eb71d72175438598508cf707bc0958ea70482020c102870d1d5a018414180c9004a0084011851101ce19dc75f88d7116e3aec988810b1d6238ac17c83830f0e657c75b851b1d721e1437688b132b919de28b852109bb657c75b42838042009401180e905a6039c2968eba83df04ac75382410e1a3ab41028115004200940118ec109ba03a416980e71d7614a429585271d6e3afc75c86f1107218bc33d85ad1d7a07bc4bb984283df0b4c75d852b1d7e149c75c862f0176225c4a781ef0cee07fc346826905063aa233dd487337619ea26ecec102563a9c120870d1d5a018404182050f8255e443f80c924c2481c4a7925b09ba16a49af8eb70de2127c009887ca6bf16a40958ea70482008401280230baa172475f8ebd107219eca3b862f1d763ae497285e289bb04ac7538083040a09043868ead00c255e4440891510fe25449af8ebf27061bc475b985109763ae425a8ebb0c5e137475a538390720814c21535f8e1a3ab4030812b1d4e020c10282412af2498492d887f240e00b49c18eb70de20f2c16ed35f05b955e6096812b0a4a148c28f8ebf1d6e3ae48db98508f833b043868ead00c204ac010802500461f043e287fd0ffe066cabc85110a4a146475f8ebb22b61a22abcc6ed1d823a9c1208083040a00ac43f80c912a222943bc88391d7e55e429898b50e8a1d6c18b5579833e090401080250046039c344868d04fe09bc75447c1825e04b470186cb0fa11c36097812d1c061c341f087d10d962a8238bc70f0e2e1f42386c02b05cd08161a787c11d8200acabc82050e060bba102c7c11d82081475b9579018e04540118e0307920ea4b9686ed0e1a1e04acf9791025e3a943458ebf337e294ab96d579069e2a8601582e88f8355e41a7802b05ce0d7475783571d620d8c75982051d6e55e406380c301720d3c08a802b07920f6c75282e90dda1f0471584d533323aea3e0c1af153205ec75a91ab22d22194c3f8eaa840b55e470187c11d722a847608363040a3aca550c02d00562a8438a873507525f3a102c34f2af200acae18025069e008c1ab8eb1134e3aec3e08eb90a5e0084a1c82052af2031c06180b9022a0f241ed8ea51e8a05ec2f18893333a13a4ba347c1aaf200ac26d972d0752618c75983db31223b041ae83571d5e3ac48df875b0f821cf2c48c02d0e2a66ac2be997b0269618e1d49579005a380c1b1835b1d823abc38a87372f9f5e44cd5572daaf20d3c01595c38e120bbaacfc70d2f9d55e6756835f1d660d3caa0c0230881548e348851705a624a4a268544a3e338ac348851705a612d48f88eb4aa431a4416981c3257221a449492410d22145c16991f1a57221a4494944d23e1521602e86910a2e0b4c4ae891f23e24904a26c4e90bc550fe75a85e705a614f475b84d900c616b486493671d52496c11e92608b7f50fc70185d31d7e0a7c15085bf1d7a1a44760829d096a3ad4a2689218a3214f475c8f772482112c490543f805e12bcc2885110a6a3ae4a1f8ebea90308f48be543f897e130c25a8ebd1c563ad4a2f8691089624848f8539d86c216d43789986a6af1464291851f1d763adc75c808f134d4a5e122886300be0b4c9a38eaf10be00244ae835f1d5a1c0ca515285848a017c16981a924be49f442f886312062224c8a817b0b52002400892531d82567c75b8515133e4d1c37694a31d5d49f616992baa4bf091402f82d30002001c001803902f63aac4499243293e2434376899f1d6e1c5476092538a320d8c930520980c20a4c04282d305f60f2c90492f91d4e49d4a4093471d7e0914752812b32324b2a740ceaf1d66217c91482fb26e5215e1b2954090370be440d438d8dda1bc4a518eac83fb1a5411e8eb70a2a07f437686f11d5a135ca4f8ebd1d5619e4ccd876923a107f634a823d04be197c75b84490a2a0b4c29e80230932496c49191d109ae3af435a85ad0cf21db41c6885715263a9c0fe85dc8df33ad475b84490a2a018c04782d3004614c437c8ec124a63aa492f806502124bdc97792f306d23ab47578eb30de208ec7409346a4bf023c29886f91d82) (q (ReplayFast.packedGroup 6 0x9401185fc859f0b3ccaf45fda32e044475992ef07a63ab2167c02d0dfe12bc0958ea50042009429e82d3059e3afc2e184c31c5651742fe80c5047209147548eb328723ac425a8eb5257221a449487050a8e13a42f18f768e0b1e1c3c5934f1d811b5e01d82d324ee151ca268eb88bfb00b437f84af059e3afc2e1812b098638aca2e82d30b523a9408a85fd02f90b3e169812b1d4a091c28b82cf005a1bfc25785a902563a9410281150e0a05f436b887a8e0b04accda46ff82fe0f240958ea50056039417782cb879e3ab20bfc12b1d4a081408a817f0a2214d429785291d7e3ae475d8247010e0b4c93785af046b12fc75e417f825605fc8d58865098638ac11a8ead05963ac437f84459572399a165c02b00460b2c1b39357088908d62618e2b02fe46ac4328891240e081435782351d6202ec1654235825612fc25a945d0469094e12980728d5f0be440d8253800a0b520bfc12b1d4a1c147598253016e03141238239047e0b2c75f8ea91d4e3ac48648131026638ac3578ead05f205fc385995e82ff04ac75281150b52170ca2e817e8e170b2c7588205005a008c70184af0dda1c2c16d8ec111761e2c49492ea8d5f0dcc357425382563a9408a817b04a666ba382c12b1d4a0454122817b04a638ac37fc4bf28b9094e86484c104a63aa2165c12b1d4a017c1028115005a1c141b3836906ca3ab47598eaf048a021416586ff24c11c3644794f28e0b04ac7528205022a0084012802301ce4bdc074810d1c563aa40d4823902f6484436bd1ab00021b5a357c0250042008c073812b1d4a00ac7018247047208fc75f8ea91d4e4ee4098871705d11116760871505d1110e09592588597490c93a8183269253ca0f7c3750e2a0bbc25783c90b5253ea095c1ef05963b041b58eb106ea3ab417b83771d660dc4757937303de0b2c76083751d5a04ac75383771d660dc4757840d0526081422288b2859707bc1658eb106d20d941b38eb31d5e3ab435788b308861bb41e594f288871abc45981ef05963ac41b38ead06d23acc1b28eaf08863adc1e589b2888707bc1658eb106ce3ab4030844302563a9c04182050d5e55e443c86ff85a6657a357c12b1d4e07bc1658eb106d23acc1b28eaf081a0d9c7568293040a111691f830c859704ac75381ef05963ab41b98eb306da3abc20684451c560c0c5ea444582563a9c0f782cb1d5a0dcc759836d1d5e103455c80d10106006c01590c91d522f5426192271d6e0614031852305d610d41fb87251a010b2e16582f93296137471542cb95720b2c75f8525088a38acca484dd89863ada222c44300c204ac7538083040a498492d887f240e008c2228eb70de2541c91b8013000a0f2424f92330b52067c0cd4445888604ac7538083040a4b2401d92ce85970b2c28c852309b90b2e0308ab9088607bc0958ea7010604bc0968205005a21fc46c920705963acc2228e2b21923aa48c1878b284d1116221812b1d4e020c10281ef01ca00b42228eb70de2551a222c5d5095e1bb443b42cb81ca0dbc75782932a0e0b2c75b444383de0394068812b1d4e04bc0968205005a008401280b7048608dc1208ebf1d523acc45690c928720dcc7608e2b1d623ab417c82cb13ba3ada165ce03059507be0958ea7025e04b40168e030d5e1cd475b81ef04863afc165c5d5235212ba0f7c0250042008c35780e70e0a3aa4a2b84431d82667c758878b0a321bfc07481ef1d661c34756812b1d4e020c22282ca8e0b1cd475b84431d821c1428c995e8e0b04ac7538237088a110c76080250042008c35780e701d21c3475680610106081443f89510e0a1de2222c7351d6e111475c812b1d4e020c09682050dda61442e491b7096a12ec2618ebd1d7e3ad475d94851c551c160958ea7046e020c10280250042008c35780e701d21c347568061110224a439a8eb7088a3ae42218ec1025a1c14376876930a246dc25d8ebf23a23aea382c70d1d5a0814012802100461abc07380e90e6a3adc2228eb90dfe04bc096802d1c064eb4757873b0fa2176438284ae8e6b110c76086ff004a008401186af01ce03a43868ead02563a9c10286f10a461cd47548237309d1cd607490c913ba38aa222c02303de3acc39a819108891cd639a8eb708863b0428f86ff004a008401186af01ce03a40f78eb30e1a3ab40958ea7040a00b425786ed11ae663a39ac4431d821c3475686f1129d110e37f80250042008c35780e701d207bc759870d1d5a01840958ea7010604bc0968205005a380c39a8eb912ee225c3e087d10e6e110c75783c903220a4c97c88b324ea48fc4889261061a07ac45b4897804607bc44b8eb292ef380c011812d025e07bc75987351d721bb4385894f1d6d1cd639a88970fa1253e37f80250042008c35780e701d21c34756812b1d4e081428d984f046e3aa4864950b1c55235e041824325c248da45bc6cb09c266ac2268eb68dff1c3475686ff1d6e130c43e46ff804a008c357870d1d5a1bfc760994b1d624bdc43e46ff825a04bc3578e030e1a3ab437f87850f360bdc758489787be110a43ec2fb1c551abe43e870d1d5a04ac753802305a60a0c75d8ec10a5214ac2938eb71d7e3ae4378862f112e38ac07a80f31d623aa43578ebd0b5a430c6de81870aa244f244bc2d3284d21f6288870d1d5a04ac753820510fa090c11b8ebf1d52) (ReplayFast.packedGroup 6 0x8140108025329607b411c8ea921924edc71599451d7502de16e84431d5a05fc75b812b1d4a081405b87c11d821bc4cc68eb306d20dbc7588eaf3296662c4588ebb11762434a43993b1d7213f475a40b781ca0b742218ead02623afc0bf8eb702563a9408a80b705a62ae475d8eb10bfa0dac1b281831d823abc44886f1017d1f0616e84431d5a04ac7528205022a0ddc1b88eb31d5e09141e9930485bb04c475f817f1d6e04ac75280230b5216c475e82dd05a60a0c75d80e52a4d0b760bf8eb702563a942d88ebd0b52110c75681311d7e081416e82391d52432421c8e2b1d820bec4ee42dd82563a942218ead079e05fc75b812b1d4a16c475e85a902623afc102811505ba3b043858439335a484239ac25332f10b763e084431d5a05fc75b812b1d4a017c10286f10e6a498492d927505b91cd60988ebf0042009401180871d7214c439a47c182623afc01180e50d15110e0988ebf08860db47578085040a0d9c7588ab902563a941b98eb3048a039408a80230f823aa497f87748f83110c0958ea501ca04c475f817f1d6e1f042d485b1284a3af23e0d0c91c56110c1b38eb1157204ac75283731d6609141b68eaf010a03440988ebf040a0454011887b0e1b067c43b945c8cf706bc965444381923a9c099802d00360084012802b1c060b9c17486fd2f4d10e629c9424886b14c48c642838042009401180e905a6039c2958eba826300ac1418ead086a0dcc09883c905cd04c61418ead086a0dcc0958ea5048e05fc75b85b501923a9c0998131040a04540158e0314a6224c486843924de0214043800d1d5e3ae424f86ed05de1cec1ee87d0887300ac21c443585063ab40158eb3088610d455c8eb106ce10e621c86ed05d110d6759817f1d6e04540958ea50886294c449890d24860a0c75682470b6a0324753813100be0814015926f268e0034757849f06da1bb438582ef1d824fec41c8a9c85971bb472c4283859610d4758817f1d6e0a0c76086f10cf604ac75282470b6a081408a843922de49ba33dc17f1d6e04ac752811506ca0da47578eb307a61c345294283886a3ac40958ea5048e05fc75b85b5040a0454011836b05061c2c93783c907a610ee21d8eb2886b04ac752824702fe3adc2da8205022a2ae421a8e2b21923aa433d8ec10e161dd60d5887a8e1702140438eaf0e723ae233dcab902563a94123817f1d6e16d410286f1329607b221acab902563a94102824713dd07b69e1984d093d03260f684351d820324756812b1d4a08fc102802500460dac141867b25ee27bc715467b886a3b040958ea5047e020c0bf8eb700be081428885330a72220475c8ebf121a11342da849683db04ac75280c91d5a0f3c75881ed01923ab40bf8eb702563a940108025004619ec759870b0a2214548ff80e728ae38ac4d08ea88e173ac433d8eb3157210d4760812b1d4a08fc041817f1d6e081408a8021004a008c93785a90b6a16c475f8ebd0a7222b4bca942509ae044a33dc1ed157210d476080c91d5a04ac752823f010605fc75b805f040a008401280230e1621e48a989110b5216d475f867b0e6b5ccc073470b82fe3adc0958ea50042009401185110a2a039c75d810b28ae38aca4c8ea883db2ae421a8ec101923ab409581e12e223a940bf8eb7004603941bb83711d663abc1e981ed0a42145475f8ebb0d164a0c2be9278886b0324756812b1d4a08fc0bf8eb7040a1bc42918775086a3ac455c99490e6a38ac1e9870b1d6510d63ba80e502fe3adc0648ead0de204ac752802306ca0da47578eb3052666241e9939d0b5216c439a8ebf1d7a0b4c21a477582fe3adc0648ead0de204ac7528775079e10e23bac12b1d4a032475683cf0e6b05fc75b852302563a9411f82050106017c440890d10fe481c0648ead0de20b7221cc17f1d6e04ac75281150042009401180e905a6039c75d852b0a4e3afc4d78eb8819300ac0648439157254e4758443983c2032421c812b1d4a1cd41b6837306ce3abc7598eb1079a07b239ac0c9154110e60bf8eb702560084012802b0046144429185211d823afc1ba82ef01ce0ea409a857d2e6503260f0817f1d6e04ac01080250056008c21c83730e6a032475882e707920ea409a857d0eea144429080e72e663afa3bac12b1d4a08fc0418205022a484444681ab11a503260159293010604ac752823f040a10e41b9873500be05fc75b87c11d76145406491ab022a008c1e499710eea484452985b11d52067c75f8ebd021a21de35482888f8310e41b992c48e6b1bb40bf8eb702563a9408a8021004a00ac01180e905a62ae40738ebb1d6214ac29392931d7e3ae41e489ae887304ac0f09711005610e455c8734887304ac0f09711005610e439aceb125260ea41f3443982563a943768eb30e063b04221805f02fe3adc291823f040a020c43f88fb12ba228408a926f0b5210e42d88ebd0b6a3afc01581ed1d5e0c5c18c875b316a05fc75b852302563a9411f808300be081401192390f1610d634486a71d7507b60bf8eb702563a94041823f022a081493785b11d7a16d475f9211033e017c43c889503da10340ff8435258e3aa221cc23f06da23f47578ebb332210e2167c5291d750b2e09583cf1d4905fe0bf812b1d4a0b3c165470b86d20dbc7588eaf15720be49d642cf8e120b3a37fc2fb1d5917f60958ea50042))) (q (ReplayFast.packedGroup 6 0x3aba2fec2390b621422230c0b700ca023c02682950062117c8648ea90046380cc4684611d6655f4c069857033a08ec38199851d5d0a0e28a934484a73adc756835300c60b4c28880b70046235476085330a723ae475f8087089a094c43f895d24c2481c42f925b092e4c3c2d683c90e6a3af2129c0b7004608f41238ea91d4a43241418e2b26a2242c486920710d24b2c129819f0bf90a3e1bc8ec10a663ae429c8ebf010e018c1698511052a0a747558eaf06a20a3c43f88c328510a3e0728023051e16fe12382493301111622285370b7e51e2222c70b004653aa095c0230a6a04ac1b3870b29d504ae25f85351c063ac409584af0b5217542e98ea528ba111442f888905d60ba41e4837303020914759412b85a600bc223845108b23ad475c85132f063b043c5990880ef06f4cc180f30792017405b80230eea3ac41b3995b26ae04ac7608ebb0f8201dc28a85130a2e3af475b8eb91d7e1c542e198508f830c047558703293d04ae08880230a2204ac9774775837a1dd23bcd4911d551dd6181825f07922ae402e806d016e008ccad8abb1d360752385c10d1d5206f438595808ee74ccc75f470ba93e3aac01c810d1d52044475d805d01d20344cc1830100de218c17494a332fe3abc9a3997d33011c167588eab0e72654a36bc03901d245fc0398ea905fe043475846a7816e008c2d485b11d4a0f6c0ce467985f20d4c55c80b70046218c93a92cb0d5e067ca2e85fd8792065227ec2f906a62ae402e86ed241a257428c87011d81127e75a803b05f21c1493b8eb9088721a449485e705f20d4c55c9851096a3ad4a918ebf0baa3a942018eb30e0a480c06286d688073a9412292e886fb1b1437542dd80720d5c55c89dd00e63ab442f806924f6008c1ab942913ba3abcaff8eac817f1a4c33c407580ea3ac455c852d0046135425d84d1098e38ac75b8ebd1d6a0c0c0e192cb0892110c42f927b120648a405f810f06fa3ab42018eaf011a5fac99282dd1d4a0314c034403821e14b405b802325f24e1c1e48ea5033a4c942d4812b092d0df601180690e0657fca488eaf28523aaa05fc7990a5a0df4756849f017d0df626884d503be3aa403a8eb11c560c0c55c8ebd03864b2c42f92291206110c2638eb509763adc22487990a5a14f405b802309fa3a940338195032e0f242d492f9092e3abc062812b07920d4c18181bd15721d9c7008e050bfa3ad401d95432556219443388a511d22364137840306fa0e0c324841f0e9a3bc22fec353037a2ae41e492c31d560a5c18180b700b6114c0188eb908a23adc28d95a131a913f61e789a0893f0344381878488872ae41bb837106ea3acc7578ead07960bdc97c922910be1354715838d83864b2a16ec06500ce650c71540bf80460dd438194ea80eb0b743808eb70e063ab426a8e2b0dda13442638ebd1d6a00ec224802303860becab880751d4a217c0338903017e04ac24c42dd8a5a1e648bc4283816e008c2d485ad032e073475e420580ba453ca9d8eaf1d5602141ad8039246505fe1b382e707b63a940d7817f1d6e0ba437680230e063b049ab8a9905a6060e9628eba82ff0d9ca3c4131a4f61d9c011837302fe3abc0988eb70e12540475594291d620ba401385bf134e3aea0bfc51f2946240c376870932a23ada098c37308561134031890f11fe240c93d851f010e4fbc26f864102622ae4a14895d1d5652448fb86ed07b61de424f8ea5047e5c0a098c51f089a240c75881310dda1262098c37324f65244ac08bd71d560f6c18c8ea532fa0e22064c44d0a3e240c24c86f11d5a1bb49a885a900c649ec04380b70046032475781311d620d9c174828d061a10340bad1eb1d4d04c693d80b700462ae4a14895d32c23aac122824904823aa4a488ea51d7e3a9c0728197274a09ec34140c9889a147c481838d093102fe088922a817738ac05d80c5018e03240958023017e0dac988412b811e3ae428d9958819301a4cb640bf9d5238ac75881a90176031405f80c9079204ac34686a730ba09bc75e80031146218c8bf412b8a22008c34340c99c5606a442640bf9d5238ac05f956d0046456a05fc37506ee3ab4a4c8eb2816f00b40bf8eb701923a9c05b85110a42146c28a8ebf1d723aec27385551c5902de0648ea702563a9410281150042009401181311d7e0b7405b80bf1d821c2c29c80e702ea3aeca2b932902163aa47588e2b0352524a0bac0b702623afc05f8ec10e160a0c16e812b1d4a081408a81751d5208e43ba4175830602dc05f8ec10e1604c475f828305ba110c756817f1d6e04ac752805f040a008401290c92fca38ac758935309fa242c486920710d21abc0ba92ca89fb05fc75b8025004202fc76081311d7e060c8648e2b02563a94102805f05ba02dc141870b26a6008c29c80e726a2297c75c4183817e3b042218ead02623afc010802503063aa486497e51c560be47584183816e02fc760870b02623afc14182dd02fe3adc0958ea5040a045411c89a310f6671c71540bf82623afc05b828305ba0324753817f1d6e04ac7528205022a006c0108025004602fc75893291d76060c7548239134638ac97b81090a62489c75c819f010e21ea0c1c0b7017e3ac416e84431d5a08140bf8eb70de204341c894530f0e242c4a88772817f05fc75b84431d5a1bc40988ebf016e0a0c16e812b1d4a) (q (ReplayFast.packedGroup 6 0xa3c1698eb700663afc09586ed09560b940ce8ea5048a23f2019c1fd1c56017405b8249243a2574019891f08c10b4e0fe8e2b05a61bb416e8cc312e90b76abe829500d207f471580b7006600ec0188eb508e64c8cb2082c885a71e2c16982f4851f07f4715830303050326098818303fa38ac181836d1d5e02141b98eb306ea3b041a78ab903fa38ac25d84c71d6e3ad42918449007601cc964885f049208ec48180c91d7e3aa424b8eb90d5616a421a423580720bfc18d987300e504c6034818303fa38ac01182351d76491c75c828f1d6e0c0c098428f846a657a098c2351d7601a40c181fd1c56008c0988ebf0a56039c03a8ec105ba3aac7a794908263146c04382351d76060c55c81fd1c5601d476083570262214496486ed00721de2098c1fd1c5602dc01185bf0492091c7598ea50262065442f9286846b060c0fe8e2b046a3adc14786ed0e063b041ab878b05a60c0c17acab903fa38ac4ba8033000e00ec01c899f1d6a3aac48586e9052a2364163831906fd0b4e3c5851503fa38ac55c885f10d2240c494866a851f08d475b818306f207f4715802329223aac01c82ff12ea219c46c98c105d20a3ca75423583062ae40fe8e2b0e1254040958eab1d7e00e417f851705a63b043c5879d04690b4e38480230a6e53aa0c1c1fd1c563ac416982f51d76060c75683670e1211120c1c1fd1c560bec17a8ebb1d620b4c035818303fa38ac011830b1d560cb475788b1116648a491f885f067214ec75c808f01ce0dac1b48ec11d661464904453b86163aac1968eaf1d62060c45888b3247e48a442f833905ea3aec169806b03fa38ac01184db0a264824759836901ce282c37d87010e890ce61498eb105a6039429b8ec125622212196c2f51d763ac4169806b03fa38ac01192f30f4a45a429787871d6a3ae401d927686170bd475d8eb105a601ac0c181fd1c56008c185885f24526504a848eaf1d8214dc979430b83fa38ac01c897485eb3ac425d82d385a61e9c17a931d1d590bd675b82d3098e3ad422480751d820cb429190732ffe0a4c75588571d5d0b4e1858eb7030607f471580231d760b4c28a853b1d72495492d892310ee3abc04692ef1d5a21e43c3879b0a8e3b04a2f8361067245a417a8eaa90ef14ec75c8eb71d760c2c01188771d5a0d9c96a94ea90ef060c0fe8e2b24aa242c90382fb116114ee75b8ebb0a2a07f471582d30616060c011808f25de3ab429d887910ee3aba43cc365072121de1ac92fc90974d1c93a94f28f4b0d9491a453b8616008c04792ef1d5a3aec75b81fd1c561e6c29d8ec086173adc0c180e5061620c441a92ed26164b141c88ec11d761e1c3d299131d591e9618c851103fa38ac1b0833905ea3aac1958eaf0526515229dc36105f60ce60fe8e2b05a62772197d85723ea0d2a196c1fd10f90c2e18592ed03fa38ac196833d33410cb618c81830a220394701930b07223b043c387a5106e0cb419c8eaf1d560a44a2a430ba616144475b81fd1c56060c43b8ebb05a6212c50880e51c063b04a838ead06163ae42988ebf12a63abc19792ed065a20dc3d283908617144475b818303fa38ac43b8ebb05a628444258ec12a0e3ab470184db24aa14ec92d890d0616248c43487870f4a1e844ba8547106e00cc01c945f1d561ba419c932290ef039496242cf8a7a3ddc225897510be23fc26f418383063ab49858ec10de20b3c75b484fa74e3aa23cec69126fa25d2167d30b1d8212ec25f84b51d763ad43ce82cf004601ac97981fd1c5600ec75d82d31d7a060c75686ed109e023cc2880e70baa0da4a2e8e812575213e75d851905a607f471580231d723ddc490844b0d1a1a7426f8ea912260a24431819f25711e7629a82cf9d7e12d475a84bf1d7a07f4a908e2a83d322bc433418386ce060c37694a31d5e008c43b8ec106ba02141b394eb059e3adc0fe8e2b293e3aac01c82e9051a144402e80b705a6254c75f879d0a621e8475c844d25da0c64c7e8bd7084e2304462923f03ea213c48a88791d4e07a49f7487786ce4ab2167c36703fa38ac22282ce909b479c1744775809e489a37cd96f1d491186018845108b2118475a44dd86ae4982230d8371d7107f626e81fd1d624c6c2308ea509aa3aec8648ea905a6653c2fec515047206b42d885fd001a531a2fec1ad0bf907f68648ea932c61be40fe8ec08df3135475d90c91d52008c26187752ade3ada0fec4cf1d6a135475d90c91d52130c75b81fd26d23afc37c8eb888c31184a134735957209ba230d0c91d5202dc0118461046e05d2230c73508c23ac42678877109a3afc2ea86f890ef4324754994d1d7121362308eb121923aa4cb180230eea3b0426184611d62133c75a90c903fa3aa23bac53306d64bda39ad0c91d5202dc011819d032e22d40e78ebd0986135475b8ebb0e6a1dd42308eb1099e23e475a8ead0892213475f86b50b5a2a4c607849705e6240ca1f8eab069e64f2426c4d51d7643242618eb71d524da475c877508c23ac426786f88eeb3aa40118237327d118623084dc8e6b432475480b70d2a1a74c8b8ebe88c3665c26b90c91d524da475c851500c64c6c1698ebd0d3a0704230826f1d5a228c45082f7328e2574760808532b9118698d90c91d523af49b48eb90892145403182d3038217f475284611d560bf4c408ec10e0660fca5199832402) (ReplayFast.packedGroup 6 0x38ac02e80b7004600cc0ca880107b60f6475983550606032475b80db10be6554c8c81bd1d7e3aa429085bf28ae07ae9a9800112e9036e0648eb71d6200cc01180b7032a0f6400588010b52380c06d86ed0dfa07ac3e885cf1d7d036e47a81fd1c56008c05b819506060f6c75983550792001407480d100ba524475580db1d7a4abc75f85210b7e4804a4184371d5e3ae441c87391d81036e0fe8e2b0386036a064c1fd1c563ac401180b7006606541ed8eb30016001406885c91d7a070c06d98748067002c00280d11c0606340198eb70ba217648f395c28067002c0c6819f1d62001407480d103fa38ac019885f30da603475540339206002c0c6819f1d6216a40198ebf0a4203241ab83511d8265d475740c983fa38ac7588303000a034401180c9087507ae2908903093903262908903000a03a406881fd1c560174124895d05960812019c00b0b52001406881fd016e380c2e785d72666479ca2b82ef0a2a65ca005c00501d2034406680cb03fa38ac05b80231c0606740cb819f1d36002c75b80331d62032475683db07c20f6475981eb1d560a54a228eb515321bb4a4841eb833e07f406d8e2a819300cc758800b1d6e02dc011819d032e067c00280e901a607f471582f9019204c4089827f2596217c34484c4819300cc758835303fa38ac17c800b1d6e02dc011819d032e3a6c00280e92a1500ce0058eb7016e008c0ce81971d36067c1e4800501d207f471580331d660f6c75682fb2596217c91482d9000a034c06881ea806700140058eb7016e008c0ce81971d36067c1e480d301a200cc75680c903d71bc49898ec08193001407481fd1c560d7c9618eab021a3aa411d805d15323ad48b4884b1d5d00ce002810d1d5208ec0058eb703fa38ac0888ebb016e008c0ce81971d36067c074805d0e161bb454c99651d6a3ae4cb388bd10c63b041359252801712fc05b8023032e00140fe800b28ae077a005c0b70046065c00281fd001600cc758400b80163b040fe8e2b1d7a14f405b8023032e067c00280e906f2044c13f8303259621a449480c90d2246bc75f41838bde17d469440c9896a3ad438098512481002e064800b1d6103260fe80b70046065c0028033821a077a005c1fd1c5602dc0118197033e0014074830319864b2a002c1fd1c5602dc011818301923adc11a8ebb0016001429a85371d7e3b0411e82471d523a94019825303d63af434893068067002c0648eb7000a14d475f82471d4a07f471580b70046067c0e181970b923af2002c00b03fa38ac01180051d4a091c11c8ebf1d521c340648eb703fa38ac0198ead0016001475282451d66008c035944f1d5e0a4c42f9229270d001612982351d7608640648eb7030600cc756835303fa38ac17c80b7004606740cb83c9033e0a4c42f922905aa0b6c00286ed30a24d3475c82cf1d690a4e0fe8e2b030600cc75682f915724b2a147c38d1d79094e0648eb70956094c759800b046a3aec0648eb703fa38ac0c180331d5a0be455c828f1d4a091c75f85c31d7a517496584b5093d0a3e11a8ebb0432032475b80331d5a060c55c81fd1c5617242ea8ebd1d7e070c34891f10cf23ae44918545096a517a129c00b01923adc12282490df1002e11a8ebb0432032475b806b030600cc756835303fa38ac17c8ab90046094c757828f1d6a00ec12192c910be021c00592291d720b54297944f07963aca147c0c9096a3ada129c219030600cc756835303fa38ac55c805d010a49840fe8e2b030600cc75682f9046a3aec43182431d6a032475b84b30cf1090e01d8974846b0324cac421981923adccaf82431d7e060c0198ead06a62ae40fe8e2b05f2086411a84031d66032475b806b0a32144c7608eb9011e22b2121c18300663ab41a98ab903fa38ac17c8219046a100c75980c91d6e01ac01185170a4a147475d8ec11d720ddc923423581923adc11a8ebf0a2e12e211ac0c91d6e12cc2e18eb5097207f4715803b018a032475b818300663ab417c851312ea3ae442f84fd30a108660648eb7016e008c11a8219032d08d60648eb7016e008c74d819d0433175433b8ebe83d707340cb41318de201d2064c0c91d76060c0198ead06a607f471582f91572277403ac0751d810326248818300663ab41a981fd1c560be455c8023328a094c28a8ec12a161bb40648eaf011a0dc407380671d4a04c44df805d12ba4984964935310be49d400292cb02ee0b52098c24504323aca064c0331d5a07f4715818305f20d4c28a8ab92a161bb4ca28ec10922094c05b829301923acc1bb813104323a949bf808b011e3a9c75c8243046e113475f8ea932ae19e44608913061a07ac270421986ee02dc0118e03047e091c11c8ea71d7e3aa4045934f01ce1e5c3ca94cb106e08640fa413180663ab414980850a2a07f4715818306a60be455c805d016e008c4ae926126a6217c93a85a925960b540cf8177026103260198ead0526021428a81fd1c56060c1a982f91572017405b802301922574930935310be49d42d492cb05aa067c1e98131832e3a92064c51503fa38ac0c180331d5a0d4c17c8ab9016e008c1228ea501920b5445d922910be206c9658007033e065c2d49390819300cc1e58eac806704c41ba8ec10306032475d878b0a320db4757808506e63acc1a780d700d22ae40fe8e2b016e008c11a8eab052a)))) (q (q (ReplayFast.packedGroup 6 0x1407480b700460a748f58ea725be00e4755832b237d01be00281111d76004c7568003000e3a940fe8e2b00e23aa40d48001018e030c074836324be3b04037885f252e390a009c0b7004605d40038ea5000a000c0fe8e2b00e23aa40d480e925a1000e0fe8e2b0dfe00040fe8e2b00063acc1aa83631d621f0476040038002031c0fe8e2b0006004ccd040718002031c00281fd1c560434758835306aa3ab4759807100060bfc0098eaa80e30004002810d1d620d5475983511d5e0d5c76083531d5a031c06180071d4a07f471580711d6e01cc42f99770b521a9c2da8ebd08723afa039c00503fa38ac0038ea501d219ea038c00106aa3acc1a88eaf06ae3b041a98ead018e030c0038ea5000a03a406980cb03fa38ac05b8e030e2a457c1eb83dd2dd206bc2d4995532ee217a000c0071d4a001407481fd1c560004062807100e6515a038c00103fa01dc002811300e2656203bc001018a001c752800501d207f471581111d7601cecb680711d6e07f471585170a323afc7608715025501c60038ea5000a07f428a85230a423aeca2b8ec101763afa009c00501a20a5417487ff019a032c0fe8e2b016e380c1eb944506063ad40bf8eb0801700cc0bf8eb48007001c752800501d203440fe8e2b05ce0bb48fb8eab05fe3ac4088810d0e123aec7548eb702f2268a000c001000a0344aa04001800e3a9400280e903fa38ac02e8eb3048a0004758810d1d5206a40058ead07a64b0c0018eaa80170004758800b1d6607f471591f51d5600e400280071d4a043475481a902223aec12280e900ba615c757934710c649f2000c00b03fa38ac00082ff05f201cc75582951d59000600280e903fa38ac02e80071d4a3acc122800124c249d44ae885f00263ab41e986ae8027002c0fe8e2b002600e47558295000a03441734013800e3a94759824503fa38ac02e800501d24944000c00b1d66001c7528005019a07f471580b7010a021c00080091d5e3ae40098eab052e605475a807300e2217c44481af274101ce00280d103fa38ac17c82e71d5901c600280e903fa38ac05b8023048601bca2b884e80273acc0fe8e2b000e3a940d781fd1c5600240038ea5048a001407483cd0191002e0038ea51d66091400280e9019a07f471580b70792002c7568013010a021c0048eaf1d720a740388eb5302a3aac0398ebb28ae04447548eb103520322039c0b7010a3abc14e80871d72001406698151d56002400083c9000e3a9412280e903fa38ac29e80771d62044c064945d00e6217c44494ef0b5212cc75b8a531d7e1aa421a407383fa38ac17f800501d201ca064c17b241e61b203bc0071d4a00140fe8e2b021a3aa40d481d50602271a038c013001200041e480071d4a091400280e903fa38ac0388eb1021a3aa40d494a1257501c600980831d4e00241e480071d4a091400281fd1c5602dc011807128ae3aa4cb5929880e30f240038ea503fa38ac0388889035e05ea038c1fd1c56217c181824280270f240038ea5048a001407481fd1c5601744ae92611142490c00980071d4a091400281fd1c5602dc01194571d524af4753996b1d91004e0038ea5048a07f471583c9002622347584033852a5112009c00503fa38ac0038ea5079204349428ea88007004c4ae921110be000c95d4013800a001c75280e903fa38ac04280091d5e05ec8b491ab1d6a219495c400b800e0b341f14007800a07f47158007021a3aa40de800b1d5a07f471582fb00163ab4009922900660f2497c8eaf000a001ca368eab2aaa47cc759400b83fa38ac0028007021a3aa401983db1d6601dc757800b031a51b47558301157500ce003800b000a07f471580331d5a1c2c3fe80c88067008c05b8195000a001c086800b03fa00cc0098903000a001c0868ea902223aec00585a901d207f471580b70a2a514c9a88ec11d721ce4757835900e208f43b940c98026240c0028007001616a406881fd1c56380c38591f50dda3aaca7e92930ba20a3475b92b7093900ce0ef85c91d6d004e0028007001607f47158e0300263ab438587fd00663af42e091e72526001400381111d760434754800b00663af42e28ebf0d2a004c75688a101d207f471581bd330609ba019c00b000a07f4715800700263ab438587fd10be043475480e9019a032c05b8e03037e1b5c95c8eab1d6a47d414a83d92889004e42f81fd1c560bec0028007021a3aa407481fd1c5606f496540078016001c75b85d51d7e172475e81fd1c563ac40198ead05f2001407486791146248c0098ebb0a2e1a442a28549096a517c3c58eb51d723b0412187010885004e00580071d6e175475f85c91d7a3ac40fe8e2b000a043c75481bf047a1a4c39a40079d6200cc756835303fa38ac17c800b0b52001c42f89032452032409882d70026126a064c00b0b52001c42f890326a23ae475880331d5a0d4c0fe8e2b000a03a417c89dd1d8248a493d80d1019a02dc0118ebb0a2a4d9c24b8eb500260b543829815052e3abc1e5934b1d65001e0fe8e2b1d6200cc75682f9000a03a405b8023000e4a1c0ca400783fa38ac75880331d5a0be400585a9000a03a41e480071d7e1714147400786a607f471582f9000a1484064823d1d52515c4ba86af000e4e4445d40c9800a03a40fe8e2b00ba07b409881eb1d7500ce758800b0b52001407480cb03fa) (q (ReplayFast.packedGroup 6 0x14bcc014ddd8c9a37724d0c61f13410b5e2b082d69d5314549b34ea78666474a062c42301893a9632b971a9d37195ca0f4e978eba4e2a74ac1c730a93a0630498ac9ccf16b4c054e5980d257fa72ac60527f1365e4028d96898b2114ad1421f843e1312725c7553131390e04098609c7f15d4c504e2d820a634a715c029247938263f397509c0f0194bfa4e0587525e5a701c7552f1d38063e9958a9bfb1954be04de98e9e54a26eec41f27a537563f094e29b971d54adf4dbda44a29fa6cbc7e51bf93416329972899df191c9ee4a3f8c7e28fa661c2c505920a5cc524cab82024ef25ebd5f31a9d2dde02b91d496eb08e40d5826e84db03b41364b4186ce51c259ac23f30f52c3e32986bd104e141243fc05f048a21fa57ec255289d2be63e3957695ef194c3b085552d312bd64239638957313542678aac95430dcc1764a9b8c8e11a42fa9406953305740bc4a5f8c8a5adc21c4a538cb2055c508c61f27e9282e29e84db323527fe459841293df0de429e879293bb1d7c9c949bf88ca54c24d9c669085a49a24d7c7e70ea24a423d9d291100e1ecca7449a78ace569410c49a3b112243414149a182b6120c2d1438d8e960e324cfc2e3054925fe3b495cb2b9925de3eb93de92eb065c935819c92e3619c9b185a092ab11c42cf495382ae077a4a8c61b27a9253e32181e72d8d2486325965685ab1f5c16a48ff8c3623fa489c7f72391243e29e86ba92171f744ff48ffa7c628ac2ba88b1284123f630785dc86db1f7c1b646b9908e194c35c48f9877a05aa47ac96311a21b7440e900c91bf0504326820a91af1af426481d691ab1b7446f888e91a758646b748c58ffa1782460d83502b2476a45fcb630e922d9a194c421012a193c8b3832888070dec20148bd8846500a45dc7430e7a0dc61b88784916f25fc3c748b58cae167a459c08524fd19ee33d8ec51d8d22c635996b30d6d22be0868288912f1784091937a91231da4aca89710de9223e1cc8417077122361f383e906e62132442d73f077d21f61d096e090f710ac32f963c90ef192459a437d8eae0df242bc42d188520ee3468c4710766492428c18d23da0b74bc397be909f197cae6483b8e4a17a46248c510bee20ec563484b936a1a44ae6483b8bce1e1c3958c4f17461d243608c570fda1da4ae598b32b9a10ac32f86912c7a1e3c61d898312de5bba40dd1db270a056499147c18bd22a6a3dec751055e258c46d964a8f2b1afc3d7902d0e7d1de63ec86450bee04fc3bc87948f3b34d45318ae28f2b1f64322813f27011de63dd93de8ee744b49ad47358ac21af238bc6c10fe61ef22efc5df29b20644a3047138fe624dc4b590b48e1b477c4da88ed128a5c64208470b966610645a847058842106c62146ff80d65e8a37cc7d7281d1b5e7b88f6d1e9a391c7b094991ecd001628f80048d5f3a5c2768e948d533b347eb46a7884a5d9a33dc0911d8a3e7c1908fb48cf3007401581688cef0344b21466b82be0534aa540b1820202c22ecc8153031175e2f185c909b1174607c840d117d05162c581448b93149c27345c580ae014c11841e5810e07922e1c1292bd9170633e86b50a5217722dfc3a12d525a0229dc843101d140630498ad0aea1f7c38b91e281b74f6415e80da89fb106c9f391e089bf0144b0d44dda10213bc77b44c5820212e602880ac82eb20c441a817528220f12259c8472835127e3f0978b0fa1126e3099320892f19944aa44618c7a1994a4a8632888b1d0c1a585330a01110e6ca8df6887700bc18b83712a7910e62fa9290886b00ac00d82c688071d343b495592b050e362a0878e86ff1d74423916286db211ca1143398efe4d92196c4232f160f12193c3a102b20f0a18dc3a1077e4fec15d819100610c363d887ad0c9a4f7a185c42704590b6e0c6860f05b20b8c17282f505b615ec25685e085eb0e849f5860f270a1104177c82b106a633a16dc2db05bb015c02681da85b700c40a496f485b30e848f142d784fe1aea16ac64d027a4f7a169c02d003e059a167c2cf16ea04ec65542cf827a04fc5a0428faa660a3c2fc85fb1b2d0b2e047853128dd0a3ea99828f1b950a4e2aa9184851f54cc2fb8d9e851b19846ea426b9b7a19a46ed42539bba36fc6f4423d847a2c6458285e9161d090e12b91ea847b08f4b828b00847b17d457e423595ea2bdc2fa8af884331f1c3e783e6840b038417441fd9c0e3824ae841ed8e921b043c794d70db500ce034803283d7217cc4541959caa392a0bfc575316d05e630493f282eb11e4246859d297504c6210875316ed04ae2108753012a193c19341138fc25fb2088c47b310d036e3b186ea819317ac2b484690c96163a062c2bb02ca0f1205dcd050c9a19246d840b78062454423a989a80ef5ac46778db080eb204c3eb974a80e71d94bbc40719b2a20ea037c7cd0f8a0f92011d5350366070c71f401381f21372005cadb15e610b456e40079052426a002c44b09bd000e3c285330e85000600183c900263ab40038ea50002001400591f51d5666a4c2b8eae801707f4038800100160012001c1fd00e20004002800300173ac4089835700e9000e0098ead0002001c7528005019a032c0fe8e2b016e380c385806f1d66000c75799a906ba3aac76091f5052a1c4c1eb800a800701bc75980131d5a000c0038ea503fa38ac0388ea90352) (ReplayFast.packedGroup 6 0x26b46814015802a183c08b81a100d203aa035c5e32f621782034c18d100201a403580dd0bc211043e78d7281d7005408b882b106a183c07586b30d7a19f413f81a1040e07bc0c6880103b6098416782f18bc20bbe10c837315f10b3e251818d00f20462130c18d1002110410c84c31edd081e30790c303e312d4740411981ae5e1c08c41ef952a109c21181ef24461104917837323c60ea4c859567068507be0c68427084620bcbe997772efa39640b7990b2ace00645a0834283d740a43c5905083c733341f98c82808f011c5a841178c1e0bba075c0150c1e03ac08b8ef7031a10f208bc0151056183c0758423022d068600a860f027320aca068138822f5034b1e9560808f011c5b540eb8d5619f433f80eb002a183c21384231056503408b81d903ba0194025810b02de0094016812701ce046409cc4232ac1046640092053241045e211882b281a20b2075c015084620ac075818d101e5582075c60f218620ac47f86ab09920772023c42d169100d60758f54802b005421384230c1620ac01a40438aea3ac437d88c4806b28ac71f81670246430c25a880f2fb2637a00ace6d0c16109c211883510560c640b580150cfe19f40fc811700ce17540218f591eea020c03180350d7a3b9c7b084ff066e0d0419f8e2d046e3de47b48f631eda3dcc28d844d06a20a4402380f903c64a7201ac063084e07e47ac8067063219dc355828123324f042208f7b01d204347238e5d000214547b6803504820d5408c886b03423de2021c42703f2108c0f881eb03ce40fc021825f040d010e0318423084e07c40f581e7138a07e40b5883510561af477384ff066e0d0419f810501ce0d3c80290472052407480780f900860a440f78261027207920f7cadf15a907ae1678aff02822b5a08bc427002a19fc0fc842302d639b43058835105620cc08b91f3088248bc14083770d7a3b9c27f8740822f109c00a867f03f219f4211816b1cda182c2d4883510560c6408b86bd04be0a0407481070202043472e82071eb23d347b68e47000207bc01a8f6707a60be4a7d888903d5081e0f8820702762b7a103cc9315aa226c64741f1990a2ac456941ef905e3d647a68f6d1ef6391c000824100be0d5401a81191ef20684aa6886b13323dfc28a886f1eea490c2e9845903dd068627484f329fe3dca08cc4ed2135045e21381f9084605ac41991771dce022427f833706820cfc7168105022e039c08c83750e8104660f88119200a3e1c817901d201e40a480981a105e24e2208cc083040204647cb906d21064154831907720b2017c225804307a60bc442a41f19ec23d647b88f631ed23db47b382f10ba1045e0b5806500d2270c36b40158846109c0b585211cda182c2d4883510560c6465886b30d6e1a1433b80e3049a093c72490810106045c7e78e5d00be046c59a84ff066e0d0471691ab221a435485591050522005208bc60b0a4232c441588350d66109c35b86770d0a038c126824f0632108c7368e4921024644c1585dd02d620cc00583c910020fb474e81171efa081c79f84ff0e79045e2d4842710723dfc7f98207022e306c7a0888b09fe0cdc44a914321ca10340f85081b0561774827902f1072002c828880107da3a7638a855f0f09392641a882b0d6e1a14126816b1c923e1c0d28f589c9320d441586b70d0a09342ee86b302d639240f38c93281a0992724cc851c9233da642c13b027a3212724cf7d0c5e3de42aa85e28a43182c21388351056392435986b70d0a097c1268af30a4264c2724ce9d1cda182c2138423106a20ac33f81f921021af468190b51c922bca861c5752841392609d8d5103ce3d640b58575284238fc26481670246392285acd030c164204213867f03f239b480281e71aa14206213867f1d3a39b430584230502041c8408d02a137144c43550818cfe097c0fc8d5115e6079c09d99311cc23d6471f91b3035e3e1a74ec423193d39b63058427084620ac33a4685b10a0a0435b4675a81a4032290c5750d0a508228ec8d1139513c62158e6c84cb40344089597082a19d46a78d3515b2340453c8af10c7e079c2b5852111364f7c495893504c209944a188eb113e238431b863321723774447851d085e13c474e4675a01a2044acb84150fca0ffc57389cf15c62b7431f81e70ad605042c893df125624d48ab894311d6227c47086370c6619cc85c91e11bba223c33a842f09e200fc076886a9963109c41a882b310a564c35b4ad995b2633409e813b19612b665828ab502822b626d9cc83132231da5c0cb810c9236ca5a1c64516852ede3eb87d9176d41ce41594c0a05b1d246524bfb97f61d245fe500d96762acc1ff8b689faf3ed43a48ec49f6b2fb464d83fb15dd2d4e02681d495bf05045714ab195be2d4c09f8ab095bf050409d8ade87e70fcc6804f9f8cbe264494d89869eef1cec3e84f5d884e108c417959930f1037e06f8a3a9e9f1f242f04ef789761772764c3fd17a93b1664b8aeb07f62fa22e3c5c71ac53b063aa8e4b33561cf275fc42d130d3af63f4856f0cc2201ca5c85b69d7736546f54eb98296056c018426d846e09b247fc65111fd24863a7892091bf107c46f45218c7e3d7224dc7fd0935134e29084d28bfb03ec2fe4eb7835a643a75ac0fb2aad3ace3f796489d631f7cb3a46f78fce1bda757c51926113ab63aa96109d57))) (q (q (ReplayFast.packedGroup 6 0x5c1fe8be5106a005cc7183fd002a109cb3c828b04160f4c20a831907da079c15943ed884e2c8a159c3fd056623bc49783f317c10ace1fe86d5073210449e6835b17c20fcc49a889f11c2083c447803f05650a2e00a8423100a5dfa105cec9002d019e3618f5c804315d40bc86091d023ae4228859e802f0fb4211801507a6005c6418c95192617ec13391e1113e257ca048c9e802f108c56a80150846109c00b8a270415005e00b802100ca019c14581d503ba18240b7420b8846320c1f680150846109c6c283d3106a20bc20a8613192a324c0f3845701d6323c1f9892b126a250c44f96b90416197c12f93e50afa010a22bc3ed0846324c0f38015192a205440283d30fa620cc20a8c770fd60e6c22b95f50ad60fcc495894311d6214c9e284130d7e136c182874288af201421183ed1926079c40a8015084e36143e98835082a4dacc718c8d192e1d3c41188f31b66234a1f9c5f5139503ae2ba81792b0e268423880eb1d725e1c15091e287db108c2138b3a87a70054213842308ae0fcc1f683d316750fb6402977f0bea5e6a1e9c3ed036a097c1e9842308ae04dc95f8ad487db0fcc211801508ae0fb464a8c93191e079c2b58461193d0ac645582b087a7108c22b83d318ed115e21384570282554222bd66907e720d409b970a87db109c41a8423027704dc5a88c83028204ec679817915b90f4e21183c92ab90da623e837c86ab199413043378cfe647a178c8010bc20864034844083e311040f7c3692c15078e2558e8080d320041784043831a0764c1d804b02dd005600a85e7084e108c41780691c7e28ac861860d008607bc5218a4701d6078a0f7c043082a20ac41788350846109c00a85e700d207bc19b8043002a179c03490c3145638fc2138423105e5df40f88166866f108caae41ef8c1a430c5158e3f0aea2da46a78a7f1ade29ec0f380eb1162337cbc08f9e81d75df4a3f816701d65e1a021c0430846109c034860d145638fc3e6833703dd0d063218d4e867f190c5734337804a035406b8a7f02ce11049f597d483df1b4c03480150bce1f1451d90c308ae28ac71f8031024607ba021c043082a20ac4178423084e01a400a85e7218618346498c83067e32743e98b3b0c8611946878c99066e326cae786e5192d0cfe59d81e70c8632745158e3f067e059cbbe8de0867f289c5118c9f1c7e23fc32f870d085a31dc74097c728fd0cde5158e3f084e108c41a833723665ce219bc0150bce430c0f7c4b51d15010e2118415105620bc21380150bce01a43068c9d1906289c5118c93218628ac71f81ef0f9a552c091804283df1ff459d81e70c86289c5118c9f145638fc2ba976502ce23fc32f870d085a31dcbd380eb88a23a02034c0150bce01a441a882b0d6e109c21180eb0d0a0934127982b0c1a4fec6f040eb8c1a108c00a80690bce20b407541a199c20fdc5f841398f064eca075c82b106a3bdc3594069802a109c211882b0632197c03480eb15ce34ac2fc94c11a9d03ae0758c8f15c618341ff8d3481d7343c2f3882b0cea20ac20a80eb02722b742fc94c11a0104e62b5863f0fae079c3198947129a4704497889f11e6183409c87e50bf21c3403a8ad5085e0e640a08ddd279a0ee44bc859300820ff42d9413995b22bc40e091e081d72bcc2fc860d1add01a632f8427082a06840348b6b1a06354469b81e70aaa157c6938d6d0e9601d2034c0150bce19fc09c80691056298c0d0853d0cbe109c20a80eb14b6353c5af8d2b0c9a15542af915b1a3635343a5969f135a352c21582e52eed03ae21380eb0c8618fc5ad40eb81d620ac09c8a63031a200432f80150bce109c20a833f0ace1eec2b585e11a6a2d6c0f3870d08560d0431a84db14a220ac09c8a631a6a03ac00a85e70cfe01a40d0865f106610540f7841311e626f419b41ef89b6294433e867f060a1d040f793c726dd0d062118c8f105604e45318d3501d6063440081a10cfa197c00a85e7084e20cc4a6894b11e626ec9e68e2f060a1d9c3a084b109fe0a4c035433f81d6108c4158a632b2e343c32f842710660cfc69a8c8f16b61f941cc81e70c66251c4a6894b12f223cc4dd86bf279a38bc18287670e7d0cfe0758423105604e45319597002a179c33f8069031a20040d08d0f0cbe109c20a8319067e157c6b58b671936079c4a7839902821c343198555085e251c4a68d232382227c479874f077237749e6803f07fa0aca19fcd0f0cfa19fc32f80150bce1554035833f0e961d244e08d1f22b60c4499d433f884e20cc20a8973129e26d45b489eb066f38bc8ad8311296d03ae415813914c600542f3867f00d2063440081a10cfa197c2138833148e2d542aa855f22b633c40358cff0e9603ac188842b03dd04e600a85e702710b3e32681e70ad60cfa0d0c0150bce108c41581a1059e503446942cf9056068400a85e7106a1af412f842708460b3c3068336867f604cc324337882a34045b48c9d1a9e34d466f81e711be22644c842cf84be197c2138423082a20145eb95f503c6566c31f856b03ce1c34319842d129a31dc44f88de84c3079c321870c83df1d0c3a087cd06ea35ca0d0c82b002a179c33f8069031a20d435e827f0cfa20cc0d0844101ce0b2cbe9808d0e85068600a85e70cfe20d441586bd0cfa09fc0f7818d03b601a440082ef059e3dba075c4151a02) (ReplayFast.packedGroup 6 0x52443ff809d07b21c7c37e88b30fd65c1c25b409d809a489c06894910e4a027243ac45f2d511aa60168133093d08d676686a9046a3b4204ed853009a489c06894910ffe0a5404e871f05920e8446f928107cd0276026922701a2524438184c330a6013491380d129221bb408580e92682519c2679775052a019438f932305920c6421183a123b623bc22397072d5238ac2bb845f03fe2ab411784d70caa21d404e8ecd0d5208d62798fe6813b027411a8feb0a2621ba11ac28f046921d6ba48ed490df21bc43a925b125212642a28fe10d3a3e4a477d853009a489c06894910ffe032cbba82950dfa12da46fc71f116520b63b2829282f720b40bd426da1ea41848128f1b0d3a09b246ac5eb0bea303a469c04d25ba22ca289c5150a32144c89748c78bfa43e245fc68b0d7522ce14a9323059222c621183c091575dac1ea489b87ee337244ccbc717aa10b45f848958f16198a435c5190f161522417c523339120b62d899c88fd7071c0919249032d1e7618095428e2f210ca06470d8d7a094435946fb8d8a04e445d46e58b32465236cd30d0abe5d122e6d56732061baa24bc7d90fe60ab438b942d2c4d0bc63fd926b16c20bc42f391c910862dac5b3872516ca1fb43b4849716ba5b0c3958b632b962c8a24bc7fb05e2179c8e4884316ce2dac3928b650ed21fb43958b631646572c4bf887b2b290bc69358b610ff60bc45ae849716b62dc431485692392210c5b58b670cd21c945b296c30ed226d44dd973511a2256c0b98a8f26c21a8224bc2f116ba49ac5b087fb033e0f2431091c91086125c2b3967916be1c945b586690fde2d9c5b296c30ed226d44db89b913765cd494689451276216c4ad922d2d1e16dc1c6869f111614542499906892f1fec31091c910862d9c5b5882905e22d749358b610b3e11943928b652d861da44da89b912c6216c1c68b59090e2d8c45f8e7e85e3298c41482f126062d6a178ca6310862d9c5b58615031a49ac5b086450db22be45af82f10bba130c384983b16ca097c3b487ed092d0bc60c682190b9a097417846d994c62dac408884316ce1fec30a818d0bc21b9436c870d0f9a478c15086fb2f551c366ea939b16751b9639588be8db31b642b58b5e8db31f5c2c0926b16e225cc4da895716c24f7c09b86e516ba1c9436c8b648dcb49ac5b08615031a07645b5825f28122d7a36cd6c316d51b5e32585eb1c1119d6323966c8ccf204440a8d148cc736746f98dd30bd236e231ac75b0da60c4c39f46338bfa40a2120c241047e08e41228ffc848318cc11b82411f2118cec378f808bab17547cd82371f11175611f82392011174e0d781a51c8917467a481b71ca10ffe11f83ff24b64d9a2d9cea90b2b4eec9ae4521811a231a28ecbd9181e308460b8bcd180a10b433882ce8a17331c3388cb489ff37146f644f18da21b4c75c44c9879e424a25bc065009662f2258d1db08791186b11864d0c962dca22bc5192b6d0ffe042835124c10fce41888272e810fb604280811e1d0d6e32584690b2a58ba159c5ad0b5e3f2a145c50b2a6e1412132c2651b161d4c63742658ea21d3c62f416b8ea21d3c622413b86260a92093d8b70f964fb2033c61f0221005e18986d3054900561ff8017002a20ac0338d59281a18541458ae880cf019c41580171a9e09941ff4067802e04ec0938d35106a638c00b813b1ac2049c69a80670e9e0aca033c13b002e049c69a88352e1604dc03380171ace1b0468083ff2c3e235209dc82b002e049c40783ff17c20fec3ce41279056049c2f3940d0bee16041ff8017002a109c2118d0116d22bc40f3813b07e65ae44a6889f11be097c021413b802e34041ff842716d2079c2c08423324e0fb485c80152f023e82093c3ff002e0054213842306320d6c0938d0103ce2da2093c3190846109c00a801707fe0d6c41a882b0276079c093413b8b022d4409d8a63050a05ac56e82670c223d821add679105653042b585811a022da453c992707da272c85c93cd125624d41ad8943113e238431988df111e198c3338269052222ca1ffd07307fd11464098815190d0ffe21180171939019e00b84230e4a019c64e420b91da251420887bb12f9019e00a8017084e1c94b38820b084610543ec8d011a9e356440a81e700ce649c69a856b07e65ae44a3894b238224bc44785930e3e269436c8d6087e75db46b743ed91de23c4497889d1296272c46f86932d7105fe2b581e7102a01d49ef869309f9019e00b87251a02082c6a781e7002a356421396710ffa20cc6b783ed07e61dec6b587490e963584692817f1c82182403343f3b18a4ecc18284db279a471c9f043ed9a0220543ec8415162e263c18296f707a71d9cc6242b3a6d63492145c3fb17cd09965f283fb2d7e5032105c82b0846109c00b8b691676049e5318ab307f62c8a075c51d1329037e66c874f199d005e1598015084e082c00b8805084620d44178415024e558430280df26d6561c238970b09060ffcb3c8815100a1f4c075900d1b7a59dc5738167326a079cbc381230e9e4fec278898e81d7181406f958701d63a04c7584b73075049e145801707fa2f841f6801707fa109c10583d3100a108c18c85f507e624d444f845104be049c0219560824f09946d040438c2606340ec8043005615f4093849b2f55114621391e116450fb6afc80168567)) (q (ReplayFast.packedGroup 6 0x1bf438182c902aa0eec1de87d1138a294428985d5115203f424e9143225e17f484248a99152440a24ec08700be2204908890d023661ac8214457a93e0d9c391955a87ff14640aa86ed033e0f243e889c514a20ffc22b849d30d60a0c2d8911e88af115c81d90330896292a528d16102e1292e28c8633207640cc3c580fd3211115e28c805f010608fc08d84572422291e07d906087ff242492d91ab124648b4757863287a708ec14a804d07fe1c7c16483bd01d24c8c37e876700ca0f4cc2b8335138a1cf228fc51f2235290e81b90271dca4ec4822417db39205f21ffc7670986135411d80e909ae4b74020817300be133c14a804d2a7255f4a5182e92f520384072806914861ca499182c90ebe05240aa87a903ea211c1208689148e292c89990fd228a422489190e32096148c2d880f907fd292e02f84571385291e0428083203d290e0268295008205ccabe97a914860e063fd83809487528c4f5872e8027017c29185b126ce004c83a4a3ba1e643ec867902721da16c42068cf48c6740943198ffa93d71d9c52649c3a1ee44042fe90649383243473349058fd21f946a240e9b0a6013491380d129221ffc08580e901a6032c11d9249268246d426b92dd008205cc2679775052a019426187250e3e1bf438188a126460b241dd83e7317e12dc8a8845f088e2414b9986b4920b0c6438186fd0dda1a0c11e873d066a249c4f58905220227048314905938644dc8a491270f1624124e1c247161206ac83e89c3211d27ae84389c12289270e1ab809c938306ac58449058506241492d886d12464d74c1b8f348a3f017c8798f2d225641ec1ab851f04724ec24dec68b0d65240603289009143200445049019002130c450c5e11d161f3c147423b852a2284bc194a32afa013411d446d91162404236497da35a66524afcd431ade19c46a749358faa1f5c6da4927810a02040438f1081e303c407d8ef8924b185c32885a691f745442d248d3885a33fa463d0ef0b6243a2460c44901390a3eb6597da847b0a3c11e48a9918e419a453c5b10b5e43da354c6a923d52286026871f052a4c8c381895e912b22542d886630b5e43dc899878b2275225602f88a10b6a45148279149112a4402450d131207e44e487a88958106115a2d9c5b30b6a16bc88445b3a21616c488a443799a6350c1fb8be284e316c42d940bf83fe4ea204ec0630a46497204dc7ff0d25010614a84d509ae0104abe82e901c2039405f868d013a10dc3e488010d1209c439488d301363e647f6869d1fe109c614a80412afa10dc3fd827090d73ae42d14437852a0134020957d2f52027434982c90e520e0421b469387420f9a21bc29504e35e0ca51827087031cac1f383a1059109c6526872e813b0a540209783294655f404e804d038e08ea05fc29500825e0ca51957d009a02fc11dca4d2de902fe14a804105d20d3cabe83c92f065ea4a519539013a135c26184d5033e133c96e81c700d202fc349806304763e547c78f9b1f323e3428a80fd0f1602144358927123e23644ae838104820c640928aaf02aa4a9a11dc06304e23fbc7e18fbb1f9a148c07c8085047661c2138c0fb0a2a018c21b8fbf1fa63edc7e8886b010a247c492895d114a0904138812503fe2aba21bc0fb047609bc45388a1115223ec4ae8929086e021453685490ed23ef2349cfdf1fca3e4c7e58fc101f608ec435971704dd02fe32f86bb0d2602fccb48fe51f263f047dc878b01f6021452e9480817f02fc7e646939fd63e5c7f98fe11f9e3f1407d823b00c629843c5917c8083027426b84c309aa133c026829500ca1bb4392871f26460b24211897d126a5bd496e815d0082197cac286bb01361a4c7f58fe11fb6145c4e282831fd2496c27589230a8a03ec7cb4693888605fe69d85eb1a59026e32f809b0d2664b204dc9bd1fd50106026871f26461c0c02083333189026620d817e80830a540269775099e027426a84c300f6135c38387230e4a1c7c37e870326460b244be893505ca5bd496e804108460c6403289c3067a1d944e28235149608d41d083e702ba0524376819f118226642239215112a0974073851113d602647e18f8f01363f1204cc23506ae026433189c093d708d47f78f9b1fe6026e34e809a81330d5c3c58f951fbe3f647c28ed300c602624e1c935052a013438f82c92646108c26a809d099e01944e18507138b023c43a88c093870a540269775099e027426a84c309ae1c1c391871f0dfa1c0c99182c912fa24d417296f525ba010449a809d052a013438f82c923ba5bd40ae932308461c943919775109221be32e883680830e841f391dd00f61aec12e87d103ee556c21183190082023404498a50692209c35e40418d1a4774376819f00ca2304073844710ea144458793a9046a026c7ca8fef1f863f7c7ec8f851da6018c0208e868137026c07880fb1d85026e43785451246249492d88a5093209b47ea8ecf01363f724e0cf971fc23f147ed8fe91f0e3b5411b8063276126f634a8f96926b013438f93230e0624d205fc2491f2a3fbc7f58fdf1fb2149441c80be9333126c2bd95da912b3fc47f68fc7112a3fd24bec295009a1c7c9918703013a071c4afd6f5126b615cc6248ff8c8634aa477c41b199a4c5c5ea48df99b235841fb8be887b32c8c5a483f716d102760269775052a614c91380cb01a2) (ReplayFast.packedGroup 6 0x4e776820904023b62006ccb30a1632ea002c04d052a0194267804102e608ec26b80e9033e01ec26a84c3000a0d3c06180c72922603437687070e3e1c8c37e870307924c8c164814902aa026c0099215001a022419d8333275245ec274844710ea00a405c85b13386126205cc0b921f20d7486640b986a20d5c86f4029818e02e401480bf21ea0d4486e40299212496c8d58923245a07ac2a3400d809a0a5411d80e9098600141a79491301a1c1c37e87030e3e0b240a48155008205cc04d921509ae067c03d84d50e46004c991831907921bb406380c325ba133c006802901f244e48948f410b2a02fa07cc0f9023648b40bd888b223a3cc4436935c81f3410c81c82711dd500a606380c306ba0d5c07c817d03ee16c401441f7a04a1e9480c417d823648b40bd888b248621b4451826d0f4a3c3c9ae90d881f303e491688932486243445180bf04da1e9486e40f9a0521e9480e40bf850661ac88f4029905e0602009c3c90dda031c0619775317e294405f835d06ae00a43d290f321f6004c81340bfa09a451c00991348053438480d90db0027046c0bd400d81d200141a79491301a0a54026871f059208ec1de80651389001614a800d2f521c8c98f800480233cb489584ef2235001600980e904760a54026800d2f521c7c16481550292057499187030dfa1c8c39286ed23ee0f241eb83dd09aa4b74008865f0d76130c02081732b0a091c0cf84d7099e5dd403298bf0a262944014917b088e03e49d484e9112a060444588931222243426980bf2256146c002911a81f30a5438f82c9077a057438186fd0e461c9437683c90cbe1aec0b99585048e067cbba892701f2127405f83ff013a150c33180f081f31c4438f932306321bb4123819f00be146c521851f023616d40be4029805215fa009c23b052a013400697a90e3e4c8c38186fd23ee0f5c1ee9775066a144c39e400d808205cc14a804d001a528cc2b871f01360b22006c4d504764b7407480110cbe1aec261804102e656140cf84d7099e013414a8065001a1c94383871f0dfa1c0c164815d02aa026c8fa82e701ae038435481f7002603e41e6910683ef03e405f81f70d2a110c1ec83f711de14720fbc3cd20d103e62da8436801b03a4261804102e6004432f9585048e135411d819f09ae4b742678295009a54e4abe82e92f060f241c080e113ae004c28b80bf0b6a00340c080fd01f6224c83189c120bd02fe05f80fd148d02fe28b824700be175482186331ffe40643c5808522f9004e123819f08ae28ec292801320f6436c07c84dc8027149412385b5001a060405a80f91126490c843890d0025004626184d5047603a40cf84d725ba01040b984cf052a0f4c27480bf002254e4abe94a305d25ea4070806903ee09044eb8a3b01f2421c82d906b2006103467a85b120f5090612083c909da148c16185d513ae4122276c3c921b6441c4eb903d268623dc91644dd80be175490f903d03fe05c2161c5230b620036a63800d0a11090611c824520d507de0b980e125ba07dc4eb824083ef0f2496e81f701fa03ec831906120be25f4c0441f7a5ba05cc03480e501c21d9c02681f702aa0b0c55582c883ef067c28c83c90baa017c9d489d71c8618cc4ae878b123e15243468683200e413c75a9040802308ec074804d052a1c7c164814902aa07ec1e984e9017e0134bba84cf008208ec96e84d701d2067c26a84c30dda1c1c37e82950e3e0b240aa83bb275207dc28c817309ba08e42de80fb26460c6402f806500220f24c2b91f505ce390c06b80e101ca2664345923b1385004602f85d50bfa2204908890d0022126481d84ed1dc117f604080871dc51756041924e8b7b08ec14a804d0e3e0b241dd86fd0e0e5dd428944dd89ba3bd4289c08f0fa2117c25b44dd89da13ac77941f789d207dc83a90890fa2063c26e41f78472144c796985f1e763ce42d8817d0fa2046c0fb8ee48a2708e404080ed0a26448488d85230b79144e04084e909de2304899912b0fa2063e29897b0817f0f4c27484c309aa03a40cf84d704764b7402084cf009a5dd414a80bf0e0e1c7c37e8703059205541dd93a9031e451c89a908b224a3cf43e885b10472112407684ef0a1244fc28897b0831f063c28985fd225213cc7a04513a23a13cc798418fa0f213cc77d40bf87a613a426184d5047603a40cf84d725ba01040b9805f099e013414a95392afa528c17497a92f060f2407080690702115c454818f01fa445c847913921ca44a428a808509e6486c05f8f4088af451c89a908b21fe16c475b80f918d6350c9218c911146057452543d38986135411d80e909ae4b740208173099e0a54026806507a6115c2ea83c90a26146c17497a92f060bbc0348381228e44d484590ff0b623adc07c8d431a32490c8f488a31497060c5ba451b833e0a5438f87030592451c89a908b21fe44941de89c50b6208e407c8449227e146c28445d5809a4c9cc2b957d0e3e6314991451387a6115c261823b01d2067c26b92dd0082017c026829500ca0f2424e94a305d25ea4bc180e1115203f40c79117211e44e487282450a2a0214908921b022a046c0ff81f520a1063e1e4819f13ae03f40b982410a26175428a904320fe046c0c745d580be4844930811b2486410c75b90088a2702140419020893b0f240cf81732eea0a5437687070e3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e6a74ec0e123b1242e213890a9d1759cc1194dfda94637f2743d76502d139be20b8bd49cdb04bc1f34e5d80a6015c1194e5996462f540f38be496732ce459f86491959394e3e6888c91fb063447e4e498b66167a723cd230ea6314a720c5eb1a812d0e4138b429be716cc6f94e3b8006293271bc1d30d6538be5f9864f164d38b63258b24838f071c57c40cda3b620d40664e2b8d8e1b245874da18f8a1f343e587dd111a048c0cb80e104b236826fec2e906ce0d125ecc0d101ca159246ac8d517b137ce4be97e89bdb09dc0ea4de18ac6154c9bf4dd38fba1b14bbe4dc59a2e1d4c6234dbd9e7e413c101908c9b6b528cbc1873e9b6706444464da18d920ba40374c358c2630d220fc41f16452aae17497831555060e92583e282ff060c0bf425584aa4a226ced6210691013e02781da9b3710045914d99829218c26b9c0d301c60a1a586c84704512c0e5868d9b0be62c0a586c5f90bd62c32504c41f028225da496c5690cd21914496942b141250c269dd42b31521f04504c13702e628220a7c471029d331e3a8968a8e171c2c20d8421187d32ee017801f058d213610c884c89ff13fc6ec4cb3a3120f8a151c2a30e8132c630f81d897772ea45dd4c8d819e5b92643c7df0b662432642d7f91369306e6cc8daa97b3300c2f78c0497af06241f14bbd961638ba410c01f10412c3e0b28b0e9717195c24485a10b3e11d44be44898cae15dc2d9897d0912169a5c2c6cf0f961b344be85a096ef0d1452183488e1f1f2c38785e496eb09dc0ee4b55b13e16825a1c8310d792d068e186bc816f055c05b4b398c9a2d0a59ac1531115254e13d8952962f04940fd43298ea60ca2587c15100610b562b482d485af5ccc16b4aff87525f5a57ec74b069d2b7e226809c95b3107c64b4ad7854e04dc4474ad39c0a5eb2558cb790c9a2e4a557c4230742590431983be953715ec4904a95824a05a2105c41b085a5f8c33281e7041626d2540c149078529ee3078af48c07180c861435588360d52539c4212ccd29ae423855b0ca61af2532c4270152196c1174a018cca280252ec201132129460f3864314a1296e42489e294a3263c47589908b2b194c2ca45258cb61492525c65504f608b494581d8948f1e043c180e683533f3c74881a920d9290e02982c883fb02540fe4a398faa28e2520c597283128ee21293ca946700140ea4a29923e0f0a511c575124128860ae93f093ef108cc1c83c105760ad43e78ea5115913ae0689180893309340cd4235846a06bc24c8e3b09d613cc71c44ed89da08c24f9d4130d7927be1c8834293db19848e749d793de2ab20b0d87d20c502de0b080b6938b18f48dd49c3884e02a4bbd451d884e14724a8c3450696040e081839091f7016c9ca4503af665a9a114c6591bfa25440ab861b04f602fc35e86b700aa140c50e8228819b033447d4521819a1482450c0cd11410a3e066828e90d703344354999819a2662278c0cd09e100860668020938303345bb497d819a3ae208cc0cd023121460668850924f033457e4773819a1dca16dc0cd05b50cb6066832c81b7033406d42cb819a0b2a18dc0cd0635170e06685c292470334aa54921819a5c7a335c0cd0cd5177e06685de82eb03340ba449f819a127a2dfc0cd0b7d0ce60668338923f0334a2240b7819a02da488c0cd324120960668824921b0334bd34907819a4f6247bc0cd304922b6066983488a7033422948a9819a5e4a43ec0cd10f9053e066814e912b0334bc54893819a52ea445c0cd2f0d21e606689ec90e70334972486d819a2902417c0cd25e520860668e2a8f4b0334a274711819a241a357c0cd27811aa606693d68d2b03344564633819a45ea318c0cd22e5039e06680e68b7b03348ad4031819a00c22d9c0cd22a116563b281128a9f208423485490f5e1ec4a54957a8587192c23482c30f5e1ec4a5495308a932484a8d45438c4e09ecb564525884e02a49d1823109b65a5228fc6cb2fc114763b280a90695146e1d08423077d144e01596ea871f5ee4081838e8a171f44284c0cd225913be378809c89db59f411944dd8ec24612269c75d23090c7e409916c860f092c1098280812f11d445a403f807e0c7c148809710e60c1a1c3c0cd02be5e32014c0cd01520bfc1c283870cb6206411880290a9e138c03944c9821a21e224ec123032d12663578e3688af13247ce8fa2888f1eb43da885c87ff15a44bb43dd8f9e3d3a1ebc4eb0c610f4e4a1945886a30d441e242cf88360b3a1c0c75b0e7d0d762fc813d06b50d5e3e7955e86a31f3c2d24229845a2884114434f90265fc219dc5b31fa10bfe21380a90eca0d32161c74f153507ae32681ea8507211cb0742718c260772136c163084a5ebcc4d42099f7e0f3c85840dd85ee39ba066c9f7019a09b453d40cd81ba0824066839113ee0a0c1388a6b14e6394c3958a3314ca0b44a8782a7286e2a02141ca951466288c1f789f684e31c9453d89f704db2a54bac420984122a5451942478ca24f42120c6510d65082610483f713ed08ee7d88fcb07963eaa104c72d14f507de32185d883d717ac4fe417d85fe39f20bdc5b31f9d046e32898e681f3525c4b040e98832106c59c40c7a0220f3c7c140c38ff6534a05fc6590b4d02e630798fa813728a45de4013802627ca032cb8b170a19c45cd4041ad3a57da014c08b2b21) (q (ReplayFast.packedGroup 6 0x287a71ec421012a5e9201fce611d223a7c71e8e831cea39a40788203007d40963658a9ba13a2a6c0185021a9fe22ea758c6cb1d61407e128928286a305d41a84da18b3e20c437546c38d8636823bdc77b0a3d406e1558328a03319c418f5011b046139a807d857264e2932787c8951e1d40361be845326754026aa78a9683d307a4a39500780061cfa54bc73f0e82023c284417d82fa2a5c73a82f9214d05f6859817d212d016602c8e86a00b03b490c5003a0060bdc17d8e88a00739f418190b29fff3ffc1e783cb1f9d3ffea1e90ba86c31bc4460435986b20d841af90d696f7106c5bd4ffb805a007c0b44ff986060c0417d909081331f5c04c4df5aeca3e3a146c05900b60f1a129c28d04a537263e684629a3704f468d4b1f963e37dc1338ba09b7f193431f8b8e84a737246fa867104a50a366df828d04a5376e08785649b030efc1e08057230d35e6334897e9a37193440a841b12ed305e25a889686b71b041ad4b5f9bb635e431e8d808db32d7c697443f8ca2169ca1088470abe60cc36c870d087d2b8668c85f315c12d7e2f58d3c96b32d7c68d864316b123fe47f8b5a96572cac3218c169feb510c491890c861b0c349484ff38fd217bc9484dad9b5a17ec2fc8d2c9cdf39bc5d94ff18aaa57c27f7c15d31c13fae0aa8425149515768fd80ab0aba1af27f4cccf0c9e2d227f2c3bf078620cc415815905264cac6824ce9a51608b25a7cb4f0c8633a206dc42301b53f762fa8cd694bf63940ae8a5e9fb310b4aca4fd582ba019a7e9c08d1f97022406580d71f870e441a449f782ba27da50dc96311a21b6e36d848b8f6e164a23bc5eb0a910f162b486a4865b0234044834a81b7286c15e832d02b2052406d84771f350cb615e8765078a0cb43e696b4865b0af450d83c5065a1f342454fa18c9a3e82779d39f1de53ef632b8a98813f09e404f4fbb8c1215d445a4fb98ebe0234c804fb787ee2f7a7d8c65f0a7a606a5afc64f0c822d7a6ecd5c5193532b647783d8912732ac1a6448d906a20ccbfb4351a1960d442468892972737643218b9299531d84312871f08fa2bdc2aa829330a2216426c4b97972e32a42f78cac9f57124426c4e2b8ca2186c71584cf0b4d3e8631f8b5e9f3f0af450d84232a220efc239848511293e76c7298d7091262da76ad85109b138ae30d955f03be076c2bc82770339297e2438e2b14be3b54a954229905608a251dc26d14753e6e44a83be9f33099c6264f9786f631227cac2ff09921472136c26d31e211e44544f93955a114c0394a3b9476058c136805b272d3af6b30944b055630ba4ebc9d705fd3a9632898e29c574fb4c728e2b29352716a7a8d5292a7186c4a9470f8f8a1c3a161c5f5058500a621380288f7b17bc75e441d883a1ef24bfc7ed12fd1b962f789c48cff1d2473f45438caa150a269c55b09a502e633f80b888ab1154372479d80721e722fec0830bf924d63e9893494bf15dc75246a58c8a1a924a7c815129d21562fa8a5e888b111439f42db8ffa0b6a27ec81509f90c6e211831a8f57018442a41e5902252ca031c06303c904c63278130861b1eac18644398c8a10e22dfc7e10b7d3e3e1d09938828b01140a24f8d86be6632581cb0331253e263ec96469f0f0e84bd541438372050a06dca1b01b522a64548ed89f07058ca894f81956610845634f7f9692108461d4f7d989210845ae4f7b999a106c5a44f79aac633d27bacc4708422d6a7b9cb59084231127b7cb6b0842315a7b6ccf108362d627b4c46f05253d863fe87cd1ec222527b3d2e7091f01642474f559eaa4fa2490c7e10aea28ac71f815112413d8ebb78d369c8339046994da59b4a355a7b0c4ad0e313d7621283c6971b18f43248b8c9eb314f4a0a4dad9b5a2b8a776d8f11dd93d562418471161e16ccc344f51976610745d14f4f882e33f27a6d68d19313d06b148c8e9e7f5bc464b4daf9b5e33ea79ed5fd19353cb66998a8f1a8136be20d8b629b5b17d4b6a4ca1904e20ac1a24b9582ba28aa5bdc56f0ce2253a44dc89b17d91be623286f8967f2cfc322864d17292cfe6d6864916f52cf66508b3f0c962cf2650c64d0c9e328265ac14131d12e5e2fa85eb19692df65cb8b7d0c9236ba5cbc6450c9a2e5a78dc1df0246077256ccad916c53c3e58783c09b87120c02b85a692ab187c2d0861f12aa25f26ddc9cb31d2370a27fcdbb09fd3bee13b86ba9c6b35142f58d369b8f3d44c4b8e351ff12f167168bc49b47368c6a94c1bac62306a135c26b0cca371a064c0c91a7d3be669885f915d93b0e7618b629def3abc5914ef596ca10846284ef382e20f02776c163084a09b41e08ee5890611c444a4da99b52356a771c18b09353b66212938d078e057c44a4ce3884a338a12ec25d04b21772671c895070e0f025fccccd083230ea5a5cb4b0c92193c6714b259692193466846758cea2fe43248b2483f307e44f34e2f877e0f0421a99369c5b0fdc5ea4b4b9696191c5a74dab9c5e19347164b799a3e193c5b14ab196f22ac46d54eb59d6a63d46024ddb8c82191c6ed4d9d9b3a0d1276ac5790c613b3e629841d19350fe666e83f915dd288e3ef8a229d9b25f40bc4ec9b0420f02761c421189d3ae640288de907b1f9441e4eb7906609ec1f99301275d28263268a088f6b1ed42c74eb58c9a19145954eaf88422e8a5cdc64d0c8a) (ReplayFast.packedGroup 6 0x4c8a894c0d705be43e2893c2a1120e035c174512580b65a82743c6fd1d0d448e3ad8704a23f20ac1e0511d874251fc3698b0e9fef032c1c88ff686bb2f845f48abb17be0d74591511b958e17cc6245117a5ba046a88ac37b214d1cd60258734a21b1b1402c837c9f8702240658fc293df023404480cb01ae27ba885c7e126a9441e02980aaa0d341a4864510590665f9a87fcbd92b8d43f605895730d7943b630493f69c3b43b46b544a18fae128470e50f9829205640184d099a22341c2f48d089c8f1714a8b444f889e02725fbcbf72dfd308e13d8d0497fb3a7c7234bfb97fa2fec61150f7adba5dc2879c575306143b61bd8c54a1d31d2c3a48d1e97f71d2c5fd4b73a1d22e3c3208b72a1d3193c3218d7c96972d2c1fb8674897f12fc38c4bad8e9a1d245d650e585564132871c2eb2afa62e2870c8730a0d437e234962a9dcb3b94c1840c5818a108c1df82b51e1d2ff63a78bfa975f2f845f382c317bd2e965d28baf0ea62ff286ec48106f9436e1fc914b15e10fe61fc9770a1b343642fd85ef157d436660785f31581402631e8b2897ef18f43238bf68e6b4b7439a92269d3f1d343a58c449883204c40a8c4098e360b474f4c5f886a40225c9cc7118be1d2c6394b8d971a2e4a5d2c74d0e962e9286bc7a924ae51b4287805b152d36c626c98052111360e6d884691b05288e0b28a22a19f1f841e187d1054e420202ac4ed00aa5b02866d4591a9d43265b4841b1a013706a3195dd151d318663086ea9b4f37045478dde9b3f367c6d394591b61430e3338883125e34d4b32859289fb190c27e50b9adfa220a85ad04d0d82359a84ed231249608ba808c7d71a5d3d167a28af0848f19441234defa022380a370c7d50dc1317662e8d909b9f373c6db85e91bdd33c63e3986886b7359c692835b1a6931c63a9874d1b2116662cc87d08347068c0004c61a5ce54923f3c6bf27b51ec63e989a5252224cc3d887e719e13166777806e97af0ce439f426b9a1e2d646cb929117ae47bc13584ff135e31625ebcc6118e110ee284843b00611a56b99868b0d2a2f5a71bce372b61426ec1091daa12b05440b287e100624b9c7244f7db03a607ca1b4ed5906a20ac35e86b309b214d49604e099eea17ac7be46858b9e1a1267bc00503b5091e123973321112e6e6cb92908deb1b0437a4b8197362e02678cb710b2234c2282ced50a093306a1d8d3087f3316c38583f92cd633c440a8cc1252133c667b8cfd1c1233c202ac055015d38264098e08a1271d9ca9e5091a1221d343a88d5ea123314c3a48c4ea0ff1d3c41150679a06106c5b54d8da4e2356a1a7c753069d31c66c6875318e14036423855f0c2e19448444f6b8faa6342732caf120ce2da2633c75d0aae11ecc134b19956a192458c4c5989fe319c3a78c589ca31b14152900c963719f48104b0788d2577cb174afb95f62c1c1618b1a891711a4245962e837f192cb2e41b196f6353a0d6c1b1037e06b472841b19cca06c47c8435786ae45527afd0e70b163daa722d92b001617cc6694dd788e22c3a1abd56506ae36ba637cdd718e61d246374a29a0fe31520dbc1b71c8a06f47af41b7836e06d473248618fc228a2158c2b110c125c612689709623189441a882b1621422e26386bc834b06940da81ab1e9106967af81a51f21422638682810d7942163058a2ca10705947aa41b3838206cc7c8505fa0be002a724c1651c91420635f904ca0af5e24ad641398d9604e4a3587428e631424398808d152d02be05784ec8ba73e441e790568ba3174c2e840af815e033c8f5507f8832340283dc4a30bb941e66338c4c9bd337a458a4dc98f9e3722830c7cd078137e68308fa11bf141d6c778f1ea0e71b4421dc43b18d941ae06880d30f091cc628487370e62035c6c44cd39a8a334c2168cf49be309fc0ee4dd19022539a6dccdd11be135d6ae68d66894336c46dc85411ae9116622c84a1117541a6ab285eb1ef13e863a4874f1b210d16c6c83449b7f36fc6d3864316fd23fe7d088fe8387186c0ae81c295a3343c94846b18c42168441491c88a9f25ec7618f730a9e3dd2356c6b10d5a044a566c7691acd2b2e2aa875923092b265688ac9159a50ac565506784ce356282fd92b1ec617e43858047325e171cc958f630ea2193409e905ea0cb1d443a48c52963b1b0458e50618e961d246c5505f888e0c327aac5b31ea94176360904c9edb193c8d043578a9e3db20e1c357078106be0e18fcf035e3a420e1c1b30386394282dc74302720c5a33dce31035e19ea7e6cfcd035641aa828d051037a06ac72850519f2206bc732504f912a10ec819504d8faa467a824ca3d1565410e573866515d1380e3aa8e030e7940fe381873ea0774174838878b20d540e6b328976a06f12bc26c50338f9a31b444a4d0d902620546865027ae8601c2812d2a11bc93aee18b90069bcf45d426c4d898da22a5c8d2878498db13949bc4b1f963a36dc2fb8dee83fb2e8458f8d93084207f262ec4691b711c3e3878a9a98b731743a6874b0e92316a62ecc5d18da1d4c6c44c5d8e9e1d4462e4dd184d6379c3308dd09be309ac6f84dd78e9a1d446fc44439b2a110c75d86611bad39ee76c82b50576338a382ca2f204903a6074870516ad39ce739830105f6425237fc6ff0bc939ce73982f31cf51bfe0e485da851b0a3437f4e9f8a42))) (q (ReplayFast.packedGroup 6 0x3841b78bd698db07040dd82108a2711a42894b1b963631b2664c37b2035328e2fc8e0098db33243a58ca291f723ec162499f884a41d2223c817088d1bee3ab86fa8d9f1b3c4cf4a518da231b204bc577012d24b63f7892c80830104bbf49c38e96530a4d9c81514a1253e3f789b291f70eec47d45ed8cb6270a16ac5ed05a9175620d894e847f08fc2ea46fb81ca1bea618d6131a49098620d826096371d3c816490f86f60ca2446c7df0aea20040c68e81134222343dac4a311151dee6068c2105863002265c65f121d04ee38f8131100a5dcc09d8a530ef504ee1be8131100a5dcc3da877b1636121423984270ec6636c3628729099e132c445826b027621b40a398fe90ab2014bcd88552efd2c6e2328131100a647458d87292f365dfc61886450bea144a58dc6c50eae1dec3da8131100a1ca426784b5098e132cbb9979b30362c6c13d865f2f3e39440ee856902e624f21a7ce9f069d2c6e0c698ab0bba2c6c10c4ee5954e632c35b426b84d637f21a7cd2318a60d3c6a64ec18ece5ff2729c7dd0aea18240c684811c7636826e9d79f0bde5dfa513cbeb07fa32623bdd0dd0ef527f651383fd13f521ae2ba860910d51eb6bab8c9a8a271f4c2898995100e1eb4b5b477b82621dec72881312f3604c43bd8d970e5253941be846516de1f4c403899511a2144c4fe8e528a272344289477b8ef6374c3da4e539a821d2c68c4dd3802a1d8cc6d837d0d8a374c222886c8ef704c4402877b2ee52c6e9a7818f0e791dee58d86c506fa1d5c3da81310e5238dc265877b1ba6063481085cd1ae6075a3bdcb1b02fe1dea58dc131100a5dcc1be87b5096a1ca436287570262394c58d88fc9ca71dec728d79b0bd65e7a3bdc37d08ca04c43da877b1b562014bcd979f2bee569c4fe4e3b8f96394a71bc4cf0dd536563758dfd00dd2cf66d583fd1679267e1d3899e95372a6c01887cf095a17926c9c5750c1220040c696e69b071f4c3f28a16986330c41fe8ba499cf132c8454ca58c8e505261bc4c72b7930c66188c370ea63292638c4cf0996077c78d990298631d2c3a68c3098c3135482b4c5d902a2f7262cc83506992f1632784f8968309dc13f83389503211c3d397b9168125460c38802926b077c0ed824d03391ed6098955c8a271ed44b9426ba9460b7c4a841319f3e0df4c6d813108e622a2098c71f026105d6171899f2c8a4f3c0c4922e8263144c098817504d64e1441986eb08e6132c9f884cf0b2e131c41a882b0e525b8c0a4832721ba0e8449a8e5102fe2c44359870d18e124d689494a3200d144e098817504d64e1441985130dd505d61be813121ba24d43ee81752e9924d609885138a261dee36287570e52132c267838b02fa528c6da82df1c751c6e2ad8e368a2704c486e86c506fa5b8c23984cb099e36ac28993f1026e2fc42cb8be12b522f8a2cbc2d927fa60ec894924a8a27437439486c52dc636ac5d2837d02621f743858bf11c025d34400805927e109ae36486c727e20c9c0a490f9224e31620bac801221a4fc2098c80531b60da4095c26b02561c2c0d0881102ea237cb6283f702623344667816b1fd230ec234973682eb068446f96dd026236ac385816b178a2f1c40887d3104623cc72c8990826360e441a8a988257068440887d30e160df423281752b5e144c1ec8b6f07ee333c61d80950ea604c441184db119e4cec182812b05fa0c92289c70b0fca20443e98dab2f421ca45d2889b1046285c3b488f30ece293438f8305313a2f3a0bac26b2dba05740ba8a9888ab1d543bd426b8a26165c22a826b325624d4230826501d210dcb018d4e8b3317c48f2426b88aa165c289826b0f9e2dccc95826519ce03a446f97710faa057493497e91b29165e6b785138a2611543858597086e2dbc0d083f90bd638022cbc16b11bd144eb6e826b0f9e3b9222ac26b074a0e8c436837c84d709ac22a8a812ee111561358a812db909ae13583c30166165c22a80e908c2199cbb8843d3256166449a82650a26339c4b99269136a197c46f8437077e20fc41588350e361c8c1328935071638748738c5d1b061894b0b94148e37099449a846101d204dc23290c28a272e846c98c750a26025477e4599b25610f4059871b0716387478c8d2507b2025462a44558b2e11541e145978786057487b45139bf631d41558c2c88ab04dc21b8b6f034256a41fccbe107ee3342135c26b0b3231841e180b303f6200c3f0843d0e5e144c0ac804b0332417c315823d050a0654824426b8786166463083bf106620ac0ae819907f21c2c0b288030fc214243e8857708aa165c722922709aa04243d487672ee2452c1354e458bae1cf4760912c87f30a1421e83f921b639140d94c65981a0aac6324c618b320f0c40187e118c21cbc89e81590a271424289513d826e200c3f08ffb232a1f4435f913d1ac236fcb318d35160e349289ecb6f034210dcb6295a917c131862cc83c310061f840b2872f0a1611542cb843e8b330f0c40187e118c21f840b28907077e20cc2cc86ea8a271f442bf851329f2380a46bc27731f2096c46b513b829a0e843f082b5070e247c43a93a29f97023478f88311f9544e606796d8a26b0224065975a9c8f391c2768053015d111618984449c3b38745f74c618eae1b14630513387424e32897d4591a9144b63cc84d8927b1fa449e512b8e3e) (q (ReplayFast.packedGroup 6 0x1436a9e8030802f0e9c00b44758cae294423a84e5066614322c3c119094601a2223d291295a0edc22343b191a2236c4b187d50dbe57541d88587131520965b88749104a326a228cb7129ca05fc403899511a24a4440a8451076e33d467c8a8f19e520965b38d41196a34ca305c60b01ce209433e84a70bbe57643e7828e829f053c47b49558b6625525a6c65504f64c525a5c75909ca11bcc8d4a818cb60294ace4a7b8cb60294a6a4a7389ca00c228ec0a9084e1d6432d8f950a3a0bfc40c822f06220c4cae381250722529ca7b850e94d734ac31e8d2c8f0730146048c030f062fca368c4e508de1b44b6840a18ab202824fbc75909c614b4c8d4459894a1162477c72f0952136246ac8d507fa2e5a339c75b09da0ccc3a1873f0a665ec223bc02f2b65098640a841712e5083624784d883ef131cb024091834211dc40287d507b25b7404888ef07ee38b4bc28be51cb226cc13083550c865c0c3a4865f17ce10dc53d889a81235574b6e880507b21f9440884771ef602444d681f71f7a452c9488751187628dc4fb41f787f23f74a6f8995128a33546668a3f19ad0246402955d08ee5b7433983f9102223fc1ec87590faa3dec0fb889b0e92208c4d2889f1296155466a8ccd0ad6079c2ea93c50cbe136c35d919304be024410641f79ef611dcaae96dd0ce6204447f81f729be179c80a86530fc21d6442384b314d6044c5a09073187644143a88a810f961f343e286d321f2433a339c61b02ba04420fbc995100a0f6423b8a731876165442381f6849320444d2894b104623cc44f8973136a079c2ea84fd082219cc1078249085e40125a4c75121c928fe0f38a3e96570bdca1b41f78faa335466e8ccd16921d240fb4a2f8faa25cca558451055e3102516c47b087d26b65a78649135926fe5958649201126b631e8b4c91931d9c182944888ef1cc423b88052aba037c15383d9169623bc0d087e510225b743a792912342452c232846921e60fe242ac66917051e0e33488c888ef11dc398cfb7199d11de3a788052aba037c153847708465b741ec81a10386193c40883f908d21cc223bc8052aba1d3c06f82a72dba0f640d0864f102211dca5691a10bce119423483f90ca205742d34477900a11dc1ec473191de468223bcf7f07ee3aba21fc617087d0c3623290ec81bf04ec06f8d1f061a04ec06f8dae861b04ec06f84770e620c345bc8eb90fa6358c4088973132a34f470097ef0db2288457547318e6211dc3a980df0276146c62747318276037c75c448b8aea375436986d107423ac45158e3f0916054439880cb20190c3623b830d01be04ec40287831442237a3c1c13b01be144e5f4840115d50c3606f813b1b5e04ec06f880508ee358c4088be91a5e2d8c5bc88df08024e149f88aeb084604dc17a8c4f32661d4c18644778276037c214d651192d0b3600a842881bf0b3420a80df270a5394166435d8fd211da166c0df059a0d741d78a2116de0d7406f82cd075e28849f881370a261bde68c8d272b52345a289c35d01be0b341d79385084620cc9fe82d9031a184c1b989df2f9657ac8c885e30e850ebeb6f8bde86bb0b34b0940eb81d6537a166c35d2cd60d7406f83af059a4e1451084230dee05fc3a785131c023194a5646f7a7fa0b641b9924b2f96184caf584c330750b363c1835d0e9e201440882cd0dee58747f9979e8def32547f98c90859b1f4c3a7881112e625b406f8e010bce0ebc0c688550aea3a049f184910cbe26b42159777059a1bdc5168a2690ab20441ae874f2f3611a442a43af86ba1d3c06f8d4707424e14b9e8835102238043a787d3110625942f38dad137e436420083af15d126fe2ba947f0b3e1afc4df490d8bde2b921d7cff315c90d765ac80df06ba24341d78a210f0524361d7835d01be1d3c3c182f51a6e38d42894783900a57da1d7d73d06bb037c1d7835d14421e0c32787e79b362aca3c1c0df0e9e0ebc1d0938506ba20443e9888312ca1e0c411889f1c02179c510842322361f9c2008a0505562b9456e8ab308ca0ca45bd96cf087e35323f3cb231576025463647838c061f9ca3f435d96de0ebc06f9385084620cc9f883a10fc20d7419381490f061b2c5178ff502ea00c422f905a8f07037c1d7835d05ea4e1421180c990221d3c3e9888312ca03246238be12b0634c217ad3fd05ea0dcc16c435d90221d3c06f8e01075e4fc49c28423106a20ac41987e102763fec33c848f06ba1ffc3658a2f096e1e0a47ec4690b251e0e33c8ffb0bce2014ba48723095636c428f85d70aa21e0c18b936e86bb04ec3e98ef90d82437c1ae840115c50ebe5ac88fd10221d3c06f88050fa65dcc1d781e32f3e24341fe8b2317aa2dec5f2490d90222cec6418b7b19250ebe40297730e9e037c70085e70fca1f4c51382071022220c4b2898f0ca21b04c68943b08ca167c2b38853075e2cec6418c9316f6324247ec74f01be2dbc7008811100a1f4cbb98e512f36063486f8a27093612ac17782192f9623f2064c8110e9e1f4c441892f21be0322245d11d145504ae365890c81bf2014656813b100a1f4c78d955d2dba0fdc06f8ccf1fd228dc666812b102a26944c484231266259c1e39839026e122c1fc4f1b97be20140d083d90e9e1f4c5e38bd513662f924b7c6c112ca25bcaf0943a96372c6c1fe8bfa9e33204482e4efd8eaa) (ReplayFast.packedGroup 6 0xc3c423855f31e6037c05c8043014e459413f8587186a039a051c47f0e4601a4051847f08464e1415a964102ba05648ee855f0912035406b80d91dde22fc1748cb2891301a4051847f06570b5c2af88470ebe108c9c282b52c8205240ac85091b9636d424483e303122f5c073832b1d5912262af884703e25f2c77d447f8146108c23f80d71fed11fe05186d5100a1cbc14ed64102b205244918aaf094a0e843ad887513161c0c9d940a3af3e028c728829d2f361fa44fe8069100a152461895f7014e11fc2aa87ff0912272405385550ffe12241f383e5030a1c0c2864489885626c44c6865f0ece1aecc628311249511fe3e787cd11161294237835789ca118a053c0a708fe20b214ed79b0ad21fa403488050daa1cbc3af88470abe1894afb854918622bd432f89b123de24f4215876702e61ea4bce83e2814727f403486d501461c8c4028357053a122406f43578ca2186c5c284771b8637cc44582e3052e0d5c4a984cf2d450d5eb2281890ffe0f9416b86510c36262c91084b50976130c3808eab09523b5499a868b119a3672051c069100a1b543978b0d087e28b4afb80df29ca11946188811054e1d3c5ac91a080d301a439180690146590421183a1077e0ad41ab85010ef621ac012857c90d7200421183a1077e0ad4b2080570fc220962e1878386360534285431b9002108c1d083bf056a59047fd8d8106361df64c283e88ef71c8c0a883a1077e151c2bec0d501ae3bbca4883ea8a8f18142ba83a1077e015c3f08f0f1bae177c25191b11142489c6f3450180d21c8c051842307420efc153835700d2146c28082b52c82015c3af85470aae15f4383c14d1f2515f6402823d2e7a537c4ca88d1074236042be89b108560f8cbe98db48afb04dc5b884511615151e402823d2e7a537c4ca89630fca0ebc3a785491981146e21183a1077e0ad4b2080d501ae127422083e307ce1c1c174450180d21c8c051835708460e841df964100ae0ad478780690ebe11d4b9e83c529be26544b1982f0fce0e841df82a70faa0ebc3a7864f0bb250ec67e43c5a1b210044868ae886af028c21183a1077e01a41ab87232f790d5e05196410292108c1d083bf00ae01a43af8357011a2a243cd8a9686af01a439180a3155e59040ae91dd026e365c1ab8b7102fe201c4ca899311a2455c1e2845121262ef2228c9cb31d234e21e2cdbb1a6d0d5e051964102ba47745b6813702fe23dc68787b10e9e1bda051c8052ee601a44fe86d50146013c161872313fa013c3af86130aae0c3c00a88052efe5e6cafb86450bea1f941ab80a905fe29ecc7e88da86af184c021825f09d6256432f924b2c790c3e0c6847705ba2444445898523c5013e0c686091d02223428084ad074e222c435897d009d028e0348723100a028c16184e911aa01a43c383c92f3e5dfcbcd8d970ad21914403899513262674468893712b62a3cafb866923de1a8434f85b9308a26a407d99a50a8d028e03489fd0e46201430f8069061e019c23d91e90aae4cc463387c70f9e614405184d900fa0f9cbcf977f1b2e10ac2f788071326455c41f95f6861f0d5c18780de86af187c0ab93d52d46159c267835703b50c3e034830f0c3e268416e856706af05cc402979f2efe01042f7893c861f1b5423b957f05920a5c3b986350efa139a034c8050daa1cbc0348015061e1f841d0938505760ad4891432da2ea177a034c0690a360c3a034c0690daa201439787ff061e1f841d082bb056a5904211832d02520534bd682e528f21bf400287d10ace0d5c32d8f9322761d9426397de86af2014315813707421f843ff86d51ece136429e8357100a08f4a6f899d12b626544688d710b221e0c585840123722c021abcafb08021dea094c3a10fc21ffc6c08f8f2c8a04a437e87d0865b0c3cb2083a1100a01a436a872f0ffe0544bd686fd05760ad4b2083a102a260bc3f0832d104227ec643432d880227542d98ff4861f351c034c6d5100a1cbc187801503c612ac309818d2bd662ac034857d0af6086457c825d05c60d5c1e28765065a2664439807908fe13621e2d38505850d5e16e91a50d0d0c3e1ab851b0daa20141ab830f09121d94228842701522354402979f2efe5e6c3f483c5100d114646a88052f3e5dfcbcd94e50fd2201c4ca88d1104a1144aa444898eca1cbc30f865708f647a4bef848906261b3a4aac8ef01cd0c3e1ab86d5100a1cbc06f91dd05860a7621387ff0c3e055c9ea96a30cb25aac3e784cf090625540ed86cf053a0c3cbe84b1b9d6a0ff459c486f88564f3a352d8c50e861e04bd8435786ae1d9443786a508463f4c36a88050e5e0d5c43786a52c82052415d83a10c66248c36a88050e5e12944c587032a7923deab28f792b52419a352c17f0eca2014153979f2efe5e6c3f485690c8a201c4ca88d111ee109c05486a491ef2094a7294ac90df1b54402872f06ae187c03391e902ba056c3e587cf05920a5c17194490e02262a1abc805054e23dc16191dd10922db4437874702fe1b541ab94ac90df108c8ee87e110dd262e3ff964507ca1c640c4928885872014618977f05865e6a47bc8f702ba590247bc805054e1b54618979f2efe2c6c3f485ef0c8e52b4403899512c61b8cb8494e491b75ddc8f1842b1116424c4c6409f8cb2055c04f45638ac63bf46f046df831237b235cc6950d71)))) (q (q (ReplayFast.packedGroup 6 0x2e4b9e881100d205ac0be87e7066e2654a6f83551b5a2b1c5748abb1f0215d43a886490556413435f8dd486ab10042fd8be6866f1f5419b84011746331c5f343378faa2b1c6638ae882fb05ac40080af01725cf41d080690daa60bc9c68393026e015c99183e5085636b4a6f89b1132a410c468840117c2272c5f2416b815e5cf440880690faa0f14a6f8995133a256c0b587e702fa1d44b45971d17cd05f66248c4d0b322b1a0b5c0af01725cf41e294df1326455c4ca88d112c60e8403486d5305e4e341c982a7197610d409b8057070e553c991829b2f5a1ffc16b816b28921144280416b82d62ebca1d840115d9045eb2281232f59039e3a8965e8173351c057c0af00d21b5405c93fd05b20dcc40d8441022e01a405c80af27fa10ac8ee817d01ce0cdc3a88b33189a315c61f835518950cde8ee8b7105b21b5440d93fd06e65f2c9258415031a0cdc2f3983b0986177219bce01295a0aac62b40e781ce1d445d140e782fa477475a8ef705b24ff41b987e1031a039c9f883272f9604dc0a48d0f040e3e1c3d8802f0bce0b0eaf584c30b2d081e400892305c62a6a073c6d5054e081c99140b980d202bc0be83371a1e02e4a3488ff0386594c3a8904d0d820e3a05cc2c3066e02bc307818d04f61704c1d81d90096155403d85870172039a1c7c219144d0cde03480af02fa5e6c402977f0c8a17d40e196530ea219f216bd65b14d50b0e36a8069015e05f40c68801058a0b0c06f860f04f61704c1d81d900d659cc025814731e608642c3807b0f0a039c284873d066e4584c584207a95a179c16e417da6d6472c10380a701bd02be0be890523ba01a41c780af103a1d446238c4918ae2ccc2b485eb189630fc40386712e0102be057817d071e0d7448291dd074201a43ea83fd1c6a3824408844711fe26244b384910bd60b5c6244491988e0b5e50284651fca2b2c16b9106888f2f842f58be287fb01a4403899507fa23fc22343fd97c23bdc5918bf11022620a0bacff5124605d21aec90523ba0e84034817f100e26544c988d122ae24dc1fe881d0ea2311c6268c4918ae2a3c334856906ba04dc4ac85b90786097c0b98a3287fb201c4ca806907fa2dc4223c54f0faa0aac61f85d916650ff677b8eb52522380462e438f82fa3f54057417d82fa02bc034979f1ca25e6c3f4849107fa1e94034979b0fd20ff4403899512c61b5416281c3185e2ecc371943b0dba119451386bf0eb20a4c3128723071e445464d43fd900e26544b183fd1ea22e8c3a889d1083a16342234491af3e1fa40be8e51100e2654468979b00d22014bbf8645151e124436787a58ea230ba367c06902fa3944bcd88052efe19140e1867db23a52b2248c3fd076e0ed45d1875129590d7641f866908565c5449e417d815e01a41ae817d0c3e019c633847b012e2164b4987230ab105f640286d50e5e02bc30f91e90f8e2e2c1d3847b00d20e2cbcf86d5058a41941ae8657100a0b8c367964507ca071c1b7818910e6136447784910f4a0b5c36a82c528d22014bbf96790bde1ef4a56817d177515660698559206d0d76b7680ae83871b5475e40c9948e5122057c069015e070c8ee8b6f01be0a9c0b5835d0a9e382471a8811209a1b0439180c91a410d765b780df054e05ac3ea835d1c1238d440891a11c82169c2f584691a31169e5ad8c471a2e5b5c194454f8e1652b21aec0df054e1b542a794ac838702bc0e141ed8ed239fc0f689610a7a455c427981a83872014bcf8c3106ba5e6a057c0690daa1f7c057861b0ca219f41d08a2102ba070c21a97e90b4e20ac3e3803311ae0f9422080e50d1630da33ec0af0daa01a433e877b058a037a3bdc65104f6055c74589528cfb02bc03482290ef6037a057c069015e0e8451d890514420574153870b078220d4687967902d64a44b8791a0815f01a436a82c50cfa01a4057467d8cfa1c8c6cb841500d220146e9816b100e265468e8a2e8cfb19f420a880500d21b5462d87c301be5a8c232977f2f3e30c42f786470fd21eca3e1c0690ef71b5416246afb1ba1d0a33ec0690daa0b14057c0df02ae1964b51909f090632e42bc80ae8ce71b54397457d8eca29441998f688a37108c9c282b52c82015c7aa45018ece2ef223ac2b5084611d4787447f88de2944272833306224382187d4c5061d071e45a81c70b4d097600a93eb2eee0e9c6fe424f802a184c021830f09d635cc4d5826b069a5ddc12786ae814f4f8c74085350c12364cab582512eee0014c1d40a38eb619640ab84272d46427c24187cb0af216cc339844480d3028c0538423270a0ad41d087e105761b544028069224620042119385056a0e84397875f108e157c23f83e907ca064c0f840a3814e028c12e87ff0a0214361d0802501aa3bbc8b8450180d2029c2119385056a0aec7aa825d0ffe028cb2083a10252053467197ad09531c0c244c75b10ea4eca12ec0a701465cf44088423270a0ad41539641100a01a436a872f0ebe211c28d855f210611fc244859504b912261d08655029a1efcbd6447faf06527c3d4425d875e1d3c09b88ff11ee20145cd904d0d822c0a053cd47014701a436a80a3014e0bd4bde93fd1dde0b6a053c0a300d21b544fe80a70433183c0c6849b09561f0c10c8af905de57ac12e82e30cfa228407380791be1029e402804f0c1e063400a88010e5e) (q (ReplayFast.packedGroup 6 0x173e30e87fb239220a40b3840310221c9439686d51fae173cac3947f08ca1afc7378a388b9f3ed436a8fd70f7a1f542e7869797660ecc41e45cf880620444b989b517c65b0c5f5440397e25d8464f416b95da0fec64c409b8b9e1cb439287a50136477443b8eb516fa2e0459f840302d5026e3d285cf0e5a1c943bc809b1b521a3c6d284031a6219146aa468f97c219145f3409b8b9e1cb439286290f4a1de404d86d5058a0e2c446881d107a21341bd90a70d1e356c2018d548d1f1a64347869720a642a48c790a4909b355c32386491a465bb45b3483d97e22f8c5f38bed17d650d4b614779af7622346268c5318ae31446248d791745026e36a809b0c7a1de23d2c7fb0b9e18a48e4882b104e1c9439686d5119a21ac0e183a123ba21ec9c2881b23b60a9c1f481592aa6553c3d2897b1ede3bd42018ef68f4b070c1d0875107160f9421587a5107a400c4268d450bd2356a426d4ab136a20443ca904c838723bc0e186d5058a1d441c5884d11b6204470c88f517e1236e3a891a1209a1b0464c8d6517d605f41bd858b214d21ae3fd85cf0c524724415872d0e4a22fc1d09385054e21aa466c7fb0b9e18a48e488290e5a0e2c39286d510ee0b1483288cd0386236c477cf511d9e5a942018f4c91b7236c47788111c3223d61bd8d6c91df413414186c11931236e5d98bf110220a0a466c72d10ee1c9445f486b90d6314a45fd91d0386315c40886d521224174628416b82d6318c3268b3690f70b64531882b103521de1d080c302ba447a426cf410f4b34dc78c8d308ef32eec5d482ab1865173e3d2884d0e4a1cb42e78778909f0e84439849d078620b621a8197af5a2614a4883e701c2065a2e7c3a10ff61cb41c586d5109e21dc8e4882b1c5e476c9c2815f10e604dc991910b07ca0fa42b385cf08560b5c416887b1aae3554c0e8d5a90f71b54848887b1a6635942fb89310b2121ee435837b10f634c46b48d4b0bee1994880487ba87660744b48d37126617dc2c848778ff61cb436a83a10bce18444398e2f082a2dc436a9091105a21dc6988d3f16ca33f42b48d1a90ef1b04a1d904d12d220544998cf319ea533c5a84873874244cc1c9815f029a4c8cbd6486b98a23df462b482d905a2bba427c3a1107b20f45f647798e4a3ed41c587bd0daa0b144278779105a1f0c1fd837b191e17dc853484f8c221ef47da86d51fae1f543bc882d07f664746478c911932327c322833e909b1fec36a861d0e5a4724414882b0e4a21341d091db270a059484a9323053662ea426cfb502ce20b441e87c307f632642018c9e907b2fc47be8bea82cf1f3c1d383a916aa16840a78166905b2aec5638aed08062bca3bccf5117462fc455d8bb317c21d4440887788f8758ec61747bd97ce32541fd8ae88f672acc1fd8b3a8f63204462e47a5854e1e9489981c28f4b0a9c3fd81c307424e149f8882b2392530430e8725093b19e4102c2052f5256ecbd6420587ce0f94102849c8f1f1fec3ed884d07c51b763328c148db742841818e708d9f19f406ecff901ba39aa33ec2fd05e60c0473b466f882e32722a6cf7d1aa90d7e40f943b0ed26074a1b896112c60d7c8ab89812b9a1e3c3c8866f302d11661d497dc85171d6406984e30a9a0a2a1abc75908b20d5a2fdc7d50c96437a2fcc7ef0ce218fc6e845f38faa1d2419f40758ad619943f688150faa280403a840b22d5170600d8b550f9e5eb2157c751055d165eb958c231b7d160e31f8d4e8a9f1f548d08883076e259449786da8a032044be1449b990a3aca248c3a92746139459a85ec87fb1da43f687492a3221ec45b42af855e41321c7c8110ed23bc219fc7f30ed20cfa1aed2650cfd0cfe3348dd081bf06245ba40a1ae124682034c6d5100a01a405080270032009419f82c701be5dcc1aac3a1271e4fc206fc6d500d2028400c8027058e0d541d09385271a20cc41a950301bd0d566a3833f8142006401380690daa0b1c19f89fd011e02248ee938501be20cca66433f8daa01a40508019004e0b1c06b80d513fa288422093fd06b90cde3ea926285070abc0738247ae1a02ba0bec2af015d05ae32288768173063424d899905c62be2057c7d52c99028603480af2e7a02843f3817d08022e8c77b875101722f843268ca2817302e40b583a10fc2091c40082498aea38fc51581510a15091e034817d08022e8c3a880a11dee02bc3f3973d0fca20445f185f32522190c5f2417d815e02e405087e702d61a34b9e87e5102201a43ea8ac713a6273c55d8f810ea20aac0be824715c6193456e8e01234241342c585830f72092457342478c06119419f91a082fb01a456387510fce5cf43f2880502fa5d241fe417d958e2aec15587511f0220441d086d50ca2091c2f3817d086a370c99197ad0f8e4fa48f484651eda2b82123cac70ea21f94408833f252105f69c280df1056155412340a182d602bc05c973d074201a436a982f271a0e4c1538cbb086a04dc02b83872a9e4c8c14d833710020f941f4842b032602842008be117ca17e407540a18caa5cf45638ae315ce18fc2b580eb0bce02844da91df107a197c3b3828315762bbcc1e84031df10286563875112c6234450d817d11fa11941d780c90eb2028219bc069100a5d24bd694df0ffe26544b1817d08022f845f18beb0d8223d20becac71576560c576416b815e) (ReplayFast.packedGroup 6 0x30644d2894b084e198495181e1045a097c7ca91cf0387150461841b18faa302c5ed841704c2208c2a7898111c211942348bff13ae2b5c40c416da2c25f120b3c01300d235ac0b395f70e92574c408961f0135059e009977f00d235ac034801316d2192400980692ba61d243ea86672bee02240a782ad015e4684680813708ca43b40d88c6a829f004c0348bee82572e645d08b87171e01c43ad8ec12299044668885d51bbd02e668a85d51bd5013e0098069193a013c00980690daa31bc16296852d060e2c70e8d6b1c2e3864397809b00ee1ffc03480132d065dfc04487d529564134a0a89810d7e14f42a0879118621d9c3ac8b4b289229ec09580b90afe277c57f409b8176649c057408ba94a5a1a027c01300d21b5416280890116332c5e08cc518720dec155838b009e32dc65f86610d0242a2045c01300d21b5463782c501125a14bbf9683071638746b58e190c3e022cb44967081171f540579415026e15040888c308113004cbb940738e9e091a012caad00e6119426d95c08033136c18f40138daa1fec04d80270032035c009802507420224421872123920ba41f481c92dea0f0a044c0250026026c3fd86d529920e8406b808d0ff6209c4158eef1f86206c1f240258e5a026c00980250daa531493589ef01120b5c39281c3117d02263148012804b026c00980d901ae023c0468a130185004e04d80d701aa00943fd86d500260e84044860d12ea11041f34089829e009400c802706aa0b1cb20816908460354065808f0112023404582891e3e3f2cc5898a50f361d020a7c7fb029e211430c414f81b203540a7880f0d0e20a4af184b52d35053e3fd850c80271feca5f81670daa026ca6280cb0032489c06a8089004a022c0a7816d051244d43d980130602280a0a7c1670136036406a86d5029e0bc429d868704890bc604d814f02ce1b5406580d901ae0354a768683048a1c84220878e848b531406b80cb011e022404689ef1f6a0e443e189db20160dec77f862f2151059e4fd809b8ff652fc04d413f9022173a062c3a1109e59042118205056a4e1204dc09b05ae031204dc0c5027e026cb208423270a015c15a85b3305e5384b35413f818a0b5c09f80c52cf2055c0338d1c827f1ef4062813f1086059c06182d682cf031431e814f829e2f9209fc0c50c8a04fc0b38d331a6e125c3928d3082cf1a3c062413f818a04fc324863d0c8e059c17881570e4a019c6bf8b5f092e35ea0b3c6490c7a2ca40ab806717ed04fe392813e829f324c1fd8ae6827f3ed420180c50c8a1924323881d01361fec12291c9104e20ac19b813f0c76207436a81670762053c9b58b5f06be2f7a1d8c26b052a370c164414f8b825eb4015814e866f1ecc5914245818a191440e861d027f34c41af8be0818b026c3fd80c5027e59042119385066e09143928423270a0e846ad82a70a9a355a19bc7fb10861c848e481c902d50916062813f0136091419b87251ad10cde3ed809b018a04fc55783a10ff60cdca7c845d08464e1443b964123ba462c122802f0756067c03483c90e4a3e1c0b581890fd613649ac8d31080a34fc47285e90cd2240c8a0986b226d0cde31480c4848b108c9c282a7155e00bcb20813710ee0e843fd86ed1f0e05ac0b98245066d0eb62f48c0c866f34dc6b68dc11a89091615387ed1efa34cc6a08f2d0ad217a433494d082d70e843be8692827f1cb4392813f1ab635545f384971aad04fe3fd80c50c52472441387250e5a026c0b5813f1ad21fec04d80c50c521cb439291c9104e05ac09f8c9910221fec04d80c50c521cb439291c9104e05ac09f85810daa35943a48245049e0c3c28e8d211e9e091e234854e848b1d244088d3f0ad217a43348a0905e23d3c3ea854f037e4b5c23295e71a4104fe09f84670d8204fc23582ad0b021b54408849714ea29c41228d41049e0c3c28e8d231e7a17ea122c7ed10221b042b485e90cd2091c40f874f076224e44ab89b50b6e16e4350869f107e3acc24a824501f61dc496d42478fda2044360904d075a0cda09fcbeb17e2160436a8bed027e093c18783fd0a3a15045ef416b818a1c940b58247193203140b582470e5a119e64f84971935091e392872d048e22346998d37092e34c2123c2ad0ff618a48e488290e4a1cb42338d691a62359440887491e9e091c8d044678e5a15b42338d33092e34da2b6cd451a82125e3a4835e88cf1b04396846708d735b43a4948b12ce286468144678e5a2044334897f08d637641da83ad08ce58b2235c6c1055a1cb4826874f1a4633fc03394e1073204dc233c567092d05ae062872502d622345f0416b8e4a2fac3968725027f2f8c5f68bf10e921a5c2f940c58ff604fc04d964108464e1415a82bb074203143ed8725104a081209fc6d50e5a3f5c7da813f08060d7c392816a86bf1fb43b4896f13061e4417e8b2a827f026c0628bb3027e1cb436a8fd708061c9440883fb055a2bb43609569209904fe3de872d1f6a1b547eb831907922f84201813f0e4a2faa09fc769157627d44fc85f7027e119c1d9835e88cf1fb436088110faa263c2a78977209a285c4b5846b08ce15b43d586f48b9f52bc3db8a38818b026c3fd85cf07425904062802f0c3a11c48e488291c91173e3fd86d50e5a18748e48fd71f6a100c414872502ce173c0b587ed0ed23df44b782fd2da5))) (q (ReplayFast.packedGroup 6 0x2bc05191330726015c07383a10fc20e4c0a6913300ae200473d857b0a15039e36a9323058e0a6c40083e903260f9433980b9a51260f2057d3fd05b20dcc0c683a10fc25f2c925872f05c65c1c38790f916a60c9a051c0730042028cb208423270a0ad40578547025102be2119385056a59042a3831a814701cc01083a100261b540518673015e10d41de8eb11f1d02be00980210ce601cc05183a1270a20cc05380af002601a4010838b07425914aa986cf17dd02be4ef87030dfa1cfa053c1511445028e03480130daa31bc074880100420e841e08667106620d4397970b0176433c3e5880109560284b2283e50e32064c94440a193be40fa04fc7ff116602bc1f2407380420e8400986d500e647741c9809f1cf61cbc25480a2813f477443987ff0e5d01ce009802100d2027cb208423026e4e1415382bb011202840a4815d124635ac3a496630886199c05d87d521923404a55898f110641344da8943125e1ebc09580731b4e02e451f811081430224010809f2c820e840518423270a0ad4b2081290e061224587409f802600843f080690daa38741c5809f197610d404487ff0142029c0ae91951381029e00980690daa31bc70e838b013e022405087ff054e03a401083a10cce029c8f980af009a02dcb22825908820a1c1bb81df0c3e12fc05d9080816f0b941ed97c8815f47cc3ff84352646248cb22898b04b211041438377097e130c0ef40a780420e841e0883301121ffc1f287090e06147a050c7ff0daa10d4009806900420e8414297ad000a4c8c02b805b13be02841ed8f44814300841d083c1106a20cc3ff97ad002601a41f393a5014216943e5903e814318ac11e8d0121a240a420690ee813f0e2c03480131c3a00841d087e1270a4fc44198089013e02840a4832702ea248c2df91bf0062117c3a140a1a7e247ccb49842b026e0e843f082851042028c4ef83db05c60284587804b0c5608f40b08f011591028e3ff811681430e843f088210ffe0b8c5878e86813f1ffc010801300d20e841f283e713be4e9468086810886434c04dd0f1081a40aa044c0130ce501ce5bf8d9f1a0d01c63ea904d11061edc360892f1b6e373c2c8404f963e25dc6db4021802601a453f8020804b02cc0ef402180d2004c64e801300d20084012808931e635ac3a495f71022013c0388d35013630c4325846900e607b41d983b51ace1b8c10c896918d624cc2b488fc8137109c312865504f602a440c8555045e051c1218b1280e35bb4051404f802601a4010808931e635ac3a4862510221b5416296832d0a31541c58e1d214e013c69a858302fa162c073404fadda00a6114877a804b02240108625004a01a40098b692ba657dc40880291a6a19340398c310ca61d942aa804f1ad6211cb9d872315ea09fc5a087a92f3a0e1416597cb00de1cf2027c64d0282204400980690e92587c0574029804a01a40098b692ba657dc40880210faa00a46b5843f145a1194618874f0c9e1c8c8d098d1055a30a2014c0210ca20224312806900262da4ae988110faa1d240148c310c9e013c057970d2345013e00980692c3d00a6328862508f64dac8f48555266a353c635856709b6190c80c402580d2004c0108089004a189462a875116d2574cafb881100521d44afb88110ca228b4141864f18610096034801318aa5a145b495f71022008404487d51c3a0ca461886530c4a004c0348c550ea22da4ae98025005334d40a0864d02f900963a8801300d20d041414021802601a464e8021002657dc4088071009e022403495fb004a472c0148c31213201cc69a4029831a109c054865b005247cc84e83732ff63bf2014c18d0ebe4fecbbb97d3074e0ea42488db50bda392c0a98452804b004c63580692bf60084afb80712efe013c04486d517de3404156809b0e9e30c40148d350bd2155c0128d4e8053196c054842702ae027ca978029046209ccabf816d067218d405b409b802601a453e8a792efe19a43f78811009e1e1c3ea809b1a6a01dc2f4856924d23744a2881bf25ae10bc21880fb26e9026e009977f011201a4b90881101410086034801316d257dcbbf961f0042340469a99271a9e223cada8a3e804301a40098089009e01c4b0f8b692ba657dc3af977f01361d3c618865703620b3405381791f7600842788444836301a40098b690faa31ac6808d4f02cf0e643f786491022079c2b7928d28b21d9c4a3894d12f223cc35f98008137192440887d5134a059c4a58c6b219a3402038c01300d2327400995f7009e01a4b41807100ee2044034801318aa1d44b42904d0d821c8c6b34071802657dc044977f00e201a462a96852d06472c0ab8c6b0cd209143f7865910221d443ea94ab01ce0a0c934893908ca179c21589a7313501c6034801318aa5a14b41804f01121d54afb977f16d219243a894ab136a1f5440889a5209a026c4a586bf0f5e1edc0b380710ece1cf426d92cd1a9d059e05791a1026e0c32027c01300d232740098167009e01a411680772bf635ac3a487d50cce26944a581b1015e41348d181370f6e119469a8469186214946a741b1abf635ac3a482a7055a302c0d8854f1f2a11a4618422d80265dfc0278167011208b4122c6472dda30c2116c01300d257ecbbf8d6b0e9208b46808815014108b68e58c6b02ae19646b587490faa0a9c1568bdb102a) (q (ReplayFast.packedGroup 6 0x20cc33380e9054e1b5414a93231b6a026402d87cb0d7e31bc2d28dbf2099000e02c802127e24e1421191dd009e004c36a800300ea20d404f802f062a1cbc0508071105620cc151910525da139a050c83510560a2c38d86952e660e24882409f906a20ac8df831707c603840728aa70d16202203ac021009e0164001832727e205242849385084620d4415883307422a5c3a182a50a661a5403a837707c62a9c40440759d762d04b2740038042016419393f1029214249c288351066013ca518db5152e0b7c001807196825cea02cc02107421f8436a8071013e016403a97071cf501d61c9866b02be44cc3ff83a1264659141f281930171016604f8071009e00841d080592c82108c9c282bb056a170c28d8d812109016604f8071009e0084050805900421b541d08e2f11f201a4009883510561b2c6ea807515f24fec177800524963d1202cc6d50042013c038809f01424fc433c806900260e847178c550fc25c1c41a882b10661ffc36587051baa12dc02c805117de01d41558d3527f60a4cbda8d2508d21b6a050c3a1124101ce5618073165d027e03887ff009e00841d087e10daa1b2c56987d105ca0b8c04f9133084a0e4c32a8873070e44ec3ad84890d4a1e0419986a92ebe21e204fc07100421f841d087ff0d962b4c171804f013e0284b2084231be9028636a80210742013c03887ff0fc21b2c56982e3013e38bc41980a0813f1f8436587d10b6615e40b28861124901c60108071009e195421280130fc21b5405140758f960e843f081930b961a12038c0711002013c01083a10daa029c0578e2f00420e840278071100202bc36a80a70112211c0a78835013e10d447c8075003a02641f483e5032647ccbda8339220901d63aa8847116614241f483e50ac601d204fc06900263154155802107424fc433c8099013e0f9402597b501b902be3f08248814f1d6c245831a80e31b540108071009e195421280130fc2028a04cc8472f060ba41b3910480e301c402780210742004c3f080690daa0264211875b270a0a9c15d82b5040a1f146da80a706fe0db46c08ffb07c6123c8f98efd244e02b422080e309ce1cf469287991c8a08d42f38de91609029e0108423270a0ad43ad8db5054e013c1d0801300d235ac0538d8107c610ac6b7981d1acd029e15a82bb1ea9026602780210742004c36a80991c5e1f8432880a389661cba04cc069002601c4027802107421b54419882b106a0ef43398bef0132213c33c87c51b6a027c00d804b00ea1e9c367409f80d2004c62a82ab00420d5409183e323e65ed491380dc8133004c010804f00e219cc41a882b10660e840a881650a1202642af8074813301a40098021077a19cc0a88c550faa2fbc1558667106a20ac41994a30e7e445c3cd900d0c2e046c51681011dca3494718867b06060ca455a407580ea07bc04c407398260b54605407180260084b2083a107861b5421a83c1106a20cc0278071109e1f143978073003a0a5462f877f0abe026603a924b2f9656c203ac3eb07c6093412d95b080e732ec163805300b6134c2af882b1066372c1988dee80e300841d083c30daa5904009872f00e20a6c14a8cf1317501c6163805b087d013e010804f2c82108c9c282bb056a01c42e18073155e06349fe82d92f7a12b490b93fe80e701cc3918021009e108c9c282b50576590403885c310020e843f087830042013c2119385056a59042a3807180e21c8c03940718042013cb208137002601a403891dd02ba35646a18b691a6a3404547892b07a6353a038c021009e108c9c282b50576590409b8073002601a4038823d00ea0d6c21187e10cb61e7c3834075804259042119385056a0e8410287c505761d7c6c0806900262fbc11e862b002601a46da83e30d02110c8f990c7244e0bec75140718042013c211938500e6004c034982f0faa199c8648071103a039a038c2bb054e1d7c038874f08ea3492038c7d501462c74826404f80e61c8c0098021009e4774034807100ea0a9c074812880eb0a9c8ee83a10daa05741e0883500ea01de892809e80eb59c433380e9022d01c600980690042013c8ee80e900e61f849c293f114420c9c41988350cce052405d8071031a4ff416c837323e65f2cb49820700ea31543a882ab209a468436084652b72363a03acc1f185a2ec46058c2918322f6c3a8807480e3004c010804f23ba01a451080bb27e2052409b8667064e03a403983a10fc22fbc62a8751055601c43ff81751fea43e422d8454809f01cc009802100d21b5404c982f22660e4c09b815f2a9e428c03b8667054e31543a88a29009d0266057801300420e8403480a702223ac462a875101762bc46ac8b691a6a34046a7813d01310446153801300d203a408881298176199c08bcc550ea242d2088c2a7002601a407480210742199cb388c550ea2413435f947e814f01cc057880100420e849f88111014e19e422a90a30e1246fc1f2411180424fc409b801300d2199c074811101762fbc62a87510556013e82687b70d82013a088c02127e202bc40083a10fc205442ba81650a1502be009802100d21b54057982f22660e4c43982a7026e1ffc62a875100ee199c5148070815f004c03487d501d231543a88667015d039e40b80a3163102be57880a39ab235bc6a18e652ce217c4b06407380420e8400986d500e6) (ReplayFast.packedGroup 6 0x60a095c88b0255059ebb9872b002d05863da88a082331f743e586c70231056e45c81d482a72c6c05d414781461d8c6ca41418cca2152095c031030a2bfcbd483e6823320044458db30061045e0c8812702320ba2051c7630d920adc37540978f9656642d940178006005c2149634802f001c001801708523b146b08a6310524c0c4138725049d005e0018429002d01a64088ff32d2e17bc3c491b8802f028c3fd80031d8a18a48e48827002e004c6a98d3d192e358c5b18d4902ce33ea00bc7fb00063b1431491c9105620a441387251abe001c1d88aff002e000c3408b8d1aa607ec03487d9197a2d140068c8903ce384a034c0031a1a1c9469e8ad9134a252c0348116802f000c6af8ec5000e43a423d8b8b012e04ac00b412790021162088c66f2bf6322a06ec78d220102c63f6889080b3204c4f640259cda1f42003c003004a02c400380dd0851001e0038003004a1ca42144007804a5e7c3f48003085202c402c86250222584c093865514a609ecbcd8e510c9615a442e8807026e264c0ef81d9126e59cc0b980072f9a16e2093c025022202c402c96530f5a1d3440295f728d25e7c0938e51167a3802093d469000610a409d86250fa61944508848125522d64b89942110de580a088c0b100b2189401287ad000610a440285551952049c38f8b131ca2289c32f958d2bed02be328861b1be616cc23c859e80531c4c4954025804a02bc02c80290c1a199cb41977318aa63cc307818d10a209ec8e58e1d1ad660ec6a781d92b2e34d43a6804b0ad618fc09b8147120e2694499859308ca1bac7ac83f2805300940578059016249acc79968318aa38746b5874d022200a461895971a6a192c38f926b2bee2044c798d6b0282197c7ac981a828320444b989b51ae9044602c80b124d6315401280af31e635ac3a68d432d060444acb8d350ad21554c0d8af70cbe136c6a7863f063d044632a8157090e629a058c14f00b10096057871f015e1ca405787dd00b2053c012818d100238ec088860f24d657dc1c58e1d1ad60504058983b03b2012cbb2816e804b0164057814f24d6054c39495f710222da462a9469071638746b5874d004a14f46548c312ae602543278e0d2829009662a8d6b0e9a38741c595f72e862da4a348ca91862025432786250d76009432f8e0d159a37420a9c0af00b2053c93587292bee0e2c70e8d6b195202c662a874d04be20445b49469016230c404a864f1c1a2694194889d04220edc64e414fae5e5dca09ecc73173e0ca46c840af80b2000c762926b1ac1016600180af08521ca405780592ee6000c21480dd2efe1eb40a7979b0c8a04f20a7c0af00b25dfcbb9800308520374bcf85ef0fd2201c4cb87d3024e294c618946915fa5c4a09ed6530f5a1d34bbf979f0bde57dcc8e8e0081bb184c0a08851027502be02c80031ac21ca402c80dd2ee6000c6b0814f2b2e31540a08c310ea604f4bbf8d6b0a8202ba0a7c80103c604420a0c47d0e3e1d843ee8801031a184c71d88510dd5037602c80031ac204f439480dc827b5dfcbb996710c8a294c69a40dd80b231546b596832efe04f4acb8d3501ba30c464e85410e9a31ac2f485012bed037669a959718aa35ac3a6977f028232740018d610ec25a0c6358d4f0bd2198406e41419a6a31546b5874d2efe32745b4968318d605042b485e90cce25da09ec05918aa35ac3a6838b1c3a000c6b096832efe5dcc529861f024e2da46188025012a15047068e0f2829009642c80b1004904e6333898f22ae409c3b386c50eae0df439f82a7060a0c8a093c61f09021d8409380670e3e025c9df92a90257187c03386570b3e2e2c0ad81c7279e2be414b8a970ab24cfc2824129867e35aa08dc6c5200d03ae0758d48822f37345ce8d1328b23792088ce530c122142080c8891351039e029965481bb15ac409965925ae0c7c2328a0a817337dc408837b0e9a0c8c4b98305130227acb6640af8f0e3874b4186672829028e0018d6080b3000c05180590e565be2051c0030e56354a02cc72b00b102663a687690145016602c80030172368c04c82c50f0e0e2c06e80030c5202ba06ec00317d102e602c80032e4618840018099058a1e1c1c58be9015f3cfc64b8d63189e1f64154881106f61c944b99415214e212c6ae40a78e9a028ea5896cc814319a404440998f0e4242044c69f285e573203ac2951b6901a619f8d5c80b31cac0018ec4809f1f645df40218d861baa009c7d70fb232ba001c003002601a453f400380421b54027805900060bd416d97bc8007008402c8003053a000c02c804f004201d436a8cbb0fc21ffc1d086cb0fa202240ae919481131b5465d84350fc21ffc1d086cb0fa20f04419882b027202240c7857f0c361724120408980ce15fa03ac02100b2000c1d087e1270a4fc41938833029205d47fa89230062116c22f898b00b7277c3a1400380420164027801300d2000c02d964102ba2abc15391dd0afa199c864832b1f4201d202dc0030042016402780130fc2016c1de81590daa553c21a8cbb0ce61d541bf877331ba317a03ac461234241343608d8e80e30a5404c405b80420e841e0882b1066000c02c91dd009e004c034805b011201c4070877f220a488403797b880e347741d083c100b620d4419833100ea1f14038873e813f1ae4273407587425f440b5405b906a))))) (q (q (q (ReplayFast.packedGroup 6 0xb0415c81850c6221b475d907317b2028a075c0070086008c1d083c3057205b40ad8729000e010c03c83a1019a1f8c038802301420f0c15c85e70582061443684d101472dc4687870b0876028c3e988072522265c1a740a39726028a066c0070086008c1d083c107860b0415c87e1025653e4a0e40c5920a4a42051cb7107161c2c62a8e1d1ade128409c40a187420f0441a83c305820ae42d990cb2136054c0c286308047001c1d083c11066010c1e182c1057201c403c80a1004a1f1411e862b0e520e2c0628db507c610ac8f992272006008c05140c5871608f431582852f6e0f845b880c520064d0477387e716d103163858bef17da2e8c3d8874d173500961d083c30dce0092051d8f7158a2af456087c1157d00961d083c3032e1f8401240a187420f0c16082b90902033203cc423057a4e12012cad3130a0092038c72b0087001c0018043018a01c4b2081371ac21b646b180eb1a5d01c6062800300e204dc03c80030086358204fc003156235846b18d3d2b5234ba038c003000e010c6278ec3018a028400b83a107860f046868435197620cc4158835014601c46b089050db22d8c69e8d2f100e19344ca929111a21d4c0f58d1f08ca156c14584d31d2e435c073809e818b02840038043002e0e84510815d07825904419882b106a028c30d80712fd2629c9e788d70abe07c2051c4350006313c6868daf1ac22d8c6a98d631a7a19242f796970cd23fcc3b391b90ea614f486b8d1e80f32d8c6b18d3d00f234ba050c0430e5d025e36c8d60811330445968c27184a301c03cc64d2b51010e3968007002e1fec0218423270a05ac9358aaf0fc20e84b2081c908ba1fac97384d90a7a000c43b8ab11ac635746a98d3d1abe34bc2f480a08087005c43b87fb0c52472441591db270a056465d91952215005e00180170083144c6b0401787421f843fd80c5002e08140a881972f5a4e14150882b14821f4200bc3a10786590441640078006001c00b804124d602243ee862500863fc413d98f314a657dc618817902521d2c325871f02fa04443f68097031a60ec05180791201044600b804124d6000c044804314a604a40b380072bee1fbc7f88c310c9663cc0bc874b2b2e09ec0be81c702221da4728899b1f6247ba04bd26b14a6565c13d8ff10dd2071c09d81108087010400b8625000e000c93580890ec61f7438f8097002a06340a781610c06028c3758043057e09dc13f85870c15058639487630902121423e81b118e1025e00b804124d60584618816702fa1fcc0038003011257dc0e18179037e1d2c04b95970252192c0c894e5038f1da41c784cb1ba1064600b804124d6001c0018089012e30c40e1817902fa097c094864b2b2e1d2c40894e503220e3c36b882309e62da4c939624812f028c04b93e88387005c020926b00061ca404441bf802e0104935816702fa058461895f708ca000c0448481032205e20d8ccab0dd206fc1a241918e9604a432585692b2e2044a7286d7110624bcc93859282c3005c020926b02ce005c020926b0006022431280071f3a04a42b4872915ee136cafb81610ce203720b0d5f702f205f4ae689b5128a1e8c06e414f8f8a38ea044c4291ac101060a78017811206c40c68801000e01043b187dd002e1c7c3098e3b0322028c37597ab057e05820c8c6130e521c7c0c68763084e1ba425a98ab04d62be208bc48508e6045c4364147865a1362044c0890e3e0102044c1b10082005c3958a530e525dfc0b3817d011204a40bc8645028e070c21580410e5606c400b8a53025202240b3977f000e2ae449695f6828f01040038191002e109c0a382bf01461cacbbf81b114a604a4322872902f202240be816715560f8c0c48185006211fc0e1419180821cacbbf81b1002e294c09486450e5205e40448190838730c42a080a12bed06fe264834c83635dcc3958041802e001c00180410852354c7628d6114c6185439687252df2209c6ae830f1ac61fb43b4851d04ba347c874842b031f150445b40418006010421487251ac1010600b8007000610a46a98ec51a7a35746b096f91ac61da4b618669136a26e44dd88d110b6256c1c68d1f2dda34bc32285e92bd22a3a00bc0170e5201020b3d79f1a85054e0b68cb08083001c00b876300821b2415b80a30e3e1cac71b848108fa131cbbf977302f230c46388541135632ac1a194a3037d010600b871f008104a6bcd8d3481bb5c4c6a7404182ce001c00b87630fba0104400818d2f56184c71d87cf075262ac44684c30b9a076a020c0170e56063c0208089aefe2354c888d428083005c395817d02f257dc3b481b1031e054cbbf8681008202248a491ef308e037409441bf827639cc5f741b1802e1cac0c785e702fa57dc0e184d7186206c43e381be838705e4bbf874b0a82266c09441bf802e001c0b3872b2efe05e40c7815303220df415f8aab0d8a05f4afb876906ae010401891ef030a350c5068d348363005c00381670e565dfc0bc818f02a6179c0c8837d057e2aac36295f702fa1d8c3ee816d1c0a04ac2e681d500820624044847f038504a60a995972efe350cae9812883231cac0be847d18621d2c2a095f7133602846a1418f82ce005c39581792efe001c30f8f9d18621d2c2a0817d2bee0104ba1944082fb289c6b341798f5a35aa0bac9ab112505b627581cd05d2) (q (ReplayFast.packedGroup 6 0x231c7df40a1835a06a204fc2b30675026e0678390812f0cf41c5408997c601de7cb8d4080eb03949714073915e03840204071b0ae56041a1406f908a165202dd4f909cd010e3ea87d7180d01060868390806716cc2d14025978e05dc5f1402390564722010c52d0f09001e29c92f08007001c00180210e3e29a2010c00701b2035477780d7019653ac0379266802f1964c71400780421c7c00b800707421f84010970700464ff416c82e321f20f0c00280b680470094010c017000e00840118f872f7a4ff416c818d0d920b7c9c288330dd6492c26782708047001c01080170082008c02b80328083001c00b802100464e14899883531c619e408b837c80670ae408c887c80470e843f083c305720b0408c828e8043005c00380211f0e5ef49fe82d9005e0b7c9f897cb0c260b0a010c003000e010400b8801298220ac8ed938500ae18341d087e1101a0084011812707d20f940b48193006639ec15a857b09464b9c2ef91b1244e051a019ccbb2a9e0b1c14d844125120394a2d4023a70a015ca48829501c203942e186870bbd008640087e10aea0a642a3401780421c8c00b4021802e1c7c01180070066052400b815912460e840218aaf004212944c54021800e008c8ee803302ba04dc010809f0292005c0218aaf005e108c9c287ff07421f84172800500b6037c25285bd123e136202dd1dd02ba04dc312809e8087001c011803302ba04dc8ee80170742000c1c580210112027c31280432c8a1fac03a4043800e052400b815912460b8c40d90f9106621d402d4033800e0e84b2083c3004647740018021008601c401980730c4a0e2c0268be900eb025c80140738046001c00b83a1078200cc3ff83e52c8a06242208377078659044198c5e8067001c01191dd0042010c03883a1078259041e18435002e1ffc3f082e5000a00cc36f8b110c4a16f44aa4071800659046868daf1562358460d90910189010e00383a1078220d4b2083c3086a008c00b87ff0fc2010c30d98a7170a00cc25a898a8087001c01191dd2c820e841e18017078220d403b402580061c94020402380060104010c725002f001c01091dd00461ca400b4023800e00841d091dd072644cc0a681970f8a005c899875700ea0ae403c8393029a3aec0709727237e0ddc526402180861ca402180070042008c03c82a7004a02840388b6f1b2e1f4c09b80731c6a204422386f71c82169c2f58c49121e2d72039cb6f0136201c4ca88d108a101c603880070142010c03c8021004a58cc01183bd05820ae40ae8f55075e21243ab815d078a5cf41d082050f7e166c03940a180861ca4003804300f201c401280212c66008c16082b901462fbc03c82a70cce387405040a39c3a0e2c5c980e9026e05747aa848118aa0a14b3781fd02721a042218e1e81372dbc7ba8dc51c0234da039c681050a20443f3864f0e162c5c5cd8dbd0ea641e2012c023000e008402182c1057201c403c809b00e6028c6cb847d0ec20ef4160813700f20e8424e8d81152a1ca4b9e802515ee0a4c2aa985126825a4c26c80d10bce524440383e311fe265421588d108a234c4aeb8d32804b1f9c315823d050a212440387bf132a18ec468868108a22c2c01293411b7901ce04d80430046001c01082c1057201c403c80730147052421d407388fa01e43338761054e04dc394838b01d2315470e8d6b0e9a01cc69a80a315ee0a4c2aa9851268213642f38dbf2071028e3eb874d0c5608f405d828501720ffcc2590628137010c3b08023000e00841de82c1057201c41d0815d1eaa195c102872910921efa012c285032a2dc457198e915c90086011800700e2010c03c9385026220cc012809b004205640a48729120e0e2c3758e3708e6028c5f74021804204c43339385106a20ac419841500f219e43618c550dd61ca471b80cd19ce0e2c33b82e90d9d026e0118007008601e401280710262199c9c28833082a59bc0108c5517de026c0ac8149120e1bac3948e3708e60e2c051c6cf294644a408d409b826e1b0c11e8d351a4a1bac3a986f880434e144198a2109020082012c007270a20cc0218023004a05640a489072b1d00969c288330d86563a011c00700e2010c03c83a107861c2c15382b90582008c01280af01361ca405187d3120a2dbc0758bfd15a238d472088110b4e17ac6248b5d121e3462075c9050f622e94223929081470a9c07540a19a6a1f5c09e8d2516d2243c62a409b80f232a2012c023000e0e8402183c305820ae4038802501421ca41d083c1106a20ac41983c300f204acb9e809b08fa044204dc8112e920ebc385809b01461d2c3a98401159d04ae15386e901d60446149855501ce1af2050c5b3213500960118007008601c40508729004903365ff875300e500962f380250f8a0e841e0883307860b0415c82a700f21c2c37484d1019a137405180eb2e7a2dbc2008e011d3e2bba075cc550cce38746928d350fae0ca45b440cd8156034475d40a38e161ec45d2809b00e5028601180070742010c1e182c105723d5204dc7e71736193c1d74023800e0e8402183c3054e01e438580710046028407580cd02224e941ef87290716028c6878b710d0205fc3318d0918aa3874221874d1c3e026c191411187420f0c0ec81db09d600140c140a3800e010c03c83a1019a1f8c3e28071004602841e088330786) (ReplayFast.packedGroup 6 0x333a06dc42301b61d8c15e8344821328dc3968cdf012214243aa88df2f72060c8e140fd8052001480180ed036a03c40b086770e5a0102078c155084a08840b080f1071601ccbb38845067a2212078c7a1282d03b6002843d005201f4801825f01da05540a68161001606541a381990e2e026a076c25f2006011c0768e7d060206f484b800b24ae077478393a50406404a076c2f307960bec6668e7528da3a0c2068e61274a06540ee8ada805304dc1d5843d000a4b7474a804b1ffe28c46708a3501fa0424913819f02aa05745928cd1005242ec8368fcf05e608e4855946d24ae130c26a930b1e4a4424888835901da047a014c04b01fa04249138155087a001474a8fff146a338466692dd085e10c4014905905e6130c26784d52616415483e9077210e423c92b844901e213ba014c005009603f4084922702aa00a40b780ed01f613548628f3905e6495c856416f887a001474a8fff199a3384218842f00960424913815d19a20554592819f146a28c409b83ab023e042426784d5261644848628361228d047e28a895d24c2071c472925b080a133cad48ea91fb500a674a811f01f600a42618fe0823f130c26a9130805310f40028e951ffe33346708431085e012c07e8109244e05746688155164a05240cf8a35146204dc1d581c70052047c3b5876f19ba1c8cc47411f887a00147ff8cd1164a338451b81370756047c2028805012247bcad488df0cbe10dc098907b02dd047e47288e71112228c0c0819b04dd00a60cf85190a2e47bc2028cdf11ca1c944448cdb27420604014811e81fb10f40028e951ffe28d46708a31199a4b7409b83ab09aa070c217843103aa42cc86290591f5e03f40d58adb02aa05745928cd1038e145426190c083ab28d4518813707560bdc17990631f8a43ec85381ab01f60eec56d8aa502ba2c9466881c70a2a130c87a41c7835645644ae95a911ca10120e1d0bb05ee43ba0dad05905f639a203ed0bb05f63a4201fc43d07b264ac51e40398ca657ba002c039000a1c945504005807e00e40e3800530ae01f4bcc8ba3194247243fb80c9a64e18d4175407d800a226201fc1c30073615c01c980d2afa0dd4c62800530ae10f444c803923ea43bcabe90d517460c747928053225500e600298572ac210f444c8161033e5abcb1f81e307b200fc748803925260d9c00e8027005600bc14f8f9b0846547c96991c3036a28f201cc03921aa0a44877979905621dda01fd56102c258fc0029857087a226401f979900fa0b9c0688ba308460d0c99b84b9078d01f64f8801d005e3e6c2118ba2807f4a4c1b38109003a009c017838908463e6a002d85700fa558421e800523ea4a4c1b381e3003a009c015802f053e0c047cd84232a3e4b4c1c492b3238606d4084803e800b01f421e80052afa078c18082fd03a9001603e843d0192075417e81e30e4600120f1c1612ac242ac0f1992b0262237a002d85700fa10f4c06800506ea3a44c95889b318a0decc9741e3ac7e42ac048992a83ab558421e81611d1243bc002992b2c7e04c40e0c09111bd0326c2b807d087a0c0c18090ef214e4c9c37e992b301a440c0d080d701a2038441c900f01921d14c629101197660b203ec1c7038201f20e3d58106ce1fdc390810323920e2c413882b065d01f60e3872503aa0bf49939103154243bc396872b00fa338466c8cdd19b620e44bf407d83aa0bf455090ef05da0344175829f000a0fbc1e68fc500fa0f0cb0a981083ab00148539327215e1c9455090ab09aa1cb4856878b263107364698d6c838f3a2417e81c31ce9070618183010382429c0e1c7252af907063929580806f00dc8bf9273267903ce02e91fd22fd00ee02e80f323fa00ec8bf416f8c6205ba0dfc5e30bb506d69c681f483631f543a4898e835b000c1fc413d827a2bba0a9c15315d906a640887d51991044635f811082f7000c46f409f813e05ea0cbc5ad032d066e33496011d65065e7338909127e17fa09ac7cb0f9a04d2009c7d50025022e04594a5168d064e47183d483231da43f8915712d656541e586f4831b05740be86b0831342c417d8e84830b1d34b664183857a04c20bfc003087905f63e787c700460f020bccd5f17d20dec6274177800655720b6c0032ac105ae42b8c3c82d303cc965414f829e067c0b0c00321ed053e12f819f000607040da8161244e012c0d2814f1ee105860d5800302d2067c9a0825f019e04240858161099a053c7e68fa31d963efc7e4832105fa13cc31198f717460bfc5ef4169833e013491380cf09ae05860cf8003035607040da8fcf068e3dc20a9cb6504ce35520a7c611028f066c0cc80cf26ed04f65b382671aad015632c9725017e15e402a413982721d742ab8a810e52553a09cc729058a1094aa78057003e0a5c18b80e509ce418470140bb817613fc6e6412b8e6215241fc41279022360a08dd0b705f63a3208cc7492171045e1ae95cc82231d3421080cd01d7232419140dfa6761beca3540cd8842029a065c47d06fa1b14394871f0ec222ec99d8a1f01a6152c4fb850700a65472022c5690fda191433485e91d66126cb9a89b5136e26ec468893b12b62a3c2db86a1008a26a4249846c818b12ac3fe8896817713fc81240b981724402057c0af158d02e64538fc70b5a3f0204dc0e1013502de699837b188d02be1bd8aee8147))) (q (ReplayFast.packedGroup 6 0x15d4302963701aa1d6c238936b232256140fa85e3094e0c443c2873c81ab02343288003026a035406c98ed0d0e1f1401e98c8826b4dac238808d029616742ba89a10c0a00c40c381d908e215d44d0936b011a052c01881870b3a19443ad91cb0c0a35cca7f81350e7a407c1004135a3224cb409a414b8eb61b4c101408d88e2120400a87df10162a640468fb91d9a1e5c31a408dae16052c238857513424dac04684f1046a3b32046c75b004e023406b81e903e908d63ad847126d6080e18981f4840312d4ac2408f811e29ca0fac6af0e7d071e414882b0b8905a63608b48828b0a54521409d8b520194334809c8133204404c4121869a0134661411d88de0d5a08ac8151311042e3c69268820b193405340f3b0520ecc4088191036103be31d859f05ad013e3ea804e813b19845c840938b1605143008941110d001e06c8923000d01a657783f519b9018e03182f705f6393a031ce4d06063e9202fc575112d011609e837b00890176b5d8baa808b2b1c7cc8b3280771f548084011878654341e0400f8836192433487ef102201143a5854100d21da43b5876d00ba270c0e392690bb2263c4d2894f239e17c42188939123609a49e4800f0816080c11f809d19de15c4270891514ae2202007c6690c9201143a585410fde106c034876b0eda204402e89c324d2253c8e785f10862269448d826927921da444e85d9127217a42f381c7001e33bc27d820f08ca23042258137321a16ec2708567122a168c5458880801f19a432480450e96150434687ef083601a43b5876d102201744e19269129e473c2f88431131e23ac4d2891b04d24f243c38769113a004401d85d91272220c0ff8093012a21c4079800f00be018c04e85ab01de4e9473184bd208103be7f184bd1cad02762dd844f10a5018e40886690eda1da43f787bb073a16ec460806309e9017e2b9839f024100ee20d81ff00760254101904b274a3fb4007c87f2422230c007811d0612104a01dc4e909f63cec01d93a91d41004627481ff0b525234646805f0d1214c429a809d040613ec232803b118200449d48e98813b027407793a5208a2b7c81e40ef9fce2b7c7ef409d8b62484481e811503e9017e274841b04ae096c04e8f8500be6434908820f001e047404a89fe813b07fc1008203047e3d2c25c8ed280bb1a342d48681008a13a43a5854100d21db43b587690d1a19a432487871c52017470a86a31bb6255c2948527128a38947139459089a4bd4c35405d8d1a099c134826300ba14a42938e251c4e1134043809c80bb1594a44810b020a387c6ff8e1100ba4dc443180ee80d319a43f791bc808b08e402281690e4a01a20b4cd5d0faa1d240e38d4a80d3106c03480450cd208d44da8ebf047a1f543a481c702d108f60018cec846b106c03486491022251411a94591bc508e6022841b0c925b0c2f989b5128a44ba022c72b04721c7c36a841b00d216a43468d670ed25b0c4da89b9137623b4468894510b6256ca2c8599008a2c546cf8c19027e3e740c28c688473090411c823d0836192440880032eba20fc4da82350e4a361a120c72b047b106c034823d047235da11ec41b00d21e1c6c58df90faa071c6be40698c9219a40344239ad8626d44db8945132e516411c8d7d0c92106c2f9872b1a3d011620d86490cd217a42b480450b22297435042398fde17bc40342378d820aba11ac7d5267108be07d823e845b5bec414880e84535a6c41494c0844b19042b786712a3257344da8963128a0f5c33f42218006452a10cc0032ed100fe001803e80e355f4038421180061cc2103c00311350816001843683fb000c1ec41f1800608920f7c0033021068600181a083db000cb5741eb8f5a332a0f4c6cb1b11078e028855c83ab28ac71541c790262dea0e1c41b136507063258b06837f211430681bd8c4e49acb568c610d6d06d612d819c83571504652419b97ce000cc2c8cd6831b24f41e689b083030dec5f840af815e2aea0b8c621031905be1f8976907ea31da0b4c00319d504fe30e861f02c104ee36386ea823f000c99741098fc21f6c0b640fd82aa58fc212827b0caa39749ca40f58006337a078c1b111d66272076d8412db654aa03ec7d52342269451c82a7126652d2036c3690275018697692d3105d00d6bd881be805310f40028029113242ec0308e9100da484c07e81af21de03c401a406d8052226421e80611d2241b40de803502aa2aea030c029113210f400292dd1d2a41b47ff814f156e055401ac43d0052226401a80ed1d2100d621e80050052226485d8061006a43bc1a980f501fa41b45e38bf113f22c8c55d8fff07a205749d28be1205e193411b816910be2194433895d114a236413783830cda14fcbf94035805210f40028035242601f201ac06d087a0014014889921760eac8368109023e00d440296dd07b207749d28a3c823f3c9404d838b02e20c6451e92a4807f20140e040358052226421e83ab000a42ec83681091e4a00d443288e9007e3ffc203403f913210f479293a5147a00fc952871706324b4c9b14109a4ae59fc855831903d21e7207ec0f506a6484c9cc8fcf25b240ba076c43d000a3a5403ecfff178d00a621e80050052400c03e80ed036a484c7ff8ce101e23dec07e814902ba05647b18b250212132466e838b1356036c2e380910e9204fc2348cdf00de) (q (ReplayFast.packedGroup 6 0x14dc39b8f2b0fa216d43fc8a54806f17f4945808701023cd479b873d014a18448c8400980d6024c3ed8081006e039407185330a5e110405e80a92516511caa284e30e761f4402d87fb0fee02fc536914f01ba002201bc06b0126018405e84271c8603ec03f803726da049408d4037810a0204721928b1d8e3c542f1805b006e0fb2092c4272de6026a08dd1eb0e2200b409280411032139a07dc36b25f502f60498e43084e02f494f92fa817b024c03580bd15050186035809301021ce403087f90ff61fdc21e8a6d30a2453c0548009251603ea030c7390fb6018491780a9288e55147bb40a980d6024c041808102363ba2030c06b0e72024c213807f0106020431a80610cb654f4ba781291dd23bac53282311dbe20e41398387015104a621396f32a7a18d4049807f049607cca97803100ae147207dc0dd017d018653080610e5a29d206eca550102029479885b51dad02fe0408f271e423b2c2da8a93153a199454840a5907229545548661154501ae049919b014a038c12b825104b617f453286810c2201aa052c0932a7e466c3ed85fd288e28743e886870102021c0428f110a7214d436580a514d902f604080851e2e3c5441c8f0a815304d44f040a5a756528c78240938152029442189dd15061c9c52480930e9e299a049ca6705ae020c043808101262a7c69693c508d2502a049ca590106021c04093e11292246427c8469149d0186043808100c2245c04940a58152021c0408a6100c2245c53a809399de2922030ca591286020c04393e11505016e94585e30fb61fe4a0085e500b6038caa240559132444a000d85b000100de2da8a5480133c247a186f11e5d000602a8037084a1a9c32a88450e4a188c05e80092d8202940009301042a1af2000c6551d6e021c04080850466000413e877501263c4471c94a300c206e47828f1d05f2271a052c84530ee30da049c0870102021405f8f32801300dc05e8623084a01548ed86a70756195434681ff0102021400482330462000413d97b3014a024c05fc7331e25024e040808501261ccc78640938376024a052c08701023ca47998ed1034e024a004c62303fe02d40048083010a59cc05f8215014a1ccc7a9901d202e050c72d40bf8c461954b56807f2826628c00f8ed8814b02d40048083010e029205ec0370eb21a9a052d0471cbe3d5c0a1903480ab00dc3538759108a188c32a815f029a1a9c05280550426090c35b40a5843e27ca02ac0830102021407d40378caa21140418081010a188c06e803709ee0294b5685430e1a09f409486550c465ab413e88450d66015405f8a490c9602f202ac623010e0204a4e987700023ccc2c48055150e02f63208a8c80ab20cc3118054814b00dc06e8655108a158405e827504f61aac09580a5186e2492052c03709ee037405e827b1492192c052412b810602040428129860e4ad407dcedd0e6617f205ec5610c46195442286b729ba02f40928242817b195442286230d6e1584a6e8833275e504c00d8242806f037439286232ece03ec094803704364a2c26a8138806f188c392868d03fe04ac11396732602504c00f85d7017a020c04390471eae400401b8e5e8273075c8e689d2825729b40418081010a3b742fe89df0e723b6c77586f109763b82094c55100fe5d9c42287db0106020404286ab0446085c3548ee91dba17f41b7873902373b7cb038eea81f75d9c5368655108a1f6c0418081010a5ab4359870d04fa088c10b8edd0bfa14844ef8eeb1db61bc42f18ee081bb15542a1813513a5029609a89d8811f05dc06e800303421f94402809102c202943f084252c7e2a940d6843d0f9e1f243e683a501f6179c11085f5325233e40478129136a467432f96370bb6438c93384a3051a39ec703811b175504a640281610006024455287cd072a58fc153896311da1b8c40f87470e921d3c2078411040e084418281e131da278c0e3903281f7201407d820501ba06b416b81a10fca023c09482070e92501a094c80502c2000c0488aa50f9a63b43aa812b0aae1b4453d889481f703740d682d7034215a404795a70b1d023e40281610006024455283a3074a119423482110eb2023c2ab8a5a81bb000c0488eed000602444028161239606840cf977f02ce427c2f794df133a256c4c98937132a2514b4b866913620d8c3f288050ace063449e85b701ba148c95186e5045e5022052c1a10fca029418c880500060584048819f239628ecbbf81670cd217bca6f9697136226544c9899d06c6251449b895b01ba18f4a0486e50ade4a8cc2280fb0b72063411f40a580060294103880501220b5c3a883190daa05840d088110fca04e49488129084a2a94b1f8155071606b421e992911f60a9caa496bb1ebd04a6402977f087204a209cc3190271029618c8723014a04e620c8e2d17f102960d08811100a05843aa809105ae1d4418c9667136a0294b1f8139054e204416b8805295a4134c948794814b068440882d7100a5dfc0948a270bea26ba047c65b0eb2646c28780a5011d052e0c896c8826b000c0cf816e811b04d40468160826b04d40468605000615d43fc94c11052305cb854135811a561c41494c102c103563d390fe811b0234ac38829101e15d4c18816c811b15d44d091cb26d6000c238808d0ca216740a5813501aa536c6b991a6826b061c01e803081ab) (ReplayFast.packedGroup 6 0x35bc69a88110fe21f5c0308d5905ae212403780bd001e64ac1e383c131521f346a1808518aa024c51480a7009a1d9c7b040858fc20af47ad983d21d234943b3818e80df0b5c01b83f71ab234d43eb8a7f02c2000c0ac81c902aa00a44918b690bd2350c38f983d1ac21d9c3a498c71a01018601b83f7015201fc69a87d71ade00fc0b0806b000602c474a815500c20214049803707ee2da46b782bd1ac21d2403781c31a01018601b83f702c205545b4815900063a5453f803f0776340486486cf013606747b0876700de079c03040b182c202f4007827b0caa33a2007c0a9017a0f043e683c7006e0fdc680807f1a6a1f5c6b78a7f001e2da432680b1057a0aec6b088950e92129494798c6816300dc1fb8b69274a000cc9580b0817b00dc1fb8003015264ac2128423274a2da4058c093045621644f3407f82c2000c0ae81d5006e0fdc03f8d58801f00dc1fb8161015200fc3e387c9154a02c43fe8d6b017a0574bf48b691ade3404102800f1ab102f601b83f702c2000c552992b16d2340469a806f12be0b3a058c03707ee00fc6b5803707ee35bc054803f0e5e00dc1fb80331ace0b447cf800302c21f2455287e302e620443b480990162341c074816b16ae1f5c08240b18ed251d405889b70f72064a054c03f006e0fdc0408c9d1936327c3958725010f325c24b8c9880d705cc01b83f707ea0204096812f0246021c1e18ad5030e02a464e8c9f19063244b9886b1085a01ac64a40a9806e020401f80a902d902d6a64872e810f048c097812d003600ac0b9803707ea02049da808711622b541648187016a1b9c3e840b5806e020401f800301521c7c40140a98fc61fdc64d8c99193e320c16880999fb20e6c21688aa810f10d4043872b012700fc1c5803707ee000cc958e1d0311021e097812d0056006c9da84350dce1f44001808700f61cac0b04087a8ca1cac38f895080d762a4647403f807e00dc1fb872d02c2021c049806b1a69024e001815d03a901ae01b83f70e5a021c0b0806b12be3404001992b31e62da4167806e80d700dc1fb872d02c2021cc7990c91a0200fc001992b16d2211c3128d6f10221ca46b08b951a6a01bc2cb81e7059e264432f88f315ea01ac69240878e5200dc1fb872d1ac21f5401f8d6f0fe220440b080031ab201fc69a8087084a0554b1f8aa509620a9c1ca992b0e46359c87182d10d823d940498d430c2642ec2c585852415024e2b4866903c9021e396803707ee2da4680872d006e0fdc6ac8d6f041601ba03fc03707ee35bc7768d0100de082c5b4403f806e0fdc040872d193900de01b8729006e01fc07a840100062b6c01f8cd931e6023a01bc07f01ea021c0498037000600fc66c842502aa023c3128a4a806f00dc03f80f50fa6021c00181830152068466e81fd18760844136871f035a2fe466d864b013102a603f80f5010e00dc04980a582620b040c198db03fa413c5524037812601fc07a87d3010e000c0ff81a119ba00fc408806d0d8a060c1538c3b1efe1d34487821114be2c9401b409589ca032a049c07f02c1021e040800302ee31fc3928c7b0e5a320463e84970e5631e2042c3bf0d9e108c1c540838c4205c40ae87c70f923b22040c1ed07de01fe0018ce10e4a336c001872d0e56337424b8cd880f319943388ce480df000c66a8d5107ee353c39687251a9a352c24b872b1a9101863f8948e8067636c240803302ca054403089070aee18c437588331f3500ce240806f05820ae409f803280df12341a840618902016ec188160807310840b4403786f603ac0534009994e2d1c04a8c38800300040018a3507ee27e2000c001001229d2000ca7d00021cac533400180b62a0c01b88cf00022854408842100c2190c52c403793f2016c0008a1508420204042874d06f60c9200ac8450c4e221441a81be80032a0c0008a6100b629f40418087010200543948a5914ea190c01b93c5129a252c44f89bb1bba289403c871d146a29b47ec8a44806f1ca453a8a5914fa020c03f928d0e3a1da4536401594b2016c0008015006e020c043808114ce01fc3a793c508d201bc4a440378c8629f442287db0106021c04086391292246401b880b0ca2299ca028a4e806f020c0438639129a23cc2119609144900563ad8a7d0106021c5248039002a00dc52a88f1129618e203fca7d108a293c4078a54800300044f4807f0836291203fca8300fe020c0438a2514b24f844a688f32c1101fe3248083010e02042118a8314b24f844a6889f041e04dc8ed8a3504162912037c919178901ae3ea907e80c31f54ac4405b800227a201bca7d148a2924530891d00de2892004c72d14f9000653e8001000600240418087142a29145418a61146a10644c888f112964f8452c4009806e024c00485fd0102021c0428f1100b63c8c8f9892680b7021c00480810126018402d8f3680c300dc04980090bfa4a2c035808701020954791806100fe18442ee407f8b52021c04085fd25163b440428f1100fe1cb41b8407f816a030404380810dda1c547c68f0480c3024c0408087001217f401b928b1da201ac79a8a550b6a16bc7958f330e0217f40408087010a3c4421383712cf618a4260821d1612068c71c405b80d6581c79a403781260024035875b0102021c0428f1101ca17f407191eb0266511c9458ed11e6a1f6c9188f23006e)))) (q (q (ReplayFast.packedGroup 6 0xfc01b80032e621f243fb872b1162009c1e585c7311e073424b8068804f00fc00080392e621f24458838b001e00dc01d81db098608ec30684cf01063ffc0138f5f014634a2013c00f007e0bdc03b85b11f4d000601c8001007e4b74013838b09920434985802f02aa26acb9887c5070100be00092dd004e043401f809b071600e40398281108a1954485802e807700e4000803f09ae009c01d81d30c4601ca01dc03f0002135c013838b0846010401c83c7012e1ab431495aa807300dc1fb800302c235bc03f8d350072179c26b86250c263564102992b125900e601f80390e5e000401d802707161324086930b318900ee00780371ffe00fc01c872f07ee01fc69a8a7f02c20004001810725ba133c261992b009a00d445886cd0f920f7438c8205013e09445234039806e0fdc01f807f1a6a0584000800f000600e47ff803b25ba133ca88992b009b0e2c70e8f5e80770004007803f004e076c1c584c902aa056406d403982c200040e984d7117a024a000c00102c200c6395802f8e4a00c2000c04d001e00fc01b83f702b60004395871f02da35ac6b78b691ace3e7c0ae881105a21da41c58c551c3a34d470d864d01990006007815b026e00dc1fb803902da057469a802f03ba3ffc2618000805f00dc1fb8d6f000618943098d59040a64aca154001809a00dc1fb803916d2003c0ad816d02ba34d4326815914fe052401f872f124635843ea8d6f102235ac3a485e703ba133c26a8001133260f40178767006a01ba000c00f006e08ec02683f716d234d43268d610faa00fc6b58d6f092e1fc43a48a79040a16c42d68001079641a4934400180023eb47d38fa91f16145421989a280730134007803f006e020400187250c52014c0ee8fff098608ec01c8c971abe35746b18a6901060b443b48811007634bc32680cd189e00d40318d3d0b62171c7d34039801e00dc31481dd098608ec7ff804d0e4a014c0ad8137007e02040308c9b1ada359453b808310221b04699864d00d6350403180350072314a035c5ab0bd207046ab94bd1a45018600780370c520774261823b1ffe1c940ad813700c207c45428d6901060b443608d3700d200d40318d450b5617a40e08d5b297a349a034c00f007e00dc1c58c5706f63e941e690b080c31f5400780370c520774261823b1ffe013439280530102204424b8c99010634c4326806100d2314477a837b055606a45a481111a4101a624b80811932020c6988a6f0c52077403d8423006a018c69f85e91aaa06fca5e88311b3a0c1404240638ff215ec2f0406180a6125c01b8d310c9a020464c87f110221d243ea800f007e0fdc1fa800306f20e2c04d84231de6623c0428cfd018e102403e941524d21a440cb404d801e00fc040804d0e561c94018815b02aa326c0438c9e806300fc01b83f5000601a40188af2809b05840b6815502b5009e007803700c60f3c1e680a6801f003c01f803707ea000c013806915e61cac392803195d6125c57640278152009c030800f00d600fc00186290e4a013404d80751c66611c0ce87f9281a18344138030806b01842118f9b056a22b2018c63500621424a9e88bb0d0e00d2030c423057651f2026c00f0c5202a40138f9f084601ac0268061154a58fc0aa87c91d4e472441484ec80c30134182800f0e4a02a40138f9f0106014c058806103960262058c04d060a003c39280a9004e3e7c04180031d2a026633e8053006e00ec0b9803f000602647b185c7311e19340e68749010a518c681906712ce045204cc67d007e00dc04c8d6505a2029e73c8303216102660298037014e33ec6ae8d6305a21fd404c40a7806e1d240428d031ad2419c1cd80f92875021601b8811092e34c467e864d083603c2030c00f015200dc05e93a51d4e029c4f34053807e2d9c5b58b63092e2d92026c0a9001e009c314842300d600fc001803d009a1f3c3e487cd07464724413882919420d241dd82bb0062014c115928b061604749d44053815201ac0078027009a0e8c001803d0c521f248e48ca1057600c41dd97310f9a1f3c49a818b094657249418380809b000c01e8725084600fc55283c102b201843ad850914a20e048358d9c804f02a4007803f00060e2c042804d1d2a07140ac86cf058e553c65d829b004e06fca5e883103e9009e054804d02aa00fc1c580031d2a1b3c0078083010a0564aa7870b058e0a6c0138cbb0cfa07240148037212201ac16b80bf0e4a014c0588d6d1aca2d9c6af8811007102c61bd80b1295626040c287930ece14f4a24820c8163171c6ae82d12161014e02980b1033a1fe424f40b181c6062c2574053a8f6038ca78404d807e0214054800f009a1f343e283c110561c9405a404d810a02a4007806b009a18a401f838b017a32ec001803d126a05f40ef87f9281a1834c4a882910560e8c44a805309da02c205fcc4d1076314a058c827007e13ac3928eba809b0214054800f007e0e2c05e8cbb000600f4035822b039e1354026817d272a22549cb9895105620d49d288590ff206f40da80b0817b0f0c36783c70f92073c01140b1806e029c4f3911316c1029e00183cb1b8e011a042c72b001f05cc01f803707ee003c6b382d10fea35ac6b780991a01003e01b83f7007e003c6b5406f819a631c621406182b218cc7cd400f815201fc0358173007e00dc1fb800314fe) (q (ReplayFast.packedGroup 6 0x20c400391c90ff6135406a834d1986020c1429841006500fe3958030805b00c42cf8835105220c4a1088b50b46541400f8007005a472434087f70ff61cac396803f01060b2423b8297008e12bc06980751b39011e26c81d1006f10f401b403f80621fec0038681050a00fc26c946523f2000402a800c807f61042618033832a00e2016c0310b3e22d4a8288350b4620a40038913006612e49d4821f019e034c016403380621cb42cf8829122620c445a9505003e20d41a285a3000e01a41b2955b013601d4264802d89b212bc4428031000e0b4c06195ac803f00c4003801f16aa20c441488351226120c2d1804b00ae0144034834b0e5a0d949628075206d009e74e82ca802f1b4401a400996ee0a546504007800e1ca40048723000d002602380170c0a3e0c0468087008e181400b8f83011e05ec04886c1001602340408009007e204451c80470aea009a004c605002e3e0c023817b01221b04005808d010215d4004802788ca016a004c08f0dc2204403c4007808e0024752872f0012001c3028047000615d40628b9502d900262ba80030012001c30280c502ba005e023816c8013011c39780470122001c09b8605011a002c00185750066120400b98e301de02cc0458831009a204c00487d900be009c1538da102761b240b08a0f12f9009e1dc8001072e00b2004c08b010a01f40f5807300ee009c004837b282a403c705405f9026011c046800b010a2372003c04702c21814023857527ee120c72a8a2b000612d439795e5118a1ff47718187000e1a1a023c047045900de030807a800f039401b8006808f203c4149587108a0294046872b0ff2017c162872d0716002c2ba962d28d2316c0018725008e12d426786cf0dfe013c5f686750f62226432f898f22ae07bc42089870ed22f3a02fc7f90c0e000c02f40a58c0e000c3fc8083045a017e02f84b5045101ee889819a807f00fc03d407d992a01f40f540a1908600c2002c003000901fe000807e80671cac01940598c7a016204ec7d5023102663eb85f8812f078c87e407d8a8201f2047c08f0016007432681fc812b34fc5d38c11046e2ee2049c43d00da36346698661017101b687590230c5e43c2018c00100d9009e0138030807f009c01f4009804e0022048c0271acd022e013808a811f009c5b94087804e03a2042c02717250206013826480ff009c203407d804e329a03dc02718e901e60138d6e80ef009c61c4073804e2f02036c02717dd00b65e88027900a05b40168077000601cc402817b02c200040d08ef703fa009c3948bed1fde06b4326889900da1d3409387690e3e2faa036c07700022e8a013c073100a05ec036802d31b61d5c0b080791b3205741de80950e52212432e802680f301cc402817b0e5200040018899087a00b440281fd00e605ec03682b9058201dc36287570e3e3aec06880e109d602ac0fc402d80ee01cc402817b00da636c0b0800103fe294c0d681a102ee22a42128155014a00b439480df09b6013472391c50caa2f9a03bc073100a05ec0c1816c80e720140018161011e02443128feb02ed01be1d581ee80c70004031406b9a7e30445fa85fb180501a64188c5880cf00045f1406582124d52023c109301d00de08494fc804f042441b400d80022f9a005c0650e4a0034032872d0c3a019c262800308f64dac04180ed1d36058c3958137009a2c5c034800b0cca00dc05d82530cc261243ea874909fa342a005c43d050a009c005804719a6099c2f8908c804f0a14889906f0a7a2714c24813d004e054a034c43d050a33e46c6806920de2714c24813d31ee25fc0a94069809a2c2401b80a103ce053c7fe406780ca3a6c00681630106187432b936b0d025ccc422855521110036006806529c21f1ca5f400d80ca003423d96910075003603294e10ace1cb474d872b00064dac3928067009a204c58b94e500d2003405d82531b721f640d886c102323e24156807917a501a621e86810002226472c903080cf26b46c283ef137d01960b0806702ba05b2031cabb11324142030c0011131014e3b498c6809b00045f2404180022fb201fcc2d055637ea01dc001043100e60008aba806f02740328141171100c663f82d11781009e3329518803b00045f0400f9ada060462b400181520004001801d21c600c406b82e1004e058400787cd0d9a43e41e0400f806e0fdc00e8031004e35bc001800130ae02a4333803f1ad605841ba90e3149a5124c62800f1ac234948748a291c3a2da43ea81ab01fa3562007ca4d289263140078d60806302a40008003005f6034c5c82e6804f000400180a9003a1c94871401d8002000c00e82eb30ae0b9c1ba8833318500760018001005600744199857264e2a5a000c17f0001003e69281a918a9000601b83f70102000464e8725006e02040008c9f007e326c1fb8c9d1932125c3958c96800300e40188001001e00dc01d8fff0072000c04181db099e009c1e583cd1ec63d1c2c58fa8804f003c01b80010076076c01784c3047600e40be88b10f9217843928027099e020c7ff80411f4e3d9485b85b10b1634a2020c03705a20f3c6b48d311aaa62a469f402f804e0004007803b03b6133c01c8083006e3ffc01f838b017e00bc02082f7079e3efa020c38b21623d9485b858b016d00be007803f006e0f2c1e681cd06f63e92013c0010072) (ReplayFast.packedGroup 6 0x14c5914015806200143958001001a2aec30a871717da1d245d68bfb140e005a008c031000a00040068abb0e4a1cac30a871717da298c4158015078e0a9c5f88beb303a2fa2006c031087a00140038001002a003c0cf801d001a17dc0089515050a18448364011806200143088031084a003c0cf800d000a001c00e85f7087a0054014940d078e20a4281804a800b10f40188001002a003c00280190c520084008825b049a444c5f3401180621cac002819d26c600ac00d83a50021008626a803100321cb40118629000a00bcaba80e10042077c0ac8137001e44e429e800117da020c01e87b10e56009401a953d1f3500d602182d7082a20ac41a842300b2220ca0a892f2d7a02245478be0805f00c400c8629000a003c0e2824d021e24d414383a51549009601880190e56003c39686290046001401e957503be038489c815900421d6462f953d0069008e3928030803300140008015157661040288044800b00c40008019157600940118004804f3a4c742878b1d1d008e00080191576009400a800f0bce009c01180d101c23a740178287222613540ee402f82aa33dcb1f402380620bb401787f70045009e018800100322aec0128027002a003c610872d0e4a2fb41768c1d307e438c06880e10ed241c42128286804f00c400780830002005412f8047006200163148004804b00c400080191576005401280570062009c12f800100322aec0418015001e011a013c031002a00640008abb0106009401380391806015402bc6291f9d015600a8f490bce162c0ed84cf1f9100e601880150032000455d8083004a00e401998a9003900ce0008bf0804f00c401c8025002a3e4400080191576020c007815503a635cc2758029231a00cc7e88027075a3052013c0310cd21cb43928bed0f0a009c69f40398002003c5f340278ed23eca012c0250062000400c8abb0106005400783ab04be009c01c80478bce076409b804717cd00e601c8030808f2fc400e942b00cd009e0008bcb179a2f4c03f8bc911ca0404a1540258062003c00080191576020c16b8015004e009401880270073000400c8abb0c523ffa013c031004e000400c8abb0106005400780330ba600c4007800100322aec0418033079e00546b984eb231a27342d78c150e5a1c945f687851a7e1da485f403397962f342f48bc8804f00c400080191576005400781552c7e2a9415387cf0f9200cc2f391c905ba07640ed84cf0e561c94414884304f2130c5f68065133e2fa401a8dc9004e027c69f981d182900ce018800f0002006455d808305ae00540198025804a2f32019c00f002a00041e7804d0d0200cc85e4025979650cc5e94019800200940cf8015001e00640a78f9125ba519c7ae828480330054007819f000206bc8289763284a3f44019804c802b000c030400f8006018402680310072011c26a84cf09861cac39697310f922a943fb87c50f8e189c0418015054e183440980010086015c02a8bfb001e108c45881d116861ad47e9865f0dde00d403584630ade0062007cbfb00ae010c4098ef700d62624b018ba311962cc4600800f1c79015601888450b2a34140738aca808f000401880390e5a1cac023804d1026136cb9887c9154a1fdc041860d0086015c02a865317f61bbc03589a50ade580c4a586371662079c5ee40558062211401c973100b61cb45f680830e56010c02688130f922a9402b805912e626d43fb8003178e2fc45ea8fd917d5011e01880390e561cb4b9887c9154a1fdc3f187c50c4e020c00a860d108a00045f6804700b2016c026805700a9016e377803080b31d1c0898bac80af18fc3218b2680ab00c44098bed00860a9c42280550d66197c9348c27013a30aa02ac81317da010c29e85551de2505403587672c061cf43a28335001d011e018800100721cb439597310fee1f1431380030c1a20c43298bfb008e56b407188ba808f00c43e48835078204dc02688130ca618ec0418043154a1fdc12f86ef00d6208cb01889f166247845ee4039800610f40018031002a183401c804700a3012c0a38499036d011ec20804680971744a3381a4808f188c01481af25ba06ca00ac0310c1a211431191c9110a475c21e87c9106a0f0c03080470002005402281af1575005601888450c46221421191d7087a1cb4030838b106a47243e483c30002109404b8015038a2e8c4f289df178e115c10483211e06047c76540478062211439a81d1002901160cc9841074a0f0a019c0330dba303a019c6610ce23082016c0310cae20a4489872b0e5a00cc0228c5b0062020c0008be9005a07ba022c0310066020c41480c30e5a1cac32c86510cae001c41a883123921f1c00f859d099e24d40ef957f02e900ce0188829106a47243e387c90066011c00f4033806220a48e487fb000e013432886810cb20a14396872b1226195c41a838b0066610401d888502a232ec0fd843d008a018c34084c328ca024c06984e6808b01140574033806220a48e487c9106a00ca022cc5b011205e43ea804512f63dcc77a8225001d01161428051008a012c6ab85f10cc24232025c37b189a012c622405197da63dc5ef805d0097150402c40478b3a00ce1e0803a805b00c4041865928d21f5431d804d102620a406186d5000e025444c9602803f167ca1088b50b46541400f802d006200fc26f88351052))) (q (q (ReplayFast.packedGroup 5 0x3d445f685410012002c01f82d70be6014a004c00117bd000e0018015000a008c000803317da00fc02980090336006431e804c8033000402b4009800a008c00b800117da00cc0038067007e014c004863b009a194c02a822517690026002803b004a008c00b800117da00cc3b48007001200fc0298749009e00c413b89bd000a000401d8025000e00c413d8045007a1f1c01988110a7a15540fb800f1de1005e0008bea801f0094002803b0002001c31d8dab04f600c2004c009002a01d2004c00111320014737926d000e019c0198023001a002429b85390a66004404f9245009a19c40368e23221e40c4316801502162fb2004c0011132038c002803b0066001c011800d001202843af87a909aa154c00c95ac8013000444c926d01c6039406c8005000e019c01980230012003c2de852b0a52066c334911917d5003e0008bed1132038c002800700ce008400f81730fd608acc33800f002e007401685a0801f00140129295168600d401f8835001e048200fc011000222640028e6f24da001c033803b0066008c0068027007a00fc26184cf0f8e014c051801f0e9201343c580990039009e008800111320014737926d000e019c0198811033620fc4da8019006e40ec29a869d0d36028c710952c803300cc002800700ce066c33480e301a600ec12f82870032007416b85e928610086008800117da22640028e6f24da038c0038067007604d401995ad004e03dc9658869125200ac0ed80210336012c69d801c804300042888005000e019c019868d0a8a00fc3a5804f004100ae002803b01c6001cad6800117da2264737851100ce00cc023801d176e34ec2a2874b00435d4c026400f804a4d0407f8049169a02b2004c0050012000cc2b800f0056008401c801b028a3282015c0030191003e1b395810056040a004c003000a615c03880210072006c413882b065e0022003c0030086003c0198005004600fc0008bed000e0b5c000805300af2ecc02ac001178e03cc5f5405380022fa2028c6c1102225cc1c78f6b12da14f42328fab0de5012ebb181571ae5011e016800712e1011620f8bb2806306f401840438e2e00c201ed731006100e638e8030806b52f4018402f898a00c2015c721006100a63148030804b211401840218fee00c200dd1c9006100660188621000e055cb48962d0af2133c49a401783de62a40cd40118062005400080030e4a00445f58bc717da1cac3b48be90e92052a00ac72d00610046002806f1785003e3068030801b1fb43f78d3e800b000c0188001000a003455d86150e2e003c00382d70e561c940088155002a2fc4003800100862fb45ea8beb178e) (ReplayFast.packedGroup 2 0x8c0198001002e014c7a88050801300540118010800f008c00180070066001400a8019007e009400680010076019c5d1801700a63d445f6804f169a002c00482250099002e3b4874d000200bc005865f003a573408b8dd10b1a19344da841d1641006600a80118022000c0038033000a000403380170336)) (q (ReplayFast.packedGroup 1 0xea000c0070012131c012801b0f8e4fa42aa8003001e0002001c01500810006004803f000a001c263802500361f1c9f48013000600542aa8c5b09aa) (ReplayFast.packedGroup 0 0x80050052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42537 : (runProg 6 (evenMask 217) (s42537,get4 s42537 0) p42537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h84 h93 h96 h100 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s42537 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 Z3060 121),Z7301,(R u1 Z4 1)⟩,⟨Z653,(R Z4154 u84 84),Z653,Z653⟩,⟨(R u28 Z1414 28),(R (R Z5147 u84 84) u127 127),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2268 u36 36),Z6029,(R Z2268 u36 36),(R Z2268 u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3390,Z7474,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z805 u96 96),(R (R (R Z4466 u32 32) u96 96) u127 127),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u100 Z1752 100),(R Z5326 u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6818,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),Z3633,Z7727,(R u71 Z362 71)⟩,⟨(R u28 Z984 28),Z4861,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1957,(R (R (R Z5519 u32 32) u93 93) u96 96),Z1957,Z1957⟩,⟨(R u116 Z2645 116),Z6955,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z518,Z3827,Z518,Z518⟩,⟨(R Z1206 u32 32),(R Z5020 u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2136,Z5733,Z2136,Z2136⟩,⟨(R u117 Z2863 117),Z7173,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u62 Z3193 62),Z7342,(R u65 Z25 65)⟩,⟨Z691,(R Z4251 u127 127),Z691,Z691⟩,⟨(R u62 Z1520 62),(R (R Z5177 u84 84) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2284,Z6585,Z2284,Z2284⟩⟩,⟨⟨Z288,Z3469,Z7514,Z288⟩,⟨(R u65 Z853 65),(R Z4639 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1792 100),Z5363,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2477 u64 64),Z6875,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z410,Z3690,Z7808,Z410⟩,⟨Z1088,(R Z4905 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R (R Z5603 u32 32) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z2697 116),Z7002,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z547,Z3868,Z547,Z547⟩,⟨(R u121 Z1265 121),(R Z5056 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2185,(R Z5761 u109 109),Z2185,Z2185⟩,⟨(R u116 Z2917 116),Z7204,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3235 u64 64),Z7380,(R u1 Z42 1)⟩,⟨(R u7 Z719 7),Z4364,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R Z5227 u93 93) u109 109),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u62 Z2356 62),Z6732,(R u62 Z2356 62),(R u62 Z2356 62)⟩⟩,⟨⟨(R u7 Z310 7),Z3521,Z7614,(R u7 Z310 7)⟩,⟨Z910,(R Z4761 u84 84),Z910,Z910⟩,⟨(R u100 Z1853 100),(R (R Z5396 u109 109) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u57 Z2509 57),Z6900,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z459,Z3732,Z7837,Z459⟩,⟨Z1119,(R Z4944 u109 109),Z1119,Z1119⟩,⟨Z2044,(R (R Z5622 u32 32) u96 96),Z2044,Z2044⟩,⟨(R (R u117 Z2769 117) u125 125),Z7033,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z3922 u32 32) u96 96),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1337 u92 92),(R Z5086 u84 84),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2219,(R Z5794 u109 109),Z2219,Z2219⟩,⟨(R u121 Z2951 121),Z7241,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3352,Z7437,(R u7 (R u1 Z100 1) 7)⟩,⟨Z759,(R (R Z4443 u32 32) u96 96),Z759,Z759⟩,⟨(R u65 Z1704 65),(R Z5267 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2402,Z6775,Z2402,Z2402⟩⟩,⟨⟨(R u71 Z330 71),Z3570,Z7678,(R u71 Z330 71)⟩,⟨Z956,(R (R Z4827 u32 32) u96 96),Z956,Z956⟩,⟨(R Z1897 u53 53),(R (R (R Z5442 u32 32) u96 96) u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2585,Z6925,Z2585,Z2585⟩⟩,⟨⟨Z484,Z3775,Z484,Z484⟩,⟨(R u7 Z1148 7),(R (R Z4984 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2074 100),(R (R Z5641 u32 32) u96 96),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z2815 126),Z7078,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z599,(R Z4047 u127 127),Z599,Z599⟩,⟨Z1387,(R (R (R Z5117 u32 32) u84 84) u96 96),Z1387,Z1387⟩,⟨Z2239,(R (R Z5822 u109 109) u127 127),Z2239,Z2239⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7274,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u116 Z3102 116),Z7306,(R u1 Z12 1)⟩,⟨Z663,(R Z4170 u84 84),Z663,Z663⟩,⟨Z1455,(R Z5154 u84 84),Z1455,Z1455⟩,⟨Z2272,Z6043,Z2272,Z2272⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3422,Z7480,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z809 u96 96),Z4532,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1756,(R Z5334 u93 93),Z1756,Z1756⟩,⟨(R Z2452 u127 127),Z6835,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u71 Z366 71),Z3647,Z7778,(R u71 Z366 71)⟩,⟨(R Z1046 u53 53),(R Z4868 u109 109),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1973,(R Z5557 u93 93),Z1973,Z1973⟩,⟨(R u116 Z2649 116),Z6968,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z525,Z3833,Z525,Z525⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5028 u127 127),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2149,Z5740,Z2149,Z2149⟩,⟨Z2881,Z7187,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 Z3202 126),Z7349,(R u65 Z30 65)⟩,⟨Z699,Z4274,Z699,Z699⟩,⟨(R (R Z1547 u93 93) u96 96),(R Z5185 u84 84),(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨(R u100 Z2288 100),Z6677,(R u100 Z2288 100),(R u100 Z2288 100)⟩⟩,⟨⟨Z293,Z3475,Z7519,Z293⟩,⟨Z875,(R Z4671 u127 127),Z875,Z875⟩,⟨(R u100 Z1797 100),Z5373,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2487,Z6886,Z2487,Z2487⟩⟩,⟨⟨(R u65 Z422 65),Z3696,Z7814,(R u65 Z422 65)⟩,⟨Z1102,(R (R Z4913 u84 84) u109 109),Z1102,Z1102⟩,⟨(R u71 Z2010 71),(R (R Z5608 u32 32) u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z7010,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨Z551,Z3876,Z551,Z551⟩,⟨(R u121 Z1277 121),(R (R Z5065 u84 84) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,(R (R Z5767 u109 109) u127 127),Z2189,Z2189⟩,⟨Z2928,Z7219,Z2928,Z2928⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3315 u96 96) u127 127),Z7388,(R u65 Z62 65)⟩,⟨(R u7 Z725 7),(R (R Z4427 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R (R Z5238 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2364 62),Z6748,(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨(R u7 Z317 7),Z3530,Z7631,(R u7 Z317 7)⟩,⟨(R Z914 u84 84),Z4774,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u100 Z1857 100),Z5405,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2542 121),Z6906,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z469,Z3738,Z7850,Z469⟩,⟨Z1126,(R (R Z4953 u32 32) u96 96),Z1126,Z1126⟩,⟨(R Z2055 u36 36),(R (R (R Z5626 u32 32) u96 96) u109 109),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u62 Z2783 62),Z7044,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z576,Z3986,Z576,Z576⟩,⟨Z1341,(R Z5092 u84 84),Z1341,Z1341⟩,⟨Z2224,Z5799,Z2224,Z2224⟩,⟨(R u121 Z2957 121),Z7257,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3359,Z7454,(R u71 (R u65 Z126 65) 71)⟩,⟨Z773,(R (R Z4448 u32 32) u96 96),Z773,Z773⟩,⟨Z1729,(R Z5290 u109 109),Z1729,Z1729⟩,⟨Z2407,Z6789,Z2407,Z2407⟩⟩,⟨⟨Z334,Z3585,Z7698,Z334⟩,⟨(R Z966 u84 84),(R (R Z4831 u32 32) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,(R Z5481 u109 109),Z1924,Z1924⟩,⟨(R u116 Z2602 116),Z6929,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z488,Z3782,Z488,Z488⟩,⟨(R u71 Z1163 71),(R (R Z4989 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2830,Z7114,Z2830,Z2830⟩⟩,⟨⟨Z612,(R (R Z4071 u32 32) u96 96),Z612,Z612⟩,⟨(R Z1391 u92 92),(R (R (R Z5121 u32 32) u84 84) u96 96),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2243,(R (R Z5836 u109 109) u127 127),Z2243,Z2243⟩,⟨(R u57 Z3021 57),Z7279,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u62 (R u57 Z3125 57) 62),Z7323,(R u1 Z16 1)⟩,⟨Z678,(R (R Z4186 u84 84) u127 127),Z678,Z678⟩,⟨Z1470,(R Z5159 u84 84),Z1470,Z1470⟩,⟨(R u100 Z2276 100),Z6089,(R u100 Z2276 100),(R u100 Z2276 100)⟩⟩,⟨⟨Z247,Z3428,Z7490,Z247⟩,⟨(R u1 Z817 1),(R Z4591 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R (R Z5343 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2459,Z6852,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z370 71),Z3663,Z7787,(R u71 Z370 71)⟩,⟨(R u117 Z1053 117),(R Z4875 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1977,(R Z5570 u93 93),Z1977,Z1977⟩,⟨Z2656,Z6976,Z2656,Z2656⟩⟩,⟨⟨Z535,Z3854,Z535,Z535⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5035 u109 109) u127 127),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2159,Z5750,Z2159,Z2159⟩,⟨(R (R Z2900 u52 52) u64 64),Z7193,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 Z3207 126),Z7367,(R u65 Z34 65)⟩,⟨Z703,(R (R Z4317 u32 32) u96 96),Z703,Z703⟩,⟨Z1569,Z5197,Z1569,Z1569⟩,⟨Z2316,Z6717,Z2316,Z2316⟩⟩,⟨⟨Z297,Z3498,Z7579,Z297⟩,⟨Z885,(R Z4737 u93 93),Z885,Z885⟩,⟨(R u100 Z1845 100),Z5380,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2499,Z6890,Z2499,Z2499⟩⟩,⟨⟨(R u65 Z430 65),Z3712,Z7823,(R u65 Z430 65)⟩,⟨Z1107,(R (R Z4920 u84 84) u127 127),Z1107,Z1107⟩,⟨(R u71 Z2018 71),(R (R Z5612 u32 32) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2746 117),Z7021,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z555,Z3880,Z555,Z555⟩,⟨(R u28 Z1291 28),(R Z5071 u84 84),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2198,Z5772,Z2198,Z2198⟩,⟨(R u57 Z2940 57),Z7224,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3322,Z7394,(R u65 Z66 65)⟩,⟨(R u71 Z740 71),(R (R Z4432 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),(R (R Z5242 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2386 126),Z6755,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 Z321 71),Z3545,Z7639,(R u71 Z321 71)⟩,⟨Z926,(R Z4783 u127 127),Z926,Z926⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z5433 u32 32) u96 96),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6911,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z476,Z3756,Z476,Z476⟩,⟨(R u7 Z1132 7),(R (R (R Z4966 u32 32) u93 93) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2061 100),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u62 Z2790 62),Z7055,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z583,(R (R Z3998 u32 32) u96 96),Z583,Z583⟩,⟨(R u28 Z1350 28),(R Z5100 u84 84),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2230,(R Z5810 u127 127),Z2230,Z2230⟩,⟨(R (R u121 Z2964 121) u125 125),Z7262,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3376,Z7460,(R Z163 u36 36)⟩,⟨(R Z784 u32 32),(R (R Z4457 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u100 Z1740 100),(R Z5302 u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2413,Z6798,Z2413,Z2413⟩⟩,⟨⟨(R u7 Z338 7),Z3595,Z7702,(R u7 Z338 7)⟩,⟨Z971,(R (R Z4836 u32 32) u96 96),Z971,Z971⟩,⟨Z1934,(R (R (R Z5510 u32 32) u93 93) u96 96),Z1934,Z1934⟩,⟨Z2632,Z6937,Z2632,Z2632⟩⟩,⟨⟨Z492,Z3789,Z492,Z492⟩,⟨(R u71 Z1171 71),Z5005,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2097 57),(R Z5709 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2843,Z7141,Z2843,Z2843⟩⟩,⟨⟨Z625,(R Z4124 u84 84),Z625,Z625⟩,⟨(R u28 Z1397 28),(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2249,(R Z5846 u127 127),Z2249,Z2249⟩,⟨(R u57 Z3031 57),Z7287,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u62 Z3183 62),Z7336,(R u65 Z20 65)⟩,⟨Z682,Z4211,Z682,Z682⟩,⟨(R u62 Z1509 62),(R (R Z5170 u84 84) u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2280,Z6359,Z2280,Z2280⟩⟩,⟨⟨Z269,Z3451,Z7503,Z269⟩,⟨(R u65 Z845 65),Z4610,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1788 u36 36),(R (R Z5347 u32 32) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2467,Z6864,Z2467,Z2467⟩⟩,⟨⟨(R u1 Z392 1),Z3675,Z7795,(R u1 Z392 1)⟩,⟨Z1076,Z4887,Z1076,Z1076⟩,⟨(R u7 Z1987 7),(R (R Z5599 u32 32) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2665,Z6983,Z2665,Z2665⟩⟩,⟨⟨Z543,Z3861,Z543,Z543⟩,⟨(R u57 Z1242 57),Z5040,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,Z5755,Z2171,Z2171⟩,⟨(R u116 Z2910 116),Z7199,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3231,Z7376,(R u1 Z38 1)⟩,⟨(R u7 Z710 7),Z4328,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1579,Z5206,Z1579,Z1579⟩,⟨Z2321,Z6725,Z2321,Z2321⟩⟩,⟨⟨(R u7 Z305 7),Z3505,Z7598,(R u7 Z305 7)⟩,⟨Z899,(R (R Z4754 u84 84) u93 93),Z899,Z899⟩,⟨(R u100 Z1849 100),(R Z5389 u127 127),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2504,Z6895,Z2504,Z2504⟩⟩,⟨⟨Z441,Z3718,Z7829,Z441⟩,⟨Z1113,Z4935,Z1113,Z1113⟩,⟨(R u71 Z2023 71),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u117 Z2761 117),Z7027,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z561,Z3884,Z561,Z561⟩,⟨Z1313,(R Z5079 u84 84),Z1313,Z1313⟩,⟨Z2212,Z5786,Z2212,Z2212⟩,⟨(R u57 Z2946 57),Z7231,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3328,Z7419,(R u65 Z70 65)⟩,⟨(R u71 Z748 71),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),Z5261,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2393 126),Z6764,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 Z326 71),Z3550,Z7660,(R u71 Z326 71)⟩,⟨Z941,Z4797,Z941,Z941⟩,⟨(R u100 Z1866 100),(R (R Z5437 u32 32) u96 96),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2579,Z6918,Z2579,Z2579⟩⟩,⟨⟨Z480,Z3760,Z480,Z480⟩,⟨(R u7 Z1141 7),(R (R Z4980 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2069 100),(R (R Z5636 u32 32) u96 96),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7064,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R Z595 u92 92),Z4011,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1381,(R (R Z5108 u84 84) u93 93),Z1381,Z1381⟩,⟨Z2235,(R Z5817 u109 109),Z2235,Z2235⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7267,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3384,Z7467,(R u100 Z182 100)⟩,⟨Z795,(R (R Z4461 u32 32) u96 96),Z795,Z795⟩,⟨Z1746,Z5321,Z1746,Z1746⟩,⟨Z2426,Z6809,Z2426,Z2426⟩⟩,⟨⟨(R u7 Z342 7),Z3610,Z7717,(R u7 Z342 7)⟩,⟨Z976,Z4857,Z976,Z976⟩,⟨Z1949,(R (R (R Z5514 u32 32) u93 93) u96 96),Z1949,Z1949⟩,⟨(R u116 Z2640 116),Z6942,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z506,Z3823,Z506,Z506⟩,⟨Z1182,Z5015,Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R Z5727 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2851 u53 53),Z7159,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z4139 u32 32) u84 84) u96 96),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u28 Z1404 28),(R Z5141 u84 84),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2258,Z5860,Z2258,Z2258⟩,⟨(R u121 Z3047 121),Z7294,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3069 u127 127),Z7302,(R u1 Z5 1)⟩,⟨Z654,(R Z4162 u84 84),Z654,Z654⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z5148 u84 84),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2269,Z6030,Z2269,Z2269⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3405,Z7475,(R u7 (R u1 Z205 1) 7)⟩,⟨Z806,(R (R (R Z4467 u32 32) u96 96) u127 127),Z806,Z806⟩,⟨(R u100 Z1753 100),(R (R (R Z5327 u32 32) u93 93) u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2449 u109 109),Z6825,(R Z2449 u109 109),(R Z2449 u109 109)⟩⟩,⟨⟨(R u71 Z363 71),Z3642,Z7729,(R u71 Z363 71)⟩,⟨(R u28 Z987 28),Z4863,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1963,(R (R (R (R Z5520 u32 32) u93 93) u96 96) u127 127),Z1963,Z1963⟩,⟨(R u116 Z2646 116),Z6962,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z519,Z3828,Z519,Z519⟩,⟨(R Z1207 u32 32),(R Z5021 u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2138,Z5736,Z2138,Z2138⟩,⟨(R u117 Z2864 117),Z7179,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u62 Z3194 62) u64 64),Z7344,(R u65 Z26 65)⟩,⟨Z692,(R (R Z4262 u32 32) u96 96),Z692,Z692⟩,⟨(R u126 Z1544 126),(R Z5180 u84 84),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u100 Z2285 100),Z6589,(R u100 Z2285 100),(R u100 Z2285 100)⟩⟩,⟨⟨Z289,Z3471,Z7516,Z289⟩,⟨(R u65 Z856 65),(R (R Z4647 u109 109) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1793 100),Z5367,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2478 u64 64),Z6878,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z3691,Z7809,(R u65 Z415 65)⟩,⟨Z1098,(R (R (R Z4908 u32 32) u84 84) u96 96),Z1098,Z1098⟩,⟨(R u7 Z1996 7),(R (R Z5605 u32 32) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z7003,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨Z548,Z3873,Z548,Z548⟩,⟨(R u121 Z1270 121),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2186,(R Z5762 u109 109),Z2186,Z2186⟩,⟨(R u116 Z2921 116),Z7206,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 Z3301 126),Z7382,(R u1 Z43 1)⟩,⟨(R u7 Z720 7),(R (R (R Z4370 u32 32) u93 93) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5233 u93 93),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u62 Z2358 62),Z6733,(R u62 Z2358 62),(R u62 Z2358 62)⟩⟩,⟨⟨(R u7 Z314 7),Z3524,Z7615,(R u7 Z314 7)⟩,⟨(R Z911 u84 84),(R Z4766 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5397,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u121 Z2535 121),Z6902,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z462,Z3733,Z7839,Z462⟩,⟨Z1123,Z4945,Z1123,Z1123⟩,⟨Z2046,(R (R Z5623 u32 32) u96 96),Z2046,Z2046⟩,⟨(R (R u117 Z2770 117) u125 125),Z7035,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u28 Z566 28),Z3974,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1338 u92 92),(R (R Z5087 u84 84) u127 127),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2220,(R (R Z5795 u109 109) u127 127),Z2220,Z2220⟩,⟨(R u121 Z2952 121),Z7243,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3353,Z7440,(R u7 (R u1 Z101 1) 7)⟩,⟨Z762,(R (R Z4444 u32 32) u96 96),Z762,Z762⟩,⟨Z1706,Z5270,Z1706,Z1706⟩,⟨Z2403,Z6776,Z2403,Z2403⟩⟩,⟨⟨(R u71 Z331 71),Z3575,Z7679,(R u71 Z331 71)⟩,⟨Z958,(R (R Z4828 u32 32) u96 96),Z958,Z958⟩,⟨(R u117 Z1900 117),Z5457,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2586 u52 52),Z6926,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨Z485,Z3776,Z485,Z485⟩,⟨(R u7 Z1149 7),(R (R Z4985 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2076,(R (R (R Z5642 u32 32) u96 96) u127 127),Z2076,Z2076⟩,⟨(R u126 Z2816 126),Z7091,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z602,Z4058,Z602,Z602⟩,⟨(R Z1388 u92 92),(R (R (R Z5118 u32 32) u84 84) u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2240,(R Z5826 u109 109),Z2240,Z2240⟩,⟨Z3018,Z7275,Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3103,Z7308,(R u1 Z13 1)⟩,⟨Z675,(R Z4172 u84 84),Z675,Z675⟩,⟨Z1459,(R Z5155 u84 84),Z1459,Z1459⟩,⟨(R u100 Z2273 100),Z6049,(R u100 Z2273 100),(R u100 Z2273 100)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3424,Z7482,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z810 u96 96),(R Z4557 u109 109),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1757,(R Z5338 u93 93),Z1757,Z1757⟩,⟨(R (R Z2453 u109 109) u127 127),Z6836,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩⟩,⟨⟨(R u71 Z367 71),Z3649,Z7779,(R u71 Z367 71)⟩,⟨(R Z1047 u53 53),Z4869,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1974,(R (R Z5558 u93 93) u127 127),Z1974,Z1974⟩,⟨Z2651,Z6973,Z2651,Z2651⟩⟩,⟨⟨Z526,Z3835,Z526,Z526⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5029 u109 109),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2151,Z5741,Z2151,Z2151⟩,⟨Z2888,Z7189,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z3203 126),Z7350,(R u65 Z31 65)⟩,⟨Z700,Z4276,Z700,Z700⟩,⟨Z1553,(R (R Z5186 u84 84) u127 127),Z1553,Z1553⟩,⟨Z2291,Z6713,Z2291,Z2291⟩⟩,⟨⟨Z294,Z3489,Z7535,Z294⟩,⟨Z877,Z4683,Z877,Z877⟩,⟨(R u100 Z1799 100),(R Z5374 u109 109),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2489,Z6887,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z424 65),Z3707,Z7818,(R u65 Z424 65)⟩,⟨Z1103,(R Z4914 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2012 71),(R (R (R Z5609 u32 32) u96 96) u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z7016,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u28 Z552 28),Z3877,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1288,(R Z5066 u84 84),Z1288,Z1288⟩,⟨Z2191,Z5768,Z2191,Z2191⟩,⟨(R u57 Z2933 57),Z7220,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3318,Z7389,(R u65 Z63 65)⟩,⟨(R u71 Z733 71),(R (R Z4428 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2365 62),Z6749,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨(R u71 Z318 71),Z3531,Z7634,(R u71 Z318 71)⟩,⟨(R Z916 u84 84),Z4775,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5415,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6908,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z470,Z3739,Z470,Z470⟩,⟨Z1127,Z4955,Z1127,Z1127⟩,⟨(R u100 Z2057 100),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u62 Z2786 62),Z7048,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z577,Z3988,Z577,Z577⟩,⟨(R u28 Z1346 28),(R Z5093 u84 84),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2225,Z5800,Z2225,Z2225⟩,⟨(R u121 Z2961 121),Z7258,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3372,Z7456,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z779 u32 32),(R (R Z4450 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1732,Z5292,Z1732,Z1732⟩,⟨Z2408,Z6793,Z2408,Z2408⟩⟩,⟨⟨(R u7 Z335 7),Z3589,Z7699,(R u7 Z335 7)⟩,⟨(R Z967 u84 84),(R (R Z4832 u32 32) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1925,(R Z5486 u109 109),Z1925,Z1925⟩,⟨Z2611,Z6931,Z2611,Z2611⟩⟩,⟨⟨Z489,Z3784,Z489,Z489⟩,⟨(R u71 Z1165 71),(R (R (R Z4990 u32 32) u96 96) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),(R (R Z5650 u32 32) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2833,Z7119,Z2833,Z2833⟩⟩,⟨⟨Z615,(R (R Z4072 u32 32) u96 96),Z615,Z615⟩,⟨(R Z1392 u92 92),(R (R (R Z5122 u32 32) u84 84) u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2245,(R (R Z5837 u109 109) u127 127),Z2245,Z2245⟩,⟨(R u57 Z3022 57),Z7283,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u62 (R u57 Z3130 57) 62),Z7328,(R u1 Z17 1)⟩,⟨Z679,Z4196,Z679,Z679⟩,⟨Z1472,(R Z5163 u84 84),Z1472,Z1472⟩,⟨(R u100 Z2277 100),Z6281,(R u100 Z2277 100),(R u100 Z2277 100)⟩⟩,⟨⟨Z265,Z3430,Z7492,Z265⟩,⟨(R u1 Z823 1),Z4595,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1779,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1779,Z1779⟩,⟨Z2461,Z6855,Z2461,Z2461⟩⟩,⟨⟨Z386,Z3665,Z7788,Z386⟩,⟨(R u117 Z1056 117),(R Z4876 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1981 7),(R (R Z5576 u93 93) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2657,Z6978,Z2657,Z2657⟩⟩,⟨⟨Z538,Z3858,Z538,Z538⟩,⟨(R (R Z1234 u84 84) u96 96),Z5036,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2161,(R Z5752 u127 127),Z2161,Z2161⟩,⟨(R (R Z2904 u52 52) u64 64),Z7195,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨Z35,(R u126 Z3208 126),Z7370,Z35⟩,⟨Z704,(R (R Z4318 u32 32) u96 96),Z704,Z704⟩,⟨Z1571,(R Z5200 u109 109),Z1571,Z1571⟩,⟨Z2318,Z6719,Z2318,Z2318⟩⟩,⟨⟨Z298,Z3500,Z7584,Z298⟩,⟨Z887,(R (R Z4738 u32 32) u96 96),Z887,Z887⟩,⟨(R u100 Z1846 100),(R Z5382 u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2501,Z6892,Z2501,Z2501⟩⟩,⟨⟨(R u65 Z431 65),Z3713,Z7824,(R u65 Z431 65)⟩,⟨Z1108,(R (R Z4924 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R (R Z5614 u32 32) u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2755 117),Z7023,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u28 Z556 28),Z3881,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1299 28),(R (R (R Z5075 u32 32) u84 84) u96 96),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2204,(R Z5773 u127 127),Z2204,Z2204⟩,⟨(R u57 Z2942 57),Z7226,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3323,Z7400,(R u65 Z67 65)⟩,⟨(R u71 Z742 71),(R (R Z4434 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R (R Z5244 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2388 126),Z6759,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 Z322 71),Z3546,Z7640,(R u71 Z322 71)⟩,⟨Z935,(R Z4785 u93 93),Z935,Z935⟩,⟨(R u100 Z1862 100),(R (R Z5434 u32 32) u96 96),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6912,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z477,Z3757,Z477,Z477⟩,⟨(R u7 Z1135 7),(R Z4969 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2064,(R (R Z5632 u32 32) u96 96),Z2064,Z2064⟩,⟨(R u62 Z2792 62),Z7056,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z585,(R (R Z3999 u32 32) u96 96),Z585,Z585⟩,⟨Z1358,(R (R Z5101 u84 84) u127 127),Z1358,Z1358⟩,⟨Z2232,Z5814,Z2232,Z2232⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7264,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3378,Z7462,(R Z164 u36 36)⟩,⟨Z785,(R (R Z4458 u32 32) u96 96),Z785,Z785⟩,⟨(R u100 Z1741 100),Z5310,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2415,Z6801,Z2415,Z2415⟩⟩,⟨⟨(R u7 Z339 7),Z3596,Z7713,(R u7 Z339 7)⟩,⟨(R u28 Z972 28),(R (R (R Z4837 u32 32) u96 96) u127 127),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1937,(R (R (R Z5511 u32 32) u93 93) u96 96),Z1937,Z1937⟩,⟨(R Z2634 u52 52),Z6938,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z493,Z3818,Z493,Z493⟩,⟨(R u71 Z1172 71),Z5010,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2099 57),Z5710,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2848 u53 53),Z7148,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z626,(R Z4128 u84 84),Z626,Z626⟩,⟨(R u28 Z1398 28),(R Z5138 u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2252,Z5850,Z2252,Z2252⟩,⟨(R u57 Z3032 57),Z7289,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u62 Z3190 62),Z7338,(R u65 Z21 65)⟩,⟨Z684,(R Z4223 u109 109),Z684,Z684⟩,⟨(R u62 Z1510 62),(R Z5172 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2281,Z6405,Z2281,Z2281⟩⟩,⟨⟨Z270,Z3454,Z7506,Z270⟩,⟨(R u65 Z847 65),(R Z4618 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1789 u36 36),(R (R Z5349 u32 32) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2469,Z6866,Z2469,Z2469⟩⟩,⟨⟨(R u1 Z398 1),Z3677,Z7798,(R u1 Z398 1)⟩,⟨Z1077,(R Z4888 u127 127),Z1077,Z1077⟩,⟨(R u7 Z1990 7),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z2693 116),Z6985,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z544,Z3862,Z544,Z544⟩,⟨(R u57 Z1248 57),(R Z5041 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2175,Z5756,Z2175,Z2175⟩,⟨(R u116 Z2911 116),Z7201,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3232 u64 64),Z7377,(R u1 Z39 1)⟩,⟨(R u7 Z713 7),Z4334,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5209 u32 32) u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2348,Z6726,Z2348,Z2348⟩⟩,⟨⟨(R u7 Z306 7),Z3506,Z7601,(R u7 Z306 7)⟩,⟨Z907,(R (R (R Z4755 u32 32) u84 84) u96 96),Z907,Z907⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5390 u109 109),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2505,Z6896,Z2505,Z2505⟩⟩,⟨⟨Z452,Z3719,Z7831,Z452⟩,⟨Z1114,(R (R Z4939 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2024,(R (R Z5618 u32 32) u96 96),Z2024,Z2024⟩,⟨(R u117 Z2764 117),Z7028,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u28 Z562 28),Z3885,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1322,(R (R Z5080 u84 84) u109 109),Z1322,Z1322⟩,⟨Z2215,(R Z5790 u109 109),Z2215,Z2215⟩,⟨(R u57 Z2947 57),Z7233,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3335,Z7429,(R u65 Z71 65)⟩,⟨(R u71 Z749 71),(R (R (R Z4440 u32 32) u96 96) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),Z5262,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2394 126),Z6767,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 Z327 71),Z3564,Z7668,(R u71 Z327 71)⟩,⟨Z942,(R (R Z4800 u32 32) u96 96),Z942,Z942⟩,⟨Z1871,(R (R Z5438 u32 32) u96 96),Z1871,Z1871⟩,⟨(R Z2581 u52 52),Z6919,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z481,Z3762,Z481,Z481⟩,⟨(R u7 Z1143 7),(R (R Z4981 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2070,(R (R (R Z5637 u32 32) u96 96) u127 127),Z2070,Z2070⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7068,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R Z596 u92 92),Z4012,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1384,(R (R Z5113 u84 84) u93 93),Z1384,Z1384⟩,⟨Z2236,(R Z5818 u109 109),Z2236,Z2236⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7268,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3385,Z7469,(R u100 Z185 100)⟩,⟨Z797,(R (R Z4462 u32 32) u96 96),Z797,Z797⟩,⟨(R u100 Z1749 100),Z5322,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2427,Z6813,Z2427,Z2427⟩⟩,⟨⟨(R u7 Z343 7),Z3611,Z7723,(R u7 Z343 7)⟩,⟨(R u28 Z978 28),(R Z4858 u127 127),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1950,(R (R (R Z5515 u32 32) u93 93) u96 96),Z1950,Z1950⟩,⟨(R u116 Z2642 116),Z6945,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z514,Z3824,Z514,Z514⟩,⟨Z1195,Z5016,Z1195,Z1195⟩,⟨(R u121 Z2123 121),(R Z5729 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2852 117),Z7163,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z4140 u32 32) u84 84) u96 96),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u28 Z1408 28),(R Z5142 u84 84),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2261,(R Z5862 u127 127),Z2261,Z2261⟩,⟨(R u121 Z3048 121),Z7296,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3071,Z7303,(R u1 Z6 1)⟩,⟨Z655,(R Z4166 u84 84),Z655,Z655⟩,⟨(R (R u28 Z1417 28) u32 32),(R Z5150 u84 84),(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨(R u100 Z2270 100),Z6031,(R u100 Z2270 100),(R u100 Z2270 100)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3413,Z7478,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z807 u96 96),(R (R (R Z4468 u32 32) u96 96) u127 127),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u100 Z1754 100),(R Z5330 u93 93),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6830,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩⟩,⟨⟨(R u71 Z364 71),Z3644,Z7772,(R u71 Z364 71)⟩,⟨Z1023,Z4866,Z1023,Z1023⟩,⟨Z1971,(R (R Z5543 u93 93) u109 109),Z1971,Z1971⟩,⟨(R u116 Z2647 116),Z6965,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z522,Z3829,Z522,Z522⟩,⟨Z1212,Z5022,Z1212,Z1212⟩,⟨Z2140,(R Z5737 u127 127),Z2140,Z2140⟩,⟨(R Z2876 u127 127),Z7183,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u126 Z3200 126),Z7346,(R u65 Z28 65)⟩,⟨Z693,(R (R Z4263 u32 32) u96 96),Z693,Z693⟩,⟨(R u126 Z1545 126),(R Z5181 u84 84),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u100 Z2286 100),Z6641,(R u100 Z2286 100),(R u100 Z2286 100)⟩⟩,⟨⟨Z291,Z3472,Z7517,Z291⟩,⟨Z859,Z4651,Z859,Z859⟩,⟨(R u100 Z1794 100),Z5370,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2480 u64 64),Z6884,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z3692,Z7811,(R u65 Z418 65)⟩,⟨Z1100,(R Z4910 u84 84),Z1100,Z1100⟩,⟨(R u7 Z1997 7),(R (R Z5606 u32 32) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z7005,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u28 Z549 28),Z3874,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u121 Z1271 121),(R Z5062 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2187,(R Z5765 u109 109),Z2187,Z2187⟩,⟨(R u116 Z2922 116),Z7216,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u126 Z3302 126),Z7383,(R u1 Z44 1)⟩,⟨(R u7 Z722 7),(R (R (R Z4371 u32 32) u93 93) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5236 u32 32) u96 96),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 Z2360 62),Z6739,(R u62 Z2360 62),(R u62 Z2360 62)⟩⟩,⟨⟨(R u7 Z315 7),Z3525,Z7623,(R u7 Z315 7)⟩,⟨(R Z912 u84 84),(R (R Z4767 u84 84) u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u100 Z1855 100),Z5401,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6903,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z466,Z3735,Z7843,Z466⟩,⟨Z1124,Z4946,Z1124,Z1124⟩,⟨(R Z2052 u36 36),(R (R (R Z5624 u32 32) u96 96) u127 127),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7038,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z573,Z3976,Z573,Z573⟩,⟨Z1339,(R (R Z5088 u84 84) u93 93),Z1339,Z1339⟩,⟨Z2222,Z5796,Z2222,Z2222⟩,⟨(R u121 Z2955 121),Z7244,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3355,Z7441,(R u71 (R u65 Z115 65) 71)⟩,⟨Z769,(R (R Z4446 u32 32) u96 96),Z769,Z769⟩,⟨Z1712,(R Z5276 u127 127),Z1712,Z1712⟩,⟨Z2404,Z6784,Z2404,Z2404⟩⟩,⟨⟨(R u71 Z332 71),Z3581,Z7684,(R u71 Z332 71)⟩,⟨Z961,(R (R Z4829 u32 32) u96 96),Z961,Z961⟩,⟨(R u117 Z1903 117),Z5474,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u116 Z2589 116),Z6927,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z486,Z3778,Z486,Z486⟩,⟨(R u71 Z1158 71),(R (R Z4986 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2080,(R (R Z5644 u32 32) u96 96),Z2080,Z2080⟩,⟨(R u126 Z2818 126),Z7098,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z605,Z4060,Z605,Z605⟩,⟨(R Z1389 u92 92),(R (R (R (R Z5119 u32 32) u84 84) u96 96) u109 109),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2241,(R (R Z5827 u109 109) u127 127),Z2241,Z2241⟩,⟨(R u57 Z3019 57),Z7277,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u116 Z3114 116),Z7309,(R u1 Z14 1)⟩,⟨Z676,(R Z4178 u84 84),Z676,Z676⟩,⟨Z1461,(R (R Z5156 u84 84) u127 127),Z1461,Z1461⟩,⟨Z2274,Z6057,Z2274,Z2274⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3425,Z7483,(R u71 (R u65 Z232 65) 71)⟩,⟨Z811,(R Z4559 u109 109),Z811,Z811⟩,⟨Z1758,(R (R Z5341 u32 32) u96 96),Z1758,Z1758⟩,⟨Z2454,Z6848,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z368 71),Z3651,Z7783,(R u71 Z368 71)⟩,⟨(R Z1049 u53 53),Z4871,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1975,(R (R Z5560 u93 93) u109 109),Z1975,Z1975⟩,⟨Z2652,Z6974,Z2652,Z2652⟩⟩,⟨⟨Z529,Z3837,Z529,Z529⟩,⟨(R Z1231 u84 84),(R Z5030 u109 109),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2154,(R Z5742 u127 127),Z2154,Z2154⟩,⟨Z2894,Z7190,Z2894,Z2894⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z3205 126),Z7364,(R u65 Z32 65)⟩,⟨Z701,Z4292,Z701,Z701⟩,⟨Z1566,(R (R Z5192 u84 84) u127 127),Z1566,Z1566⟩,⟨Z2304,Z6715,Z2304,Z2304⟩⟩,⟨⟨Z295,Z3491,Z7557,Z295⟩,⟨Z879,Z4687,Z879,Z879⟩,⟨Z1805,Z5375,Z1805,Z1805⟩,⟨Z2493,Z6888,Z2493,Z2493⟩⟩,⟨⟨(R u65 Z427 65),Z3708,Z7820,(R u65 Z427 65)⟩,⟨Z1104,(R Z4915 u84 84),Z1104,Z1104⟩,⟨(R u71 Z2013 71),(R (R Z5610 u32 32) u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 (R u100 Z2709 100) 116),Z7017,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨Z553,Z3878,Z553,Z553⟩,⟨(R u28 Z1289 28),(R Z5067 u84 84),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2194,Z5769,Z2194,Z2194⟩,⟨(R u57 Z2938 57),Z7222,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3319,Z7391,(R u65 Z64 65)⟩,⟨(R u71 Z736 71),(R (R Z4430 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),(R (R Z5240 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2367 62),Z6751,(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨(R u71 Z319 71),Z3533,Z7636,(R u71 Z319 71)⟩,⟨Z917,Z4777,Z917,Z917⟩,⟨(R u100 Z1859 100),(R (R (R Z5418 u32 32) u93 93) u96 96),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2547 121),Z6909,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z472,Z3741,Z472,Z472⟩,⟨Z1128,(R Z4958 u109 109),Z1128,Z1128⟩,⟨Z2058,(R (R (R Z5629 u32 32) u96 96) u109 109),Z2058,Z2058⟩,⟨(R u62 Z2787 62),Z7049,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z579,Z3990,Z579,Z579⟩,⟨(R u28 Z1347 28),(R Z5095 u84 84),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2226,(R Z5806 u127 127),Z2226,Z2226⟩,⟨(R u121 Z2962 121),Z7260,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨Z141,Z3373,Z7457,Z141⟩,⟨Z780,(R (R Z4451 u32 32) u96 96),Z780,Z780⟩,⟨(R Z1735 u36 36),Z5300,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2409,Z6794,Z2409,Z2409⟩⟩,⟨⟨(R u7 Z336 7),Z3591,Z7700,(R u7 Z336 7)⟩,⟨(R Z968 u84 84),(R (R Z4833 u32 32) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1928,Z5497,Z1928,Z1928⟩,⟨Z2613,Z6932,Z2613,Z2613⟩⟩,⟨⟨Z490,Z3786,Z490,Z490⟩,⟨(R u71 Z1167 71),Z5002,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2093 57),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2834,Z7124,Z2834,Z2834⟩⟩,⟨⟨Z620,Z4082,Z620,Z620⟩,⟨Z1393,(R (R (R Z5124 u32 32) u84 84) u96 96),Z1393,Z1393⟩,⟨Z2246,(R Z5842 u127 127),Z2246,Z2246⟩,⟨(R u57 Z3029 57),Z7284,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u62 (R u57 Z3131 57) 62),Z7334,(R u1 Z18 1)⟩,⟨Z680,(R (R Z4203 u32 32) u96 96),Z680,Z680⟩,⟨Z1500,(R (R Z5164 u84 84) u127 127),Z1500,Z1500⟩,⟨Z2278,Z6337,Z2278,Z2278⟩⟩,⟨⟨Z267,Z3443,Z7496,Z267⟩,⟨(R u65 Z840 65),Z4598,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,(R (R Z5345 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2463,Z6857,Z2463,Z2463⟩⟩,⟨⟨Z387,Z3670,Z7791,Z387⟩,⟨(R u117 Z1062 117),(R Z4881 u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1984 7),(R (R Z5586 u93 93) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2658,Z6979,Z2658,Z2658⟩⟩,⟨⟨Z540,Z3859,Z540,Z540⟩,⟨Z1235,Z5037,Z1235,Z1235⟩,⟨Z2162,(R Z5753 u109 109),Z2162,Z2162⟩,⟨(R u116 Z2905 116),Z7197,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 Z3209 126),Z7371,(R u1 Z36 1)⟩,⟨Z705,(R (R Z4319 u32 32) u96 96),Z705,Z705⟩,⟨(R Z1574 u32 32),Z5201,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2319,Z6720,Z2319,Z2319⟩⟩,⟨⟨(R u7 Z302 7),Z3501,Z7585,(R u7 Z302 7)⟩,⟨Z895,Z4749,Z895,Z895⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5383,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2502,Z6893,Z2502,Z2502⟩⟩,⟨⟨Z436,Z3715,Z7826,Z436⟩,⟨Z1109,Z4927,Z1109,Z1109⟩,⟨(R u71 Z2021 71),(R (R Z5615 u32 32) u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2757 117),Z7024,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u28 Z558 28),Z3882,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1300 28),(R Z5077 u84 84),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2207,Z5777,Z2207,Z2207⟩,⟨(R u57 Z2943 57),Z7227,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3325,Z7407,(R u65 Z68 65)⟩,⟨(R u71 Z745 71),(R (R Z4435 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R (R Z5245 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2390 126),Z6760,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 Z324 71),Z3547,Z7656,(R u71 Z324 71)⟩,⟨Z938,(R (R Z4786 u32 32) u96 96),Z938,Z938⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2560,Z6913,Z2560,Z2560⟩⟩,⟨⟨Z478,Z3758,Z478,Z478⟩,⟨(R u7 Z1137 7),(R (R Z4971 u93 93) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2067 100),(R (R Z5633 u32 32) u96 96),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7059,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4000 u32 32) u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1367,(R (R (R (R Z5102 u32 32) u84 84) u93 93) u96 96),Z1367,Z1367⟩,⟨Z2233,(R Z5815 u127 127),Z2233,Z2233⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7265,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3380,Z7463,(R Z165 u36 36)⟩,⟨Z788,(R (R Z4459 u32 32) u96 96),Z788,Z788⟩,⟨Z1743,(R Z5312 u127 127),Z1743,Z1743⟩,⟨Z2417,Z6802,Z2417,Z2417⟩⟩,⟨⟨(R u7 Z340 7),Z3606,Z7714,(R u7 Z340 7)⟩,⟨Z973,Z4849,Z973,Z973⟩,⟨Z1945,(R (R (R Z5512 u32 32) u93 93) u96 96),Z1945,Z1945⟩,⟨(R Z2635 u52 52),Z6940,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z499,Z3821,Z499,Z499⟩,⟨(R u71 Z1174 71),(R Z5013 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2112 121),Z5715,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2849 u53 53),Z7154,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4137 u32 32) u84 84) u96 96),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u28 Z1402 28),(R Z5139 u84 84),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2254,(R Z5851 u127 127),Z2254,Z2254⟩,⟨(R u57 Z3033 57),Z7291,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u62 Z3191 62),Z7339,(R u65 Z22 65)⟩,⟨Z685,Z4227,Z685,Z685⟩,⟨(R u62 Z1518 62),(R Z5173 u84 84),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u100 Z2282 100),Z6513,(R u100 Z2282 100),(R u100 Z2282 100)⟩⟩,⟨⟨Z271,Z3456,Z7508,Z271⟩,⟨(R u65 Z849 65),(R Z4619 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u36 36),(R (R Z5350 u32 32) u96 96),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2472,Z6869,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z401 1),Z3679,Z7802,(R u1 Z401 1)⟩,⟨Z1079,Z4896,Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R (R Z5601 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z2694 116),Z6986,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z545,Z3863,Z545,Z545⟩,⟨(R u57 Z1253 57),(R Z5046 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2180,Z5758,Z2180,Z2180⟩,⟨Z2914,Z7202,Z2914,Z2914⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3233 u64 64),Z7378,(R u1 Z40 1)⟩,⟨(R u7 Z714 7),(R Z4340 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z5220,(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R u62 Z2351 62),Z6727,(R u62 Z2351 62),(R u62 Z2351 62)⟩⟩,⟨⟨(R u7 Z308 7),Z3517,Z7602,(R u7 Z308 7)⟩,⟨Z908,(R Z4758 u84 84),Z908,Z908⟩,⟨(R u100 Z1851 100),(R Z5391 u109 109),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2506,Z6897,Z2506,Z2506⟩⟩,⟨⟨Z453,Z3722,Z7834,Z453⟩,⟨Z1115,Z4941,Z1115,Z1115⟩,⟨Z2030,(R (R Z5619 u32 32) u96 96),Z2030,Z2030⟩,⟨(R (R u117 Z2766 117) u125 125),Z7030,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u28 Z563 28),Z3886,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1331,(R Z5081 u84 84),Z1331,Z1331⟩,⟨Z2216,(R Z5791 u109 109),Z2216,Z2216⟩,⟨(R u57 Z2948 57),Z7237,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3337,Z7435,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z751 71),(R (R Z4441 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z5265,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2396 u109 109),Z6770,(R Z2396 u109 109),(R Z2396 u109 109)⟩⟩,⟨⟨(R u71 Z328 71),Z3566,Z7669,(R u71 Z328 71)⟩,⟨Z943,(R (R (R Z4813 u32 32) u93 93) u96 96),Z943,Z943⟩,⟨Z1893,(R (R Z5440 u32 32) u96 96),Z1893,Z1893⟩,⟨(R Z2582 u52 52),Z6920,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z482,Z3763,Z482,Z482⟩,⟨(R u7 Z1145 7),(R (R Z4982 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,(R (R Z5638 u32 32) u96 96),Z2071,Z2071⟩,⟨(R u126 Z2812 126),Z7069,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z597 u92 92),Z4023,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1385,(R (R (R Z5114 u84 84) u93 93) u127 127),Z1385,Z1385⟩,⟨Z2237,(R Z5820 u109 109),Z2237,Z2237⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7272,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3386,Z7470,(R Z188 u84 84)⟩,⟨Z799,(R (R Z4463 u32 32) u96 96),Z799,Z799⟩,⟨(R u100 Z1750 100),Z5324,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2432,Z6814,Z2432,Z2432⟩⟩,⟨⟨(R u7 Z344 7),Z3613,Z7724,(R u7 Z344 7)⟩,⟨(R u28 Z981 28),Z4859,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1951,(R (R (R Z5516 u32 32) u93 93) u96 96),Z1951,Z1951⟩,⟨(R u116 Z2643 116),Z6950,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z515,Z3825,Z515,Z515⟩,⟨(R Z1203 u32 32),Z5018,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2125 121),(R Z5730 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2854 117),Z7167,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4146 u84 84),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u28 Z1409 28),(R Z5145 u84 84),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2264 u36 36),(R Z5868 u127 127),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u121 Z3058 121),Z7298,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3092 u52 52) u64 64),Z7304,(R u1 Z7 1)⟩,⟨Z657,(R Z4168 u84 84),Z657,Z657⟩,⟨(R u28 Z1418 28),(R Z5151 u84 84),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2271,Z6041,Z2271,Z2271⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3420,Z7479,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z808 u96 96),Z4515,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1755,(R (R Z5332 u93 93) u109 109),Z1755,Z1755⟩,⟨(R (R Z2451 u109 109) u127 127),Z6832,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩⟩,⟨⟨(R u71 Z365 71),Z3645,Z7777,(R u71 Z365 71)⟩,⟨Z1044,(R Z4867 u127 127),Z1044,Z1044⟩,⟨Z1972,(R Z5549 u93 93),Z1972,Z1972⟩,⟨(R u116 Z2648 116),Z6967,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z523,Z3830,Z523,Z523⟩,⟨Z1224,Z5027,Z1224,Z1224⟩,⟨Z2145,Z5738,Z2145,Z2145⟩,⟨Z2878,Z7184,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 Z3201 126),Z7348,(R u65 Z29 65)⟩,⟨Z695,(R (R Z4264 u32 32) u96 96),Z695,Z695⟩,⟨(R u126 Z1546 126),(R (R Z5182 u84 84) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2287,Z6661,Z2287,Z2287⟩⟩,⟨⟨Z292,Z3473,Z7518,Z292⟩,⟨Z864,Z4667,Z864,Z864⟩,⟨(R u100 Z1796 100),Z5371,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2485,Z6885,Z2485,Z2485⟩⟩,⟨⟨(R u65 Z421 65),Z3694,Z7812,(R u65 Z421 65)⟩,⟨Z1101,(R Z4911 u84 84),Z1101,Z1101⟩,⟨(R u71 Z2007 71),(R (R (R Z5607 u32 32) u96 96) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 Z2703 116),Z7006,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z550,Z3875,Z550,Z550⟩,⟨(R u121 Z1276 121),(R Z5064 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2188,(R Z5766 u109 109),Z2188,Z2188⟩,⟨(R u116 Z2923 116),Z7218,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u126 Z3304 126),Z7384,(R u1 Z45 1)⟩,⟨(R u7 Z723 7),(R (R (R Z4372 u32 32) u93 93) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R (R Z5237 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u62 Z2362 62),Z6744,(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨(R u7 Z316 7),Z3527,Z7627,(R u7 Z316 7)⟩,⟨(R Z913 u84 84),(R (R Z4771 u32 32) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5402 u127 127),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u121 Z2541 121),Z6905,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z467,Z3737,Z7845,Z467⟩,⟨Z1125,Z4950,Z1125,Z1125⟩,⟨(R Z2053 u36 36),(R (R (R Z5625 u32 32) u96 96) u109 109),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2772,Z7040,Z2772,Z2772⟩⟩,⟨⟨Z574,(R Z3979 u84 84),Z574,Z574⟩,⟨(R Z1340 u92 92),(R (R (R Z5089 u32 32) u84 84) u96 96),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2223,Z5797,Z2223,Z2223⟩,⟨(R u121 Z2956 121),Z7245,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3357,Z7443,(R u71 (R u65 Z125 65) 71)⟩,⟨Z771,(R (R Z4447 u32 32) u96 96),Z771,Z771⟩,⟨Z1720,(R Z5277 u109 109),Z1720,Z1720⟩,⟨Z2405,Z6788,Z2405,Z2405⟩⟩,⟨⟨(R u71 Z333 71),Z3583,Z7697,(R u71 Z333 71)⟩,⟨(R Z964 u84 84),(R (R (R Z4830 u32 32) u96 96) u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1919 u109 109),Z5479,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u116 Z2590 116),Z6928,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z487,Z3780,Z487,Z487⟩,⟨(R u71 Z1161 71),(R (R Z4988 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R (R Z5645 u32 32) u96 96),Z2083,Z2083⟩,⟨Z2825,Z7103,Z2825,Z2825⟩⟩,⟨⟨Z609,Z4064,Z609,Z609⟩,⟨(R Z1390 u92 92),(R (R (R Z5120 u32 32) u84 84) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2242,(R (R Z5831 u109 109) u127 127),Z2242,Z2242⟩,⟨(R u57 Z3020 57),Z7278,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3120 u92 92),Z7316,(R u1 Z15 1)⟩,⟨Z677,(R Z4184 u84 84),Z677,Z677⟩,⟨Z1469,(R Z5158 u84 84),Z1469,Z1469⟩,⟨Z2275,Z6059,Z2275,Z2275⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3427,Z7485,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u1 Z814 1),Z4563,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,(R (R Z5342 u32 32) u96 96),Z1763,Z1763⟩,⟨Z2455,Z6851,Z2455,Z2455⟩⟩,⟨⟨(R u71 Z369 71),Z3661,Z7784,(R u71 Z369 71)⟩,⟨Z1050,Z4874,Z1050,Z1050⟩,⟨Z1976,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1976,Z1976⟩,⟨Z2655,Z6975,Z2655,Z2655⟩⟩,⟨⟨Z531,Z3841,Z531,Z531⟩,⟨(R Z1232 u96 96),(R Z5034 u109 109),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2157,Z5745,Z2157,Z2157⟩,⟨(R (R Z2899 u52 52) u64 64),Z7191,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u126 Z3206 126),Z7366,(R u65 Z33 65)⟩,⟨Z702,Z4308,Z702,Z702⟩,⟨Z1568,(R (R Z5195 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2310,Z6716,Z2310,Z2310⟩⟩,⟨⟨Z296,Z3495,Z7563,Z296⟩,⟨Z882,(R Z4691 u127 127),Z882,Z882⟩,⟨Z1817,Z5376,Z1817,Z1817⟩,⟨Z2498,Z6889,Z2498,Z2498⟩⟩,⟨⟨(R u65 Z428 65),Z3710,Z7822,(R u65 Z428 65)⟩,⟨Z1106,(R Z4919 u84 84),Z1106,Z1106⟩,⟨(R u71 Z2016 71),(R (R Z5611 u32 32) u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7019,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u28 Z554 28),Z3879,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1290 28),(R Z5070 u84 84),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2196,Z5771,Z2196,Z2196⟩,⟨(R u57 Z2939 57),Z7223,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3321,Z7392,(R u65 Z65 65)⟩,⟨(R u71 Z739 71),(R (R Z4431 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1675 1),(R (R Z5241 u32 32) u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2368 62),Z6753,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨(R u71 Z320 71),Z3534,Z7638,(R u71 Z320 71)⟩,⟨Z924,Z4781,Z924,Z924⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z5432 u32 32) u96 96),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u121 Z2548 121),Z6910,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z473,Z3754,Z473,Z473⟩,⟨Z1129,Z4959,Z1129,Z1129⟩,⟨Z2059,(R (R (R Z5630 u32 32) u96 96) u109 109),Z2059,Z2059⟩,⟨(R u62 Z2789 62),Z7054,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z581,(R (R Z3997 u32 32) u96 96),Z581,Z581⟩,⟨(R u28 Z1349 28),(R Z5097 u84 84),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2228,Z5809,Z2228,Z2228⟩,⟨(R u121 Z2963 121),Z7261,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨Z162,Z3375,Z7458,Z162⟩,⟨(R Z783 u32 32),(R (R Z4452 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1739 100),Z5301,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2411,Z6795,Z2411,Z2411⟩⟩,⟨⟨(R u7 Z337 7),Z3593,Z7701,(R u7 Z337 7)⟩,⟨Z969,(R (R Z4835 u32 32) u96 96),Z969,Z969⟩,⟨Z1931,(R Z5502 u127 127),Z1931,Z1931⟩,⟨Z2625,Z6933,Z2625,Z2625⟩⟩,⟨⟨Z491,Z3787,Z491,Z491⟩,⟨(R u71 Z1169 71),(R Z5004 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2842,Z7139,Z2842,Z2842⟩⟩,⟨⟨Z621,Z4084,Z621,Z621⟩,⟨(R u28 Z1396 28),(R (R (R Z5125 u32 32) u84 84) u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2248,Z5845,Z2248,Z2248⟩,⟨(R u57 Z3030 57),Z7286,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u62 Z3182 62),Z7335,(R u65 Z19 65)⟩,⟨Z681,(R (R Z4204 u32 32) u96 96),Z681,Z681⟩,⟨(R u62 Z1507 62),(R (R Z5165 u84 84) u109 109),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u100 Z2279 100),Z6358,(R u100 Z2279 100),(R u100 Z2279 100)⟩⟩,⟨⟨Z268,Z3446,Z7497,Z268⟩,⟨(R u65 Z843 65),Z4602,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1787 u36 36),(R (R Z5346 u32 32) u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2465,Z6858,Z2465,Z2465⟩⟩,⟨⟨(R u1 Z389 1),Z3671,Z7793,(R u1 Z389 1)⟩,⟨(R Z1070 u93 93),(R (R Z4882 u109 109) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1986 7),(R (R Z5598 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2659,Z6981,Z2659,Z2659⟩⟩,⟨⟨Z541,Z3860,Z541,Z541⟩,⟨(R u57 Z1239 57),Z5039,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2166,Z5754,Z2166,Z2166⟩,⟨(R u116 Z2909 116),Z7198,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u126 (R Z3210 u125 125) 126),Z7372,(R u1 Z37 1)⟩,⟨(R u7 Z707 7),(R (R Z4320 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1578 u32 32),Z5205,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2320,Z6723,Z2320,Z2320⟩⟩,⟨⟨(R u7 Z304 7),Z3503,Z7597,(R u7 Z304 7)⟩,⟨Z897,(R Z4753 u84 84),Z897,Z897⟩,⟨(R u100 Z1848 100),Z5388,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2503,Z6894,Z2503,Z2503⟩⟩,⟨⟨Z440,Z3716,Z7827,Z440⟩,⟨Z1110,Z4930,Z1110,Z1110⟩,⟨(R u71 Z2022 71),(R (R (R Z5616 u32 32) u96 96) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u117 Z2758 117),Z7026,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u28 Z560 28),Z3883,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1302 28),(R Z5078 u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2210,Z5781,Z2210,Z2210⟩,⟨(R u57 Z2945 57),Z7229,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3326,Z7414,(R u65 Z69 65)⟩,⟨(R u71 Z746 71),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2391 126),Z6761,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z325 71),Z3548,Z7659,(R u71 Z325 71)⟩,⟨Z940,(R Z4791 u109 109),Z940,Z940⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z5436 u32 32) u96 96),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2567,Z6916,Z2567,Z2567⟩⟩,⟨⟨Z479,Z3759,Z479,Z479⟩,⟨(R u7 Z1139 7),(R Z4977 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2068 100),(R (R Z5635 u32 32) u96 96),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7062,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z594,Z4010,Z594,Z594⟩,⟨Z1378,(R (R Z5106 u84 84) u93 93),Z1378,Z1378⟩,⟨Z2234,(R Z5816 u127 127),Z2234,Z2234⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7266,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3382,Z7464,(R Z166 u36 36)⟩,⟨Z791,(R (R Z4460 u32 32) u96 96),Z791,Z791⟩,⟨Z1744,(R (R Z5314 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2425,Z6807,Z2425,Z2425⟩⟩,⟨⟨(R u7 Z341 7),Z3609,Z7715,(R u7 Z341 7)⟩,⟨(R u28 Z975 28),Z4852,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1948,(R (R (R (R Z5513 u32 32) u93 93) u96 96) u109 109),Z1948,Z1948⟩,⟨(R Z2637 u52 52),Z6941,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z503,Z3822,Z503,Z503⟩,⟨(R u71 Z1175 71),Z5014,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),(R Z5725 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2850,Z7158,Z2850,Z2850⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4138 u32 32) u84 84) u96 96),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u28 Z1403 28),(R (R Z5140 u84 84) u109 109),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2255,(R Z5852 u127 127),Z2255,Z2255⟩,⟨(R u121 Z3046 121),Z7293,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u62 Z3192 62),Z7340,(R u65 Z23 65)⟩,⟨Z689,Z4243,Z689,Z689⟩,⟨(R u62 Z1519 62),(R Z5176 u84 84),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u100 Z2283 100),Z6521,(R u100 Z2283 100),(R u100 Z2283 100)⟩⟩,⟨⟨Z287,Z3458,Z7513,Z287⟩,⟨(R u65 Z851 65),(R Z4623 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,(R (R (R Z5351 u32 32) u96 96) u127 127),Z1791,Z1791⟩,⟨(R Z2475 u64 64),Z6874,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z3689,Z7804,(R u1 Z402 1)⟩,⟨Z1082,(R Z4903 u127 127),Z1082,Z1082⟩,⟨(R u7 Z1993 7),(R (R Z5602 u32 32) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6988,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z546,Z3866,Z546,Z546⟩,⟨(R u57 Z1254 57),Z5054,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2183,Z5759,Z2183,Z2183⟩,⟨(R u116 Z2916 116),Z7203,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3234 u64 64),Z7379,(R u1 Z41 1)⟩,⟨(R u7 Z716 7),Z4348,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z5222 u32 32) u93 93) u96 96),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u62 Z2354 62),Z6731,(R u62 Z2354 62),(R u62 Z2354 62)⟩⟩,⟨⟨(R u7 Z309 7),Z3519,Z7604,(R u7 Z309 7)⟩,⟨Z909,(R Z4759 u84 84),Z909,Z909⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5395 u109 109),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2507,Z6898,Z2507,Z2507⟩⟩,⟨⟨Z456,Z3729,Z7836,Z456⟩,⟨Z1116,Z4942,Z1116,Z1116⟩,⟨Z2038,(R (R Z5620 u32 32) u96 96),Z2038,Z2038⟩,⟨(R (R u117 Z2767 117) u125 125),Z7031,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z564,(R Z3903 u84 84),Z564,Z564⟩,⟨(R Z1336 u92 92),(R Z5082 u84 84),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2217,(R Z5793 u109 109),Z2217,Z2217⟩,⟨(R u121 Z2949 121),Z7239,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3351,Z7436,(R u7 (R u1 Z99 1) 7)⟩,⟨Z758,(R (R Z4442 u32 32) u96 96),Z758,Z758⟩,⟨(R u65 Z1703 65),Z5266,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2401,Z6773,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z329 71),Z3568,Z7672,(R u71 Z329 71)⟩,⟨Z954,(R Z4816 u93 93),Z954,Z954⟩,⟨(R Z1894 u53 53),(R (R Z5441 u32 32) u96 96),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2584 u52 52),Z6923,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨Z483,Z3764,Z483,Z483⟩,⟨(R u7 Z1146 7),(R (R (R Z4983 u32 32) u96 96) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2073 100),(R (R Z5640 u32 32) u96 96),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u126 Z2813 126),Z7073,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z598 u92 92),Z4027,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1386,(R (R (R Z5116 u32 32) u84 84) u96 96),Z1386,Z1386⟩,⟨Z2238,(R Z5821 u109 109),Z2238,Z2238⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7273,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨Z194,Z3388,Z7473,Z194⟩,⟨Z802,(R (R Z4464 u32 32) u96 96),Z802,Z802⟩,⟨(R u100 Z1751 100),Z5325,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2434,Z6815,Z2434,Z2434⟩⟩,⟨⟨(R u71 Z361 71),Z3620,Z7726,(R u71 Z361 71)⟩,⟨Z982,(R Z4860 u109 109),Z982,Z982⟩,⟨Z1954,(R (R (R Z5518 u32 32) u93 93) u96 96),Z1954,Z1954⟩,⟨(R u116 Z2644 116),Z6953,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z517,Z3826,Z517,Z517⟩,⟨Z1205,Z5019,Z1205,Z1205⟩,⟨(R Z2131 u109 109),(R (R Z5731 u109 109) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u117 Z2855 117),Z7169,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z652,(R Z4150 u84 84),Z652,Z652⟩,⟨(R u28 Z1410 28),(R Z5146 u84 84),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2267 u36 36),Z6017,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u121 Z3059 121),Z7300,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42537 ok42537)
